#include "baro_blue_route.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

#define BLUE_ROUTE_MIN_PRESSURE_RANGE_PA 600.0
#define BLUE_ROUTE_WINDOW_MS 10000ULL
#define BLUE_ROUTE_WINDOW_TOLERANCE_MS 200ULL
#define BLUE_ROUTE_MIN_DELTA_COUNT 20U
#define BLUE_ROUTE_MIN_QUARTER_COUNT 10U
#define BLUE_ROUTE_RATIO_FULL_SCORE 1.8
#define BLUE_ROUTE_RATIO_ZERO_SCORE 2.3
#define BLUE_ROUTE_P95_MIN_SCORE_PA 75.0
#define BLUE_ROUTE_P95_FULL_SCORE_PA 160.0
#define BLUE_ROUTE_P95_ZERO_SCORE_PA 190.0
/* Single-watch gates learned from the combined 7/14, 7/15 and 7/16 data. */
#define BLUE_ROUTE_SECOND_QUARTER_MAX_MEDIAN_PA 130.0

static int compare_float_ascending(const void* lhs, const void* rhs) {
    const float a = *(const float*)lhs;
    const float b = *(const float*)rhs;
    return (a > b) - (a < b);
}

static double clamp01(double value) {
    if (value <= 0.0) return 0.0;
    if (value >= 1.0) return 1.0;
    return value;
}

static float sorted_quantile(float* values, size_t count, double quantile) {
    double position;
    size_t lower;
    size_t upper;
    double fraction;
    if (!values || count == 0U) return NAN;
    qsort(values, count, sizeof(*values), compare_float_ascending);
    position = quantile * (double)(count - 1U);
    lower = (size_t)floor(position);
    upper = (size_t)ceil(position);
    fraction = position - (double)lower;
    return (float)((double)values[lower] * (1.0 - fraction) +
                   (double)values[upper] * fraction);
}

int baro_blue_route_analyze(
        const uint64_t* timestamps_ms,
        const float* pressure_smooth_pa,
        size_t count,
        uint64_t trip_start_ts_ms,
        uint64_t ski_motion_end_ts_ms,
        float* all_delta_scratch,
        float* second_quarter_scratch,
        float* third_quarter_scratch,
        size_t scratch_capacity,
        BaroBlueRouteFeatures* features_out) {
    size_t first = 0U;
    size_t last;
    size_t lag = 0U;
    size_t all_count = 0U;
    size_t second_count = 0U;
    size_t third_count = 0U;
    size_t pressure20_index;
    size_t time30_index;
    size_t i;
    uint64_t duration_ms;
    uint64_t time30_ts_ms;
    double pressure_min;
    double pressure_max;
    double pressure_start;
    double pressure_end;
    double pressure_net;
    double ratio_score;
    double p95_score;
    double base_score;
    double time_to_pressure20_ratio;
    double pressure_progress_at_time30;
    int pressure_difference_matches;
    float second_median;
    float third_median;

    if (!features_out) return -1;
    memset(features_out, 0, sizeof(*features_out));
    features_out->trip_start_ts_ms = trip_start_ts_ms;
    features_out->ski_motion_end_ts_ms = ski_motion_end_ts_ms;
    if (!timestamps_ms || !pressure_smooth_pa || !all_delta_scratch ||
        !second_quarter_scratch || !third_quarter_scratch || count < 2U ||
        scratch_capacity < count || trip_start_ts_ms == 0ULL ||
        ski_motion_end_ts_ms <= trip_start_ts_ms) {
        return -1;
    }

    while (first < count && timestamps_ms[first] < trip_start_ts_ms) ++first;
    if (first >= count || timestamps_ms[first] > ski_motion_end_ts_ms) return -1;
    last = first;
    while (last + 1U < count && timestamps_ms[last + 1U] <= ski_motion_end_ts_ms) {
        ++last;
    }
    if (last <= first) return -1;

    pressure_start = pressure_smooth_pa[first];
    pressure_end = pressure_smooth_pa[last];
    if (!isfinite(pressure_start) || !isfinite(pressure_end)) return -1;
    pressure_min = pressure_start;
    pressure_max = pressure_start;
    for (i = first + 1U; i <= last; ++i) {
        double pressure = pressure_smooth_pa[i];
        if (!isfinite(pressure)) return -1;
        if (pressure < pressure_min) pressure_min = pressure;
        if (pressure > pressure_max) pressure_max = pressure;
    }
    pressure_net = pressure_end - pressure_start;
    features_out->pressure_range_pa = (float)(pressure_max - pressure_min);
    if (features_out->pressure_range_pa < BLUE_ROUTE_MIN_PRESSURE_RANGE_PA ||
        pressure_net <= 0.0) {
        return 0;
    }

    duration_ms = timestamps_ms[last] - timestamps_ms[first];
    if (duration_ms == 0ULL) return 0;
    pressure20_index = first;
    while (pressure20_index < last &&
           clamp01(((double)pressure_smooth_pa[pressure20_index] - pressure_start) /
                   pressure_net) < 0.20) {
        ++pressure20_index;
    }
    time_to_pressure20_ratio =
            (double)(timestamps_ms[pressure20_index] - timestamps_ms[first]) /
            (double)duration_ms;
    time30_ts_ms = timestamps_ms[first] + duration_ms * 3ULL / 10ULL;
    time30_index = first;
    while (time30_index < last && timestamps_ms[time30_index] < time30_ts_ms) {
        ++time30_index;
    }
    pressure_progress_at_time30 = clamp01(
            ((double)pressure_smooth_pa[time30_index] - pressure_start) /
            pressure_net);
    features_out->time_to_pressure20_ratio = (float)time_to_pressure20_ratio;
    features_out->pressure_progress_at_time30 =
            (float)pressure_progress_at_time30;

    lag = first;
    for (i = first; i <= last; ++i) {
        uint64_t target;
        uint64_t delta_duration_ms;
        double delta;
        double progress;
        if (timestamps_ms[i] < BLUE_ROUTE_WINDOW_MS) continue;
        target = timestamps_ms[i] - BLUE_ROUTE_WINDOW_MS;
        while (lag < i && timestamps_ms[lag] < target) ++lag;
        if (lag >= i || timestamps_ms[lag] < trip_start_ts_ms) continue;
        delta_duration_ms = timestamps_ms[i] - timestamps_ms[lag];
        if (delta_duration_ms + BLUE_ROUTE_WINDOW_TOLERANCE_MS <
            BLUE_ROUTE_WINDOW_MS) {
            continue;
        }
        delta = (double)pressure_smooth_pa[i] - pressure_smooth_pa[lag];
        if (!isfinite(delta) || all_count >= scratch_capacity) continue;
        all_delta_scratch[all_count++] = (float)delta;
        progress = clamp01(((double)pressure_smooth_pa[i] - pressure_start) /
                           pressure_net);
        if (progress >= 0.25 && progress < 0.50 &&
            second_count < scratch_capacity) {
            second_quarter_scratch[second_count++] = (float)delta;
        } else if (progress >= 0.50 && progress < 0.75 &&
                   third_count < scratch_capacity) {
            third_quarter_scratch[third_count++] = (float)delta;
        }
    }
    if (all_count < BLUE_ROUTE_MIN_DELTA_COUNT ||
        second_count < BLUE_ROUTE_MIN_QUARTER_COUNT ||
        third_count < BLUE_ROUTE_MIN_QUARTER_COUNT) {
        return 0;
    }

    features_out->delta10_p95_pa = sorted_quantile(all_delta_scratch, all_count, 0.95);
    second_median = sorted_quantile(second_quarter_scratch, second_count, 0.50);
    third_median = sorted_quantile(third_quarter_scratch, third_count, 0.50);
    if (!isfinite(features_out->delta10_p95_pa) ||
        !isfinite(second_median) || !isfinite(third_median) ||
        second_median < 10.0f) {
        return 0;
    }

    features_out->second_quarter_delta10_median_pa = second_median;
    features_out->third_quarter_delta10_median_pa = third_median;
    features_out->middle_ratio = third_median / second_median;
    ratio_score = clamp01((BLUE_ROUTE_RATIO_ZERO_SCORE -
                           features_out->middle_ratio) /
                          (BLUE_ROUTE_RATIO_ZERO_SCORE -
                           BLUE_ROUTE_RATIO_FULL_SCORE));
    p95_score = clamp01((BLUE_ROUTE_P95_ZERO_SCORE_PA -
                         features_out->delta10_p95_pa) /
                        (BLUE_ROUTE_P95_ZERO_SCORE_PA -
                         BLUE_ROUTE_P95_FULL_SCORE_PA));
    base_score = ratio_score * p95_score;
    features_out->base_blue_score = (float)base_score;
    pressure_difference_matches =
            features_out->delta10_p95_pa >= BLUE_ROUTE_P95_MIN_SCORE_PA &&
            second_median <= BLUE_ROUTE_SECOND_QUARTER_MAX_MEDIAN_PA;
    features_out->blue_probability =
            pressure_difference_matches ? (float)base_score : 0.0f;
    features_out->valid = 1;
    return 1;
}
