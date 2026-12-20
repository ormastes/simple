/* Live hardware selfcheck for runtime_d3d12_core.c fences, timestamps & submissions.
 * Skips (exit 0) when no D3D12 hardware device is available or off Windows.
 */
#include <stdint.h>
#include <stdio.h>

int64_t rt_d3d12_hardware_adapter_identity(void);
int64_t rt_d3d12_create_fence(void);
int64_t rt_d3d12_wait_fence(int64_t fence_id, int64_t timeout_ms);
int64_t rt_d3d12_destroy_fence(int64_t fence_id);
int64_t rt_d3d12_timestamp_queries_supported(void);
int64_t rt_d3d12_create_timestamp_query(void);
int64_t rt_d3d12_begin_timestamp_query(int64_t ts_id);
int64_t rt_d3d12_end_timestamp_query(int64_t ts_id);
int64_t rt_d3d12_resolve_timestamp_ns(int64_t ts_id, int64_t out_info_ptr);
int64_t rt_d3d12_destroy_timestamp_query(int64_t ts_id);
int64_t rt_d3d12_scale_timestamp_ns(int64_t t0, int64_t t1, int64_t freq, int64_t disjoint);
int64_t rt_d3d12_submission_submit(void);
int64_t rt_d3d12_submission_poll(int64_t submission_id);
int64_t rt_d3d12_submission_complete(int64_t submission_id);
int64_t rt_d3d12_submission_retire(int64_t submission_id);
int64_t rt_d3d12_submission_abandon(int64_t submission_id);

#define CHECK(cond, msg)                                                 \
    do {                                                                 \
        if (!(cond)) {                                                   \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, msg); \
            return 1;                                                    \
        }                                                                \
    } while (0)

int main(void) {
    int64_t id = rt_d3d12_hardware_adapter_identity();
    if (id <= 0) {
        printf("SKIP d3d12_core_selfcheck: no D3D12 hardware device\n");
        return 0;
    }
    printf("[d3d12-core-selfcheck] hardware adapter identity=0x%016llx\n", (unsigned long long)id);

    /* Fail-closed invalid-handle & disjoint scaling checks */
    CHECK(rt_d3d12_wait_fence(0, 0) == -1, "wait_fence(0) must return -1");
    CHECK(rt_d3d12_wait_fence(-1, 50) == -1, "wait_fence(-1) must return -1");
    CHECK(rt_d3d12_wait_fence(999999, 50) == -1, "wait_fence(invalid) must return -1");
    CHECK(rt_d3d12_destroy_fence(0) == 0, "destroy_fence(0) must return 0");
    CHECK(rt_d3d12_resolve_timestamp_ns(0, 0) == -1, "resolve_timestamp_ns(0) must return -1");
    CHECK(rt_d3d12_scale_timestamp_ns(1000, 20200, 19200000, 0) == 1000000, "scale 1ms failed");
    CHECK(rt_d3d12_scale_timestamp_ns(1000, 20200, 19200000, 1) == 0, "scale disjoint failed");
    CHECK(rt_d3d12_scale_timestamp_ns(1000, 20200, 0, 0) == 0, "scale freq=0 failed");

    /* Real D3D12 fence create/wait/destroy */
    {
        int64_t fence = rt_d3d12_create_fence();
        CHECK(fence > 0, "rt_d3d12_create_fence must succeed");
        CHECK(rt_d3d12_wait_fence(fence, 5000) == 1, "rt_d3d12_wait_fence must return 1");
        CHECK(rt_d3d12_destroy_fence(fence) == 1, "rt_d3d12_destroy_fence must return 1");
        CHECK(rt_d3d12_wait_fence(fence, 0) == -1, "post-destroy wait must return -1");
        printf("[d3d12-core-selfcheck] rt_d3d12 fence PASSED (fence=%lld)\n", (long long)fence);
    }

    /* Real D3D12 GPU timestamp query */
    {
        int64_t info[4] = {0, 0, 0, 0};
        int64_t ts_id;
        int64_t ns;
        CHECK(rt_d3d12_timestamp_queries_supported() == 1, "timestamp_queries_supported must return 1");
        ts_id = rt_d3d12_create_timestamp_query();
        CHECK(ts_id > 0, "create_timestamp_query must succeed");
        CHECK(rt_d3d12_begin_timestamp_query(ts_id) == 1, "begin failed");
        CHECK(rt_d3d12_end_timestamp_query(ts_id) == 1, "end failed");
        ns = rt_d3d12_resolve_timestamp_ns(ts_id, (int64_t)(uintptr_t)info);
        CHECK(ns >= 0, "resolve_timestamp_ns must be >= 0");
        CHECK(info[2] > 0, "GPU timestamp frequency must be > 0");
        CHECK(rt_d3d12_destroy_timestamp_query(ts_id) == 1, "destroy_timestamp_query failed");
        printf("[d3d12-core-selfcheck] rt_d3d12 GPU timestamps PASSED (t0=%lld t1=%lld freq=%lld Hz ns=%lld)\n",
               (long long)info[0], (long long)info[1], (long long)info[2], (long long)ns);
    }

    /* Real D3D12 submission lifecycle */
    {
        int64_t sub = rt_d3d12_submission_submit();
        int64_t phase;
        int spins = 0;
        CHECK(sub > 0, "submission_submit must succeed");
        phase = rt_d3d12_submission_poll(sub);
        while (phase == 1 && spins < 2000) {
            phase = rt_d3d12_submission_poll(sub);
            spins++;
        }
        CHECK(phase == 2, "submission must reach gpu_finished (2)");
        CHECK(rt_d3d12_submission_complete(sub) == 3, "submission_complete must return 3");
        CHECK(rt_d3d12_submission_retire(sub) == 4, "submission_retire must return 4");
        CHECK(rt_d3d12_submission_poll(sub) == 4, "retired submission poll must return 4");
        printf("[d3d12-core-selfcheck] rt_d3d12 submission lifecycle PASSED (sub=%lld)\n", (long long)sub);
    }

    printf("PASS d3d12_core_selfcheck\n");
    return 0;
}
