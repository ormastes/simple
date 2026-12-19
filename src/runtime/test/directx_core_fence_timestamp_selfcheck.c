/* Live hardware selfcheck for runtime_directx_core.c fences & D3D11 GPU timestamps.
 * Skips (exit 0) when no D3D11 hardware device is available or off Windows.
 */
#include <stdint.h>
#include <stdio.h>

int64_t rt_directx_hardware_adapter_identity(void);
int64_t rt_directx_create_fence(void);
int64_t rt_directx_wait_fence(int64_t fence_id, int64_t timeout_ms);
int64_t rt_directx_destroy_fence(int64_t fence_id);
int64_t rt_directx_timestamp_queries_supported(void);
int64_t rt_directx_create_timestamp_query(void);
int64_t rt_directx_begin_timestamp_query(int64_t ts_id);
int64_t rt_directx_end_timestamp_query(int64_t ts_id);
int64_t rt_directx_resolve_timestamp_ns(int64_t ts_id, int64_t out_info_ptr);
int64_t rt_directx_destroy_timestamp_query(int64_t ts_id);
int64_t rt_directx_scale_timestamp_ns(int64_t t0, int64_t t1, int64_t freq, int64_t disjoint);

#define CHECK(cond, msg)                                                 \
    do {                                                                 \
        if (!(cond)) {                                                   \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, msg); \
            return 1;                                                    \
        }                                                                \
    } while (0)

int main(void) {
    int64_t id = rt_directx_hardware_adapter_identity();
    if (id <= 0) {
        printf("SKIP directx_core_fence_timestamp_selfcheck: no D3D11 hardware device\n");
        return 0;
    }

    /* Fail-closed invalid-handle & disjoint scaling checks */
    CHECK(rt_directx_wait_fence(0, 0) == -1, "wait_fence(0) must return -1");
    CHECK(rt_directx_wait_fence(-1, 50) == -1, "wait_fence(-1) must return -1");
    CHECK(rt_directx_wait_fence(999999, 50) == -1, "wait_fence(invalid) must return -1");
    CHECK(rt_directx_destroy_fence(0) == 0, "destroy_fence(0) must return 0");
    CHECK(rt_directx_resolve_timestamp_ns(0, 0) == -1, "resolve_timestamp_ns(0) must return -1");
    CHECK(rt_directx_scale_timestamp_ns(1000, 20200, 19200000, 0) == 1000000,
          "scale 1ms exact failed");
    CHECK(rt_directx_scale_timestamp_ns(1000, 20200, 19200000, 1) == 0,
          "scale disjoint=1 must return 0");
    CHECK(rt_directx_scale_timestamp_ns(1000, 20200, 0, 0) == 0,
          "scale freq=0 must return 0");

    /* Real fence create/wait/destroy */
    {
        int64_t fence = rt_directx_create_fence();
        CHECK(fence > 0, "rt_directx_create_fence must succeed");
        CHECK(rt_directx_wait_fence(fence, 5000) == 1, "rt_directx_wait_fence must return 1");
        CHECK(rt_directx_wait_fence(fence, 0) == 1, "rt_directx_wait_fence repeat must return 1");
        CHECK(rt_directx_destroy_fence(fence) == 1, "rt_directx_destroy_fence must return 1");
        CHECK(rt_directx_wait_fence(fence, 0) == -1, "post-destroy wait must return -1");
        printf("[core-selfcheck] rt_directx fence create/wait/destroy PASSED (fence=%lld)\n",
               (long long)fence);
    }

    /* Real timestamp query probe + bracketed resolve */
    {
        int64_t supported = rt_directx_timestamp_queries_supported();
        int64_t ts_id;
        int64_t info[4] = { 0, 0, 0, 0 };
        int64_t ns;
        CHECK(supported == 1, "rt_directx_timestamp_queries_supported must return 1");
        ts_id = rt_directx_create_timestamp_query();
        CHECK(ts_id > 0, "rt_directx_create_timestamp_query must succeed");
        CHECK(rt_directx_begin_timestamp_query(ts_id) == 1, "begin failed");
        CHECK(rt_directx_end_timestamp_query(ts_id) == 1, "end failed");
        ns = rt_directx_resolve_timestamp_ns(ts_id, (int64_t)(uintptr_t)info);
        CHECK(ns >= 0, "resolve_timestamp_ns must be >= 0");
        CHECK(info[2] > 0, "GPU frequency must be > 0");
        if (info[3] != 0) {
            CHECK(ns == 0, "disjoint timestamp must return 0");
        }
        CHECK(rt_directx_destroy_timestamp_query(ts_id) == 1, "destroy_timestamp_query failed");
        CHECK(rt_directx_resolve_timestamp_ns(ts_id, 0) == -1, "post-destroy resolve must return -1");
        printf("[core-selfcheck] rt_directx GPU timestamps PASSED (t0=%lld t1=%lld freq=%lld Hz disjoint=%lld ns=%lld)\n",
               (long long)info[0], (long long)info[1], (long long)info[2],
               (long long)info[3], (long long)ns);
    }

    printf("PASS directx_core_fence_timestamp_selfcheck\n");
    return 0;
}
