#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "runtime.h"
#include "simple_gpu_provider_abi_v1.h"

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "failed: %s\n", #expr); return 1; } } while (0)

int main(void) {
    const int64_t backend = 1;
    CHECK(rt_gpu_provider_loaded(backend));
    int64_t identity = rt_gpu_provider_identity(backend);
    int64_t generation = rt_gpu_provider_generation(backend);
    CHECK(identity == INT64_C(0x43554441414e4431) && generation > 0);
    int64_t mapping = rt_cuda_provider_mapping_retain_v1(identity, generation);
    CHECK(mapping > 0);
    int64_t device = rt_cuda_provider_mapping_selected_identity_v1(mapping, identity, generation);
    CHECK(device > 0);
    int64_t context = rt_cuda_provider_context_create_detached_v1(mapping, identity, generation);
    CHECK(context > 0);
    CHECK(rt_cuda_provider_mapping_release_v1(mapping, identity, generation) == SIMPLE_GPU_STATUS_BUSY);
    int64_t scope = rt_cuda_provider_context_scope_enter_v1(mapping, identity, generation, context);
    CHECK(scope > 0);
    CHECK(rt_cuda_provider_context_scope_leave_v1(mapping, identity, generation, scope) == 0);
    CHECK(rt_cuda_provider_context_destroy_detached_v1(mapping, identity, generation, context) == 0);
    CHECK(rt_cuda_provider_mapping_release_v1(mapping, identity, generation) == 0);
    printf("detached_context_lifecycle=pass device=%lld generation=%lld\n",
           (long long)device, (long long)generation);
    return 0;
}
