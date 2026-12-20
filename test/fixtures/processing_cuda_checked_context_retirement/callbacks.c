#include <stdint.h>
#include <stdlib.h>

static int64_t scan_calls;
static int64_t tile_calls;
static int64_t module_loads;
static int64_t function_lookups;

/* Link with --wrap for these symbols and rt_cuda_ctx_destroy. The native
   Simple calls use opaque text spans, which this mock does not dereference. */
int64_t __wrap_rt_cuda_module_load_data(const void *ptx) {
    if (ptx == NULL) {
        abort();
    }
    return 0x3000 + ++module_loads;
}

int64_t __wrap_rt_cuda_module_get_function(int64_t module, const void *name) {
    if (module != 0x3000 + module_loads || name == NULL) {
        abort();
    }
    return 0x4000 + ++function_lookups;
}

int64_t __wrap_rt_cuda_ctx_destroy(int64_t context) {
    switch (context) {
    case 0x1002:
        ++scan_calls;
        return 0;
    case 0x2002:
        ++tile_calls;
        return tile_calls == 1 ? 999 : 0;
    default:
        abort();
    }
}

int64_t rt_fixture_cuda_destroy_calls(int64_t context) {
    switch (context) {
    case 0x1002:
        return scan_calls;
    case 0x2002:
        return tile_calls;
    default:
        abort();
    }
}
