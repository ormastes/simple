/* Exercise the genuine native async owner via a test-only DSO and C ABI.
 * This lane deliberately leaves the hosted loader's legacy core unavailable.
 */
#include "runtime.h"
#include <assert.h>
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>

static void *symbol(void *library, const char *name) {
    (void)dlerror();
    void *address = dlsym(library, name);
    const char *failure = dlerror();
    if (failure || !address) {
        fprintf(stderr, "required ABI symbol missing: %s (%s)\n",
                name, failure ? failure : "null");
        abort();
    }
    return address;
}

#define BIND(name) __typeof__(&name) fn_##name = (__typeof__(&name))symbol(image, #name)
#define PRESENT(name) ((void)(__typeof__(&name))symbol(image, #name))

int main(int argc, char **argv) {
    assert(argc == 2);
    void *image = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (image == NULL) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    int64_t (*abi_version)(void) = symbol(image, "rt_simple_gpu_provider_abi_version");
    int64_t (*backend_bits)(void) = symbol(image, "rt_simple_gpu_provider_backend_bits");
    void (*install)(void) = symbol(image, "simple_test_vulkan_install_unknown_device");
    assert(abi_version() == 1 && backend_bits() == 2);
    BIND(rt_vulkan_async_session_supported);
    BIND(rt_vulkan_async_session_create_with_wait);
    BIND(rt_vulkan_async_session_acquire);
    BIND(rt_vulkan_async_session_command);
    BIND(rt_vulkan_async_session_submit);
    BIND(rt_vulkan_async_session_poll);
    BIND(rt_vulkan_async_session_receipt);
    BIND(rt_vulkan_async_session_recover);
    BIND(rt_vulkan_async_session_close);
    BIND(rt_vulkan_async_session_snapshot);
    BIND(rt_vulkan_async_session_snapshot_word);
    PRESENT(rt_vulkan_async_session_create);
    PRESENT(rt_vulkan_async_session_retire);
    PRESENT(rt_vulkan_async_session_cancel);
    PRESENT(rt_vulkan_async_session_capacity);
    PRESENT(rt_vulkan_async_session_in_flight);
    PRESENT(rt_vulkan_async_session_published_sequence);
    PRESENT(rt_vulkan_async_session_abandon_device);
    install();
    assert(fn_rt_vulkan_async_session_supported() == 1);
    const int64_t session = fn_rt_vulkan_async_session_create_with_wait(3, 0);
    assert(session > 0);
    const int64_t token = fn_rt_vulkan_async_session_acquire(session);
    assert(token > 0 && fn_rt_vulkan_async_session_command(session, token) > 0);
    assert(fn_rt_vulkan_async_session_submit(session, token) == -2);
    assert(fn_rt_vulkan_async_session_poll(session, token) == -2);
    assert(fn_rt_vulkan_async_session_receipt(session, 1) == 0);
    assert(fn_rt_vulkan_async_session_recover(session + 1000) == -1);
    assert(fn_rt_vulkan_async_session_recover(session) == 1);
    const int64_t snapshot = fn_rt_vulkan_async_session_snapshot(session);
    assert(snapshot > 0 && fn_rt_vulkan_async_session_snapshot_word(session, snapshot, 22) == 1);
    assert(fn_rt_vulkan_async_session_close(session) == 1);
    assert(fn_rt_vulkan_async_session_receipt(session, 1) == 0);
    (void)dlerror();
    assert(dlsym(image, "rt_vulkan_alloc_buffer") == NULL && dlerror() != NULL);
    assert(dlclose(image) == 0);
    puts("PASS: actual async extension ABI through dlopen, exact Unknown recovery, no completion receipt");
    return 0;
}
