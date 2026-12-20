/* Exercise the genuine async owner and injected scan recording via a test DSO.
 * The unrelated legacy/graphics surface remains outside this bind smoke.
 */
#include "runtime.h"
#include <assert.h>
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Raw provider-side prototypes. The hosted runtime owns text marshalling
 * for Simple callers. This harness exercises the provider ABI directly. */
int64_t rt_vulkan_get_device(void);
const char *rt_vulkan_selected_device_identity_v1(int64_t);
int64_t rt_vulkan_alloc_buffer(int64_t, int64_t);
int64_t rt_vulkan_copy_to_buffer_raw(int64_t, int64_t, int64_t, int64_t);
int64_t rt_vulkan_free_buffer(int64_t);
int64_t rt_vulkan_compile_spirv_raw(int64_t, int64_t);
int64_t rt_vulkan_create_compute_pipeline_raw(int64_t, int64_t, int64_t, int64_t);
int64_t rt_vulkan_create_descriptor_set(int64_t);
int64_t rt_vulkan_bind_buffer(int64_t, int64_t, int64_t);
int64_t rt_vulkan_bind_pipeline(int64_t, int64_t);
int64_t rt_vulkan_bind_descriptors(int64_t, int64_t);
int64_t rt_vulkan_push_constants_raw(int64_t, int64_t, int64_t, int64_t);
int64_t rt_vulkan_dispatch(int64_t, int64_t, int64_t, int64_t);
int64_t rt_vulkan_end_compute(int64_t);
int64_t rt_vulkan_destroy_descriptor_set(int64_t);
int64_t rt_vulkan_destroy_pipeline(int64_t);
int64_t rt_vulkan_destroy_shader(int64_t);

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
    BIND(rt_vulkan_async_session_static_origin_v1);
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
    BIND(rt_vulkan_get_device);
    BIND(rt_vulkan_selected_device_identity_v1);
    BIND(rt_vulkan_alloc_buffer);
    BIND(rt_vulkan_copy_to_buffer_raw);
    BIND(rt_vulkan_free_buffer);
    BIND(rt_vulkan_compile_spirv_raw);
    BIND(rt_vulkan_create_compute_pipeline_raw);
    BIND(rt_vulkan_create_descriptor_set);
    BIND(rt_vulkan_bind_buffer);
    BIND(rt_vulkan_bind_pipeline);
    BIND(rt_vulkan_bind_descriptors);
    BIND(rt_vulkan_push_constants_raw);
    BIND(rt_vulkan_dispatch);
    BIND(rt_vulkan_end_compute);
    BIND(rt_vulkan_destroy_descriptor_set);
    BIND(rt_vulkan_destroy_pipeline);
    BIND(rt_vulkan_destroy_shader);
    assert(fn_rt_vulkan_get_device() == 0);
    install();
    const int64_t device = fn_rt_vulkan_get_device();
    assert(device > 0);
    assert(strcmp(fn_rt_vulkan_selected_device_identity_v1(device),
        "00000000000000000000000000000071:00000000000000000000000000000072") == 0);
    assert(strcmp(fn_rt_vulkan_selected_device_identity_v1(device + 1), "") == 0);

    const uint32_t shader_header[] = {0x07230203, 0x10000, 0, 1, 0};
    const int64_t shader = fn_rt_vulkan_compile_spirv_raw(
        (int64_t)(intptr_t)shader_header, sizeof(shader_header));
    assert(shader > 0);
    const int64_t pipeline = fn_rt_vulkan_create_compute_pipeline_raw(
        shader, (int64_t)(intptr_t)"main", 4, 12);
    assert(pipeline > 0);
    const int64_t buffer = fn_rt_vulkan_alloc_buffer(256, 0x80);
    assert(buffer > 0 && fn_rt_vulkan_alloc_buffer(0, 0x80) == 0);
    const uint32_t input[] = {7, 17, 9};
    const int64_t source = (int64_t)(intptr_t)input;
    assert(fn_rt_vulkan_copy_to_buffer_raw(buffer, source, sizeof(input), 250) == 0);
    assert(fn_rt_vulkan_copy_to_buffer_raw(buffer, source, sizeof(input), 0) == 1);
    const int64_t descriptor = fn_rt_vulkan_create_descriptor_set(pipeline);
    assert(descriptor > 0);
    assert(fn_rt_vulkan_bind_buffer(descriptor, 1, buffer) == 0);
    assert(fn_rt_vulkan_bind_buffer(descriptor, 0, buffer) == 1);
    assert(fn_rt_vulkan_async_session_supported() == 1);
    const int64_t session = fn_rt_vulkan_async_session_create_with_wait(3, 0);
    /* An injected shared library cannot attest to a static main-image owner. */
    assert(fn_rt_vulkan_async_session_static_origin_v1(session, 1) == 0);
    assert(session > 0);
    const int64_t token = fn_rt_vulkan_async_session_acquire(session);
    const int64_t command = fn_rt_vulkan_async_session_command(session, token);
    assert(token > 0 && command > 0);
    assert(fn_rt_vulkan_bind_pipeline(command + 1000, pipeline) == 0);
    assert(fn_rt_vulkan_bind_pipeline(command, pipeline) == 1);
    assert(fn_rt_vulkan_bind_descriptors(command, descriptor) == 1);
    assert(fn_rt_vulkan_dispatch(command, 1, 1, 1) == 0);
    assert(fn_rt_vulkan_push_constants_raw(command, pipeline, source, sizeof(input)) == 1);
    assert(fn_rt_vulkan_dispatch(command, 1, 1, 1) == 1);
    assert(fn_rt_vulkan_end_compute(command) == 1);
    assert(fn_rt_vulkan_async_session_submit(session, token) == -2);
    assert(fn_rt_vulkan_async_session_poll(session, token) == -2);
    assert(fn_rt_vulkan_async_session_receipt(session, 1) == 0);
    assert(fn_rt_vulkan_async_session_recover(session + 1000) == -1);
    assert(fn_rt_vulkan_copy_to_buffer_raw(buffer, source, sizeof(input), 0) == 0);
    assert(fn_rt_vulkan_destroy_descriptor_set(descriptor) == 0);
    assert(fn_rt_vulkan_free_buffer(buffer) == 0);
    assert(fn_rt_vulkan_async_session_recover(session) == 1);
    const int64_t snapshot = fn_rt_vulkan_async_session_snapshot(session);
    assert(snapshot > 0 && fn_rt_vulkan_async_session_snapshot_word(session, snapshot, 22) == 1);
    assert(fn_rt_vulkan_async_session_snapshot_word(session, snapshot, 20) == 256);
    assert(fn_rt_vulkan_destroy_descriptor_set(descriptor) == 1);
    assert(fn_rt_vulkan_free_buffer(buffer) == 1);
    assert(fn_rt_vulkan_free_buffer(buffer) == 0);
    assert(fn_rt_vulkan_destroy_pipeline(pipeline) == 1);
    assert(fn_rt_vulkan_destroy_shader(shader) == 1);
    assert(fn_rt_vulkan_async_session_close(session) == 1);
    assert(fn_rt_vulkan_async_session_receipt(session, 1) == 0);
    (void)dlerror();
    assert(dlsym(image, "rt_vulkan_present_buffer") == NULL && dlerror() != NULL);
    assert(dlclose(image) == 0);
    puts("PASS: exact scan recording and buffer pin through Unknown recovery, no completion receipt");
    return 0;
}
