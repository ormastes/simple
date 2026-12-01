#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int64_t __real_rt_vulkan_async_session_acquire(int64_t session);
extern bool __real_rt_vulkan_end_compute(int64_t command);
extern int64_t __real_rt_vulkan_async_session_submit(int64_t session, int64_t token);
extern int64_t __real_rt_vulkan_async_session_recover(int64_t session);

static int64_t acquired_session;
static int64_t acquired_token;
static bool injected;

static bool fault_is(const char *name)
{
    const char *fault = getenv("SIMPLE_TEST_VULKAN_POST_ACQUIRE_FAULT");
    return fault && strcmp(fault, name) == 0;
}

int64_t __wrap_rt_vulkan_async_session_acquire(int64_t session)
{
    int64_t token = __real_rt_vulkan_async_session_acquire(session);
    if (token > 0) {
        acquired_session = session;
        acquired_token = token;
        fprintf(stderr, "VULKAN_TILE_FAULT acquired token=%" PRId64 "\n", token);
    }
    return token;
}

bool __wrap_rt_vulkan_end_compute(int64_t command)
{
    if (!injected && acquired_token > 0 && command > 0 && fault_is("record")) {
        injected = true;
        fprintf(stderr, "VULKAN_TILE_FAULT injected phase=record token=%" PRId64 "\n", acquired_token);
        return false;
    }
    return __real_rt_vulkan_end_compute(command);
}

int64_t __wrap_rt_vulkan_async_session_submit(int64_t session, int64_t token)
{
    if (!injected && session == acquired_session && token == acquired_token &&
        token > 0 && fault_is("submit")) {
        injected = true;
        fprintf(stderr, "VULKAN_TILE_FAULT injected phase=submit token=%" PRId64 "\n", token);
        return 0;
    }
    fprintf(stderr, "VULKAN_TILE_FAULT forwarded_submit token=%" PRId64 "\n", token);
    return __real_rt_vulkan_async_session_submit(session, token);
}

int64_t __wrap_rt_vulkan_async_session_recover(int64_t session)
{
    int64_t result = __real_rt_vulkan_async_session_recover(session);
    if (injected && session == acquired_session) {
        fprintf(stderr, "VULKAN_TILE_FAULT recovery token=%" PRId64 " status=%" PRId64 "\n",
                acquired_token, result);
    }
    return result;
}
