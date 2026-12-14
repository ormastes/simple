/* Run from repository root (macOS):
 * cc -std=gnu11 -O2 -Wall -Wextra -Werror -Isrc/runtime \
 *   src/runtime/test/rt_memory_headroom_darwin_selfcheck.c \
 *   src/runtime/runtime_memory_headroom.c -o /tmp/rt_memory_headroom_darwin_selfcheck
 * /tmp/rt_memory_headroom_darwin_selfcheck
 */
#if !defined(__APPLE__)
#include <stdio.h>
int main(void) {
    puts("rt_memory_headroom_darwin_selfcheck: SKIP (requires macOS)");
    return 0;
}
#else
#include "../runtime.h"
#include <assert.h>
#include <inttypes.h>
#include <mach/mach_host.h>
#include <mach/mach_init.h>
#include <mach/mach_port.h>
#include <mach/vm_statistics.h>
#include <stdio.h>
#include <string.h>
#include <sys/sysctl.h>

int main(void) {
    uint64_t total_mem = 0;
    size_t total_len = sizeof(total_mem);
    assert(sysctlbyname("hw.memsize", &total_mem, &total_len, NULL, 0) == 0);
    assert(total_len == sizeof(total_mem));
    assert(total_mem > 0);

    mach_port_t host = mach_host_self();
    vm_size_t page_size = 0;
    assert(host_page_size(host, &page_size) == KERN_SUCCESS);
    assert(page_size > 0);
    vm_statistics64_data_t vmstat;
    memset(&vmstat, 0, sizeof(vmstat));
    mach_msg_type_number_t count = HOST_VM_INFO64_COUNT;
    assert(host_statistics64(host, HOST_VM_INFO64, (host_info64_t)&vmstat, &count) == KERN_SUCCESS);
    mach_port_deallocate(mach_task_self(), host);

    int64_t headroom = rt_host_memory_headroom_bytes_v1();
    assert(headroom > 0);
    assert((uint64_t)headroom <= total_mem);

    uint64_t oracle_pages = (uint64_t)vmstat.free_count + (uint64_t)vmstat.inactive_count +
                            (uint64_t)vmstat.speculative_count + (uint64_t)vmstat.purgeable_count;
    uint64_t oracle = oracle_pages * (uint64_t)page_size;
    if (oracle > total_mem) oracle = total_mem;

    uint64_t diff = (uint64_t)headroom > oracle
        ? (uint64_t)headroom - oracle
        : oracle - (uint64_t)headroom;
    uint64_t tolerance = (256ULL * 1024ULL * 1024ULL) + (total_mem / 16ULL);
    assert(diff <= tolerance);

    int64_t mb = headroom / 1048576;
    assert(mb > 0);
    printf("[MEM] START: headroom %" PRId64 " MB (total=%" PRIu64 " MiB, oracle=%" PRIu64 " MB)\n",
           mb, total_mem / 1048576ULL, oracle / 1048576ULL);
    puts("rt_memory_headroom_darwin_selfcheck: PASS");
    return 0;
}
#endif
