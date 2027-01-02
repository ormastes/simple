/* Unit test for Darwin compressor-aware process memory accounting (M2b).
 * Verifies struct rusage_info_v2 / proc_taskallinfo ABI offsets pinned by
 * darwin_image_owner.spl and verifies spl_mem_limit_read_rss_bytes() in
 * runtime_memory_limit.h accounts for max(pti_resident_size, ri_phys_footprint)
 * and reflects newly dirtied anonymous pages. */
#if !defined(__APPLE__)
#include <stdio.h>
int main(void) {
    puts("SKIP: darwin_phys_footprint_test is Darwin-only");
    return 0;
}
#else

#include "platform/runtime_memory_limit.h"

#include <assert.h>
#include <libproc.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/proc_info.h>
#include <sys/resource.h>
#include <unistd.h>

/* Pin ABI constants mirrored in src/lib/nogc_sync_mut/io/darwin_image_owner.spl. */
_Static_assert(RUSAGE_INFO_V2 == 2,
               "DARWIN_RUSAGE_INFO_V2 in darwin_image_owner.spl must match RUSAGE_INFO_V2");
_Static_assert(sizeof(struct rusage_info_v2) == 160,
               "DARWIN_RUSAGE_INFO_V2_SIZE in darwin_image_owner.spl must match sizeof(rusage_info_v2)");
_Static_assert(offsetof(struct rusage_info_v2, ri_phys_footprint) == 72,
               "DARWIN_RI_PHYS_FOOTPRINT_OFFSET in darwin_image_owner.spl must match offsetof(ri_phys_footprint)");
_Static_assert(sizeof(((struct rusage_info_v2 *)0)->ri_phys_footprint) == 8,
               "ri_phys_footprint must be 64-bit");
_Static_assert(PROC_PIDTASKALLINFO == 2,
               "DARWIN_PROC_PIDTASKALLINFO in darwin_image_owner.spl must match PROC_PIDTASKALLINFO");
_Static_assert(sizeof(struct proc_taskallinfo) == 232,
               "DARWIN_PROC_TASKALLINFO_SIZE in darwin_image_owner.spl must match sizeof(proc_taskallinfo)");
_Static_assert(offsetof(struct proc_taskallinfo, ptinfo.pti_resident_size) == 144,
               "DARWIN_PTI_RESIDENT_SIZE_OFFSET in darwin_image_owner.spl must match offsetof(pti_resident_size)");

static void check_baseline_max_invariant(void) {
    pid_t self_pid = getpid();
    struct proc_taskinfo ti;
    memset(&ti, 0, sizeof(ti));
    int ti_got = proc_pidinfo(self_pid, PROC_PIDTASKINFO, 0, &ti, (int)sizeof(ti));
    assert(ti_got == (int)sizeof(ti));
    assert(ti.pti_resident_size > 0);

    struct rusage_info_v2 ri;
    memset(&ri, 0, sizeof(ri));
    int ri_rc = proc_pid_rusage(self_pid, RUSAGE_INFO_V2, (rusage_info_t *)&ri);
    assert(ri_rc == 0);
    assert(ri.ri_phys_footprint > 0);

    uint64_t expected_min = (uint64_t)ti.pti_resident_size;
    if ((uint64_t)ri.ri_phys_footprint > expected_min) {
        expected_min = (uint64_t)ri.ri_phys_footprint;
    }

    uint64_t reported = spl_mem_limit_read_rss_bytes();
    assert(reported > 0);
    /* Allow minor page-level jitter between consecutive syscalls, while ensuring
     * reported memory is within 1 MiB of max(pti_resident_size, ri_phys_footprint). */
    assert(reported + (1024ULL * 1024ULL) >= expected_min);
    assert(reported >= (uint64_t)ti.pti_resident_size ||
           reported + (1024ULL * 1024ULL) >= (uint64_t)ti.pti_resident_size);
}

static void check_dirty_pages_accounted(void) {
    const size_t alloc_bytes = 8ULL * 1024ULL * 1024ULL;
    uint64_t before = spl_mem_limit_read_rss_bytes();
    assert(before > 0);

    unsigned char *buf = (unsigned char *)malloc(alloc_bytes);
    assert(buf != NULL);
    /* Touch every 4 KiB page with non-zero bytes so the kernel faults physical
     * dirty pages rather than mapping the zero page. */
    for (size_t off = 0; off < alloc_bytes; off += 4096) {
        buf[off] = (unsigned char)((off >> 12) ^ 0x5A);
    }

    pid_t self_pid = getpid();
    struct proc_taskinfo ti;
    memset(&ti, 0, sizeof(ti));
    assert(proc_pidinfo(self_pid, PROC_PIDTASKINFO, 0, &ti, (int)sizeof(ti)) == (int)sizeof(ti));

    struct rusage_info_v2 ri;
    memset(&ri, 0, sizeof(ri));
    assert(proc_pid_rusage(self_pid, RUSAGE_INFO_V2, (rusage_info_t *)&ri) == 0);

    uint64_t after = spl_mem_limit_read_rss_bytes();
    assert(after > before);
    assert(after - before >= 4ULL * 1024ULL * 1024ULL);
    assert(after >= (uint64_t)ti.pti_resident_size ||
           after + (1024ULL * 1024ULL) >= (uint64_t)ti.pti_resident_size);
    assert(after >= (uint64_t)ri.ri_phys_footprint ||
           after + (1024ULL * 1024ULL) >= (uint64_t)ri.ri_phys_footprint);

    /* Read back a byte so the compiler cannot elide the writes before free. */
    assert(buf[0] == 0x5A);
    free(buf);
}

int main(void) {
    check_baseline_max_invariant();
    check_dirty_pages_accounted();
    puts("darwin_phys_footprint_test: PASS");
    return 0;
}
#endif
