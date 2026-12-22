#ifndef RT_NATIVE_CODE_PROBE_PRIVATE_H
#define RT_NATIVE_CODE_PROBE_PRIVATE_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "runtime_value.h"

#if defined(_WIN32) || defined(_WIN64)
    #include <windows.h>
#else
    #include <dlfcn.h>
    #if (defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) || defined(__OpenBSD__))
        #include <link.h>
        #ifndef SPL_THREAD_HAVE_PHDR_ITERATE
            #define SPL_THREAD_HAVE_PHDR_ITERATE 1
        #endif
    #endif
    #if defined(__linux__)
        #include <errno.h>
        #include <fcntl.h>
        #include <sys/syscall.h>
        #include <sys/uio.h>
        #include <unistd.h>
    #endif
    #if defined(__APPLE__)
        #include <mach/mach.h>
        #include <mach/mach_vm.h>
    #endif
#endif

extern int64_t rt_closure_func_ptr(int64_t closure_value);

#if defined(SPL_THREAD_HAVE_PHDR_ITERATE)
typedef struct {
    uintptr_t addr;
    size_t    bytes;
    uint32_t  flag; /* PF_X or PF_R */
    int       found;
} SplSegmentProbe;

static int spl_segment_probe(struct dl_phdr_info* info, size_t size, void* raw) {
    (void)size;
    SplSegmentProbe* probe = (SplSegmentProbe*)raw;
    for (size_t i = 0; i < (size_t)info->dlpi_phnum; i++) {
        const ElfW(Phdr)* ph = &info->dlpi_phdr[i];
        if (ph->p_type != PT_LOAD || (ph->p_flags & probe->flag) == 0) continue;
        uintptr_t lo = (uintptr_t)info->dlpi_addr + (uintptr_t)ph->p_vaddr;
        if (probe->addr >= lo && probe->addr - lo < (uintptr_t)ph->p_memsz &&
            probe->bytes <= (uintptr_t)ph->p_memsz - (probe->addr - lo)) {
            probe->found = 1;
            return 1;
        }
    }
    return 0;
}

/* 1 when bytes at addr lie in one loaded segment that has flag. */
static inline int spl_elf_segment_holds(uint64_t addr, size_t bytes, uint32_t flag) {
    SplSegmentProbe probe = {(uintptr_t)(addr & ~RT_NATIVE_PTR_TAG_BITS), bytes, flag, 0};
    dl_iterate_phdr(spl_segment_probe, &probe);
    return probe.found;
}
#endif

/* True only when raw_addr lies inside an executable region/segment (Windows
 * VirtualQuery, ELF dl_iterate_phdr PT_LOAD+PF_X, or Darwin
 * mach_vm_region_recurse VM_PROT_EXECUTE). dladdr() alone is not evidence: it
 * also resolves DATA addresses (a static closure record in .data/.bss/__DATA),
 * and treating such a record as code jumps into it. A TBI/MTE top-byte tag is
 * stripped before the range test. */
static inline int rt_native_address_is_code(int64_t raw_addr) {
#if defined(_WIN32) || defined(_WIN64)
    MEMORY_BASIC_INFORMATION region;
    if (VirtualQuery((const void *)(uintptr_t)raw_addr, &region, sizeof(region)) == 0 ||
        region.State != MEM_COMMIT || (region.Protect & (PAGE_GUARD | PAGE_NOACCESS))) {
        return 0;
    }
    DWORD protection = region.Protect & 0xff;
    return protection == PAGE_EXECUTE || protection == PAGE_EXECUTE_READ ||
           protection == PAGE_EXECUTE_READWRITE || protection == PAGE_EXECUTE_WRITECOPY;
#elif defined(SPL_THREAD_HAVE_PHDR_ITERATE)
    return spl_elf_segment_holds((uint64_t)raw_addr, 1, PF_X);
#elif defined(__APPLE__)
    uint64_t target = (uint64_t)raw_addr & ~RT_NATIVE_PTR_TAG_BITS;
    if (target < 4096ULL) {
        return 0;
    }
    natural_t depth = 0;
    for (natural_t iter = 0; iter < 16; iter++) {
        mach_vm_address_t addr = (mach_vm_address_t)target;
        mach_vm_size_t size = 0;
        vm_region_submap_short_info_data_64_t info;
        mach_msg_type_number_t count = VM_REGION_SUBMAP_SHORT_INFO_COUNT_64;
        kern_return_t kr = mach_vm_region_recurse(
            mach_task_self(),
            &addr,
            &size,
            &depth,
            (vm_region_recurse_info_t)&info,
            &count
        );
        if (kr != KERN_SUCCESS || size == 0) {
            return 0;
        }
        if (target < (uint64_t)addr || (target - (uint64_t)addr) >= (uint64_t)size) {
            return 0;
        }
        if (info.is_submap) {
            depth++;
            continue;
        }
        return (info.protection & VM_PROT_EXECUTE) != 0;
    }
    return 0;
#else
    Dl_info info;
    memset(&info, 0, sizeof(info));
    return dladdr((void *)(intptr_t)raw_addr, &info) != 0 && info.dli_fname != NULL;
#endif
}

#if defined(__linux__)
#define SPL_MAPPING_READ 1
#define SPL_MAPPING_EXEC 2
/* SPL_MAPPING_* bits of the mapping that holds addr, 0 when nothing readable or
 * executable is mapped there, -1 when /proc/self/maps cannot be read (no /proc,
 * a sandbox). Unlike the ELF segment probe this also sees JIT code and heap
 * pages. Not cached: mappings change. The kernel lists mappings in address
 * order and never omits one that exists for the whole walk. */
static inline int spl_linux_address_access(uint64_t addr) {
    const int saved_errno = errno;
    int fd;
    do { fd = open("/proc/self/maps", O_RDONLY | O_CLOEXEC); } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        errno = saved_errno;
        return -1;
    }
    addr &= ~(uint64_t)RT_NATIVE_PTR_TAG_BITS;
    enum { IN_LO, IN_HI, IN_PERMS, IN_REST } field = IN_LO;
    uint64_t lo = 0, hi = 0;
    int access = 0, perm = 0, lines = 0, answer = -1, found = 0;
    char buf[4096];
    while (!found) {
        const ssize_t n = read(fd, buf, sizeof(buf));
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) {
            if (n == 0 && lines > 0) answer = 0;
            break;
        }
        for (ssize_t i = 0; i < n && !found; i++) {
            const char c = buf[i];
            const uint64_t digit = (uint64_t)(c <= '9' ? c - '0' : c - 'a' + 10);
            switch (field) {
            case IN_LO: /* lo-hi rwxp offset ... */
                if (c == '-') field = IN_HI;
                else lo = (lo << 4) | digit;
                break;
            case IN_HI:
                if (c == ' ') field = IN_PERMS;
                else hi = (hi << 4) | digit;
                break;
            case IN_PERMS:
                if (c == 'r') access |= SPL_MAPPING_READ;
                if (c == 'x') access |= SPL_MAPPING_EXEC;
                if (++perm < 3) break;
                if (addr < hi) {
                    answer = addr >= lo ? access : 0;
                    found = 1;
                }
                field = IN_REST;
                break;
            case IN_REST:
                if (c != '\n') break;
                lines++;
                lo = hi = 0;
                access = perm = 0;
                field = IN_LO;
                break;
            }
        }
    }
    close(fd);
    errno = saved_errno;
    return answer;
}
#endif

#if defined(__linux__)
/* 1 when two words at addr can be read, 0 when not, -1 when the kernel or a
 * seccomp filter does not offer the call. Never faults. */
static inline int spl_linux_two_words_readable(uint64_t addr) {
#if defined(SYS_process_vm_readv)
    int64_t words[2];
    struct iovec to = {words, sizeof(words)};
    struct iovec from = {(void*)(uintptr_t)(addr & ~(uint64_t)RT_NATIVE_PTR_TAG_BITS), sizeof(words)};
    const int saved_errno = errno;
    const long got = syscall(SYS_process_vm_readv, (long)getpid(), &to, 1L, &from, 1L, 0L);
    const int failure = errno;
    errno = saved_errno;
    if (got >= 0) return got == (long)sizeof(words);
    return failure == EFAULT ? 0 : -1;
#else
    (void)addr;
    return -1;
#endif
}
#endif

/* 1 when two machine words at addr are committed and readable, 0 when they
 * provably are not, -1 when this host has no fault-free probe: the BSDs, and
 * Linux without a readable /proc/self/maps. */
static inline int spl_native_record_readable(int64_t addr) {
#if defined(SPL_THREAD_HAVE_PHDR_ITERATE)
    /* A static record is inside a loaded object: no system call needed. */
    if (spl_elf_segment_holds((uint64_t)addr, 2 * sizeof(int64_t), PF_R)) return 1;
#endif
#if defined(_WIN32) || defined(_WIN64)
    uintptr_t cur = (uintptr_t)addr;
    uintptr_t end = cur + 2 * sizeof(int64_t);
    if (end < cur) return 0;
    while (cur < end) {
        MEMORY_BASIC_INFORMATION region;
        if (VirtualQuery((const void *)cur, &region, sizeof(region)) == 0 || region.State != MEM_COMMIT ||
            region.Protect == 0 || (region.Protect & (PAGE_GUARD | PAGE_NOACCESS))) {
            return 0;
        }
        uintptr_t region_end = (uintptr_t)region.BaseAddress + region.RegionSize;
        if (region_end <= cur) return 0;
        cur = region_end;
    }
    return 1;
#elif defined(__linux__)
    /* One system call, whatever the number of mappings. */
    const int probed = spl_linux_two_words_readable((uint64_t)addr);
    if (probed >= 0) return probed;
    const uint64_t last = (uint64_t)addr + 2 * sizeof(int64_t) - 1;
    const int first_access = spl_linux_address_access((uint64_t)addr);
    if (first_access < 0) return -1;
    if (!(first_access & SPL_MAPPING_READ)) return 0;
    if (((uint64_t)addr >> 12) == (last >> 12)) return 1;
    const int last_access = spl_linux_address_access(last);
    return last_access < 0 ? -1 : (last_access & SPL_MAPPING_READ) != 0;
#elif defined(__APPLE__)
    int64_t words[2];
    mach_vm_size_t copied = 0;
    return mach_vm_read_overwrite(mach_task_self(),
                                  (mach_vm_address_t)((uint64_t)addr & ~(uint64_t)RT_NATIVE_PTR_TAG_BITS),
                                  sizeof(words), (mach_vm_address_t)(uintptr_t)words, &copied) == KERN_SUCCESS &&
           copied == sizeof(words);
#else
    (void)addr;
    return -1;
#endif
}

/* 1 when addr is executable, 0 when it provably is not, -1 when this host
 * cannot tell. rt_native_address_is_code already sees every mapping on Windows
 * and Darwin. On ELF hosts it sees loaded objects only, so a miss may be JIT
 * code: Linux asks /proc/self/maps, the BSDs have no probe here. */
static inline int spl_native_entry_is_code(int64_t addr) {
    if (rt_native_address_is_code(addr)) return 1;
#if defined(_WIN32) || defined(_WIN64) || defined(__APPLE__)
    return 0;
#elif defined(__linux__)
    /* The walk costs milliseconds in a process with tens of thousands of
     * mappings, so pages it found executable are remembered, and trusted while
     * they are still readable. Only a page that was unmapped and then reused
     * for data is wrongly accepted. A miss is never remembered, so new JIT
     * code is always seen. */
    static uint64_t code_pages[256];
    const uint64_t start = ((uint64_t)addr & ~(uint64_t)RT_NATIVE_PTR_TAG_BITS) & ~4095ULL;
    uint64_t* seen = &code_pages[(start >> 12) % 256];
    if (__atomic_load_n(seen, __ATOMIC_RELAXED) == start && spl_linux_two_words_readable(start) == 1) return 1;
    const int access = spl_linux_address_access((uint64_t)addr);
    if (access < 0) return -1;
    if (!(access & SPL_MAPPING_EXEC)) return 0;
    __atomic_store_n(seen, start, __ATOMIC_RELAXED);
    return 1;
#else
    return -1;
#endif
}

/* What a decoded callable payload names. RECORD: two readable words, the first
 * of which is code. ENTRY: code itself. NONE: anything else, for example an
 * ordinary integer; the caller must refuse it. Where the host cannot tell (-1
 * above), the word is taken as the submitter declared it. The one check for
 * thread spawn and every pool submit.
 * bugs: isolated_thread_closure_slot_integer_jump_2026-12-22,
 *       pool_submit_integer_callable_crash_2026-12-22 */
enum { SPL_CALLABLE_NONE = 0, SPL_CALLABLE_ENTRY = 1, SPL_CALLABLE_RECORD = 2 };
static inline int spl_native_callable_shape(int64_t payload) {
    if (((uint64_t)payload & ~(uint64_t)RT_NATIVE_PTR_TAG_BITS) < 4096ULL) return SPL_CALLABLE_NONE;
    if (rt_native_address_is_code(payload)) return SPL_CALLABLE_ENTRY;
    if (((uint64_t)payload & TAG_MASK) != 0) { /* too unaligned for a record */
        return spl_native_entry_is_code(payload) == 0 ? SPL_CALLABLE_NONE : SPL_CALLABLE_ENTRY;
    }
    if (spl_native_record_readable(payload) != 0) {
        const int64_t entry = *(const int64_t*)(intptr_t)payload;
        if (entry >= 4096 && spl_native_entry_is_code(entry) != 0) return SPL_CALLABLE_RECORD;
    }
    /* Record first, so a record on an executable heap page is not run as code. */
    return spl_native_entry_is_code(payload) == 1 ? SPL_CALLABLE_ENTRY : SPL_CALLABLE_NONE;
}

/* Resolve a pool v1 scalar task callable `(i64) -> i64` without guessing from
 * integer bit patterns:
 *  - kind == VALUE && TAG_HEAP registered closure -> boxed dispatch
 *  - kind == VALUE && OS-verified executable segment -> bare native fn pointer
 *  - otherwise decode by explicit kind via rt_native_function_word_decode:
 *    either a 2-word [entry, direct_marker] record or a registered closure.
 * Any other word, an integer included, is refused without being read. */
static inline int rt_pool_resolve_scalar_callable_v1(
    int64_t kind,
    int64_t function_value,
    int64_t direct_marker,
    int* out_is_direct,
    int64_t* out_scalar_addr,
    int64_t* out_boxed_entry
) {
    *out_is_direct = 0;
    *out_scalar_addr = 0;
    *out_boxed_entry = 0;
    if (kind == RT_WORKER_CLOSURE_VALUE && (((uint64_t)function_value) & TAG_MASK) == TAG_HEAP) {
        int64_t boxed = rt_closure_func_ptr(function_value);
        if (boxed != 0) {
            if ((uint64_t)boxed < 4096ULL) return 0;
            *out_boxed_entry = boxed;
            return 1;
        }
    }
    if (kind == RT_WORKER_CLOSURE_VALUE && rt_native_address_is_code(function_value)) {
        if (((uint64_t)function_value & ~RT_NATIVE_PTR_TAG_BITS) < 4096ULL) return 0;
        *out_is_direct = 1;
        *out_scalar_addr = function_value;
        return 1;
    }
    int64_t payload = 0;
    int raw_record = 0;
    if (!rt_native_function_word_decode(kind, function_value, &payload, &raw_record)) return 0;
    (void)raw_record; /* both encodings name the same task ABI: (i64) -> i64 */
    if (spl_native_callable_shape(payload) == SPL_CALLABLE_RECORD) {
        const int64_t* descriptor = (const int64_t*)(intptr_t)payload;
        if (descriptor[1] == direct_marker) {
            *out_is_direct = 1;
            *out_scalar_addr = descriptor[0];
            return 1;
        }
    }
    /* Probed only after the direct-record test; rt_closure_func_ptr answers 0
     * for any value that is not a registered closure. */
    int64_t boxed = rt_closure_func_ptr(function_value);
    if (boxed == 0 || (uint64_t)boxed < 4096ULL) return 0;
    *out_boxed_entry = boxed;
    return 1;
}

#endif /* RT_NATIVE_CODE_PROBE_PRIVATE_H */
