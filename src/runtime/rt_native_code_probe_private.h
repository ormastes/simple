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
    #if defined(__APPLE__)
        #include <mach/mach.h>
        #include <mach/mach_vm.h>
    #endif
#endif

extern int64_t rt_closure_func_ptr(int64_t closure_value);

#if defined(SPL_THREAD_HAVE_PHDR_ITERATE)
typedef struct {
    uintptr_t addr;
    int       found;
} SplExecSegmentProbe;

static int spl_exec_segment_probe(struct dl_phdr_info* info, size_t size, void* raw) {
    (void)size;
    SplExecSegmentProbe* probe = (SplExecSegmentProbe*)raw;
    for (size_t i = 0; i < (size_t)info->dlpi_phnum; i++) {
        const ElfW(Phdr)* ph = &info->dlpi_phdr[i];
        if (ph->p_type != PT_LOAD || (ph->p_flags & PF_X) == 0) continue;
        uintptr_t lo = (uintptr_t)info->dlpi_addr + (uintptr_t)ph->p_vaddr;
        if (probe->addr >= lo && probe->addr - lo < (uintptr_t)ph->p_memsz) {
            probe->found = 1;
            return 1;
        }
    }
    return 0;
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
    SplExecSegmentProbe probe;
    probe.addr = (uintptr_t)((uint64_t)raw_addr & ~RT_NATIVE_PTR_TAG_BITS);
    probe.found = 0;
    dl_iterate_phdr(spl_exec_segment_probe, &probe);
    return probe.found;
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

/* Resolve a pool v1 scalar task callable `(i64) -> i64` without guessing from
 * integer bit patterns:
 *  - kind == VALUE && TAG_HEAP registered closure -> boxed dispatch
 *  - kind == VALUE && OS-verified executable segment -> bare native fn pointer
 *  - otherwise decode by explicit kind via rt_native_function_word_decode:
 *    either a 2-word [entry, direct_marker] record or a registered closure. */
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
    const int64_t* descriptor = (const int64_t*)(intptr_t)payload;
    if (descriptor[0] != 0 && descriptor[1] == direct_marker) {
        *out_is_direct = 1;
        *out_scalar_addr = descriptor[0];
        return 1;
    }
    /* Probed only after the direct-record test; rt_closure_func_ptr answers 0
     * for any value that is not a registered closure. */
    int64_t boxed = rt_closure_func_ptr(function_value);
    if (boxed == 0 || (uint64_t)boxed < 4096ULL) return 0;
    *out_boxed_entry = boxed;
    return 1;
}

#endif /* RT_NATIVE_CODE_PROBE_PRIVATE_H */
