/* struct_type_registry_impl.h -- private runtime type-id registry for structs/classes
 * allocated with rt_struct_alloc_typed, shared by runtime_memory.c and runtime_native.c.
 *
 * Kept separate from rt_struct_allocs so rt_struct_receiver_valid and its
 * registry-size/lock tests remain exclusive to rt_struct_alloc.
 *
 * Includer knob:
 *   STRUCT_TYPE_REGISTRY_HASH(ptr)  required: pointer hash (uintptr_t -> size_t)
 */
#ifndef SIMPLE_STRUCT_TYPE_REGISTRY_IMPL_H
#define SIMPLE_STRUCT_TYPE_REGISTRY_IMPL_H

#ifndef STRUCT_TYPE_REGISTRY_HASH
#error "define STRUCT_TYPE_REGISTRY_HASH(ptr) before including struct_type_registry_impl.h"
#endif

typedef struct RtStructTypeEntry {
    uintptr_t ptr;
    uint64_t type_id;
} RtStructTypeEntry;

#define RT_STRUCT_TYPE_TOMBSTONE ((uintptr_t)1)

static RtStructTypeEntry* rt_struct_types = NULL;
static size_t rt_struct_type_cap = 0;
static size_t rt_struct_type_len = 0;
static size_t rt_struct_type_tombs = 0;
static int rt_struct_type_ever_used = 0;

#if defined(_WIN32)
static SRWLOCK rt_struct_type_lock = SRWLOCK_INIT;
#else
static pthread_rwlock_t rt_struct_type_lock = PTHREAD_RWLOCK_INITIALIZER;
#endif

static inline int rt_struct_type_is_used(void) {
#if defined(__GNUC__) || defined(__clang__)
    return __atomic_load_n(&rt_struct_type_ever_used, __ATOMIC_ACQUIRE) != 0;
#else
    return 1;
#endif
}

static inline void rt_struct_type_mark_used(void) {
#if defined(__GNUC__) || defined(__clang__)
    __atomic_store_n(&rt_struct_type_ever_used, 1, __ATOMIC_RELEASE);
#else
    rt_struct_type_ever_used = 1;
#endif
}

static void rt_struct_type_wrlock(void) {
#if defined(_WIN32)
    AcquireSRWLockExclusive(&rt_struct_type_lock);
#else
    pthread_rwlock_wrlock(&rt_struct_type_lock);
#endif
}

static void rt_struct_type_rdlock(void) {
#if defined(_WIN32)
    AcquireSRWLockShared(&rt_struct_type_lock);
#else
    pthread_rwlock_rdlock(&rt_struct_type_lock);
#endif
}

static void rt_struct_type_wrunlock(void) {
#if defined(_WIN32)
    ReleaseSRWLockExclusive(&rt_struct_type_lock);
#else
    pthread_rwlock_unlock(&rt_struct_type_lock);
#endif
}

static void rt_struct_type_rdunlock(void) {
#if defined(_WIN32)
    ReleaseSRWLockShared(&rt_struct_type_lock);
#else
    pthread_rwlock_unlock(&rt_struct_type_lock);
#endif
}

static int rt_struct_type_insert_raw(uintptr_t ptr, uint64_t type_id) {
    size_t mask = rt_struct_type_cap - 1;
    size_t index = STRUCT_TYPE_REGISTRY_HASH(ptr) & mask;
    size_t first_tomb = SIZE_MAX;
    for (size_t probes = 0; probes < rt_struct_type_cap; probes++) {
        uintptr_t entry = rt_struct_types[index].ptr;
        if (entry == 0) {
            size_t target = first_tomb == SIZE_MAX ? index : first_tomb;
            rt_struct_types[target] = (RtStructTypeEntry){ptr, type_id};
            if (first_tomb != SIZE_MAX) rt_struct_type_tombs--;
            rt_struct_type_len++;
            return 1;
        }
        if (entry == RT_STRUCT_TYPE_TOMBSTONE) {
            if (first_tomb == SIZE_MAX) first_tomb = index;
        } else if (entry == ptr) {
            rt_struct_types[index].type_id = type_id;
            return 1;
        }
        index = (index + 1) & mask;
    }
    if (first_tomb != SIZE_MAX) {
        rt_struct_types[first_tomb] = (RtStructTypeEntry){ptr, type_id};
        rt_struct_type_tombs--;
        rt_struct_type_len++;
        return 1;
    }
    return 0;
}

static int rt_struct_type_resize(size_t next_cap) {
    const size_t max_entries = SIZE_MAX / sizeof(RtStructTypeEntry);
    if (next_cap == 0 || next_cap > max_entries) return 0;
    RtStructTypeEntry* fresh = (RtStructTypeEntry*)calloc(next_cap, sizeof(RtStructTypeEntry));
    if (!fresh) return 0;
    RtStructTypeEntry* old = rt_struct_types;
    size_t old_cap = rt_struct_type_cap;
    size_t old_len = rt_struct_type_len;
    size_t old_tombs = rt_struct_type_tombs;
    rt_struct_types = fresh;
    rt_struct_type_cap = next_cap;
    rt_struct_type_len = 0;
    rt_struct_type_tombs = 0;
    for (size_t i = 0; i < old_cap; i++) {
        uintptr_t ptr = old[i].ptr;
        if (ptr != 0 && ptr != RT_STRUCT_TYPE_TOMBSTONE) {
            if (!rt_struct_type_insert_raw(ptr, old[i].type_id)) {
                free(fresh);
                rt_struct_types = old;
                rt_struct_type_cap = old_cap;
                rt_struct_type_len = old_len;
                rt_struct_type_tombs = old_tombs;
                return 0;
            }
        }
    }
    free(old);
    return 1;
}

static int rt_struct_type_needs_rehash(size_t cap) {
    size_t limit = cap - (cap / 4);
    if (limit >= cap && cap > 0) limit = cap - 1;
    if (rt_struct_type_len >= limit) return 1;
    size_t remaining = limit - rt_struct_type_len;
    return rt_struct_type_tombs >= remaining - 1;
}

static int rt_struct_type_register_ptr(void* ptr, uint64_t type_id) {
    if (!ptr || type_id == 0) return 0;
    rt_struct_type_wrlock();
    int ok = 1;
    if (rt_struct_type_cap == 0) {
        ok = rt_struct_type_resize(256);
    } else if (rt_struct_type_needs_rehash(rt_struct_type_cap)) {
        if ((rt_struct_type_len + 1) * 10 < rt_struct_type_cap * 6) {
            ok = rt_struct_type_resize(rt_struct_type_cap);
        } else {
            size_t grown = rt_struct_type_cap <= (SIZE_MAX / sizeof(RtStructTypeEntry)) / 2
                ? rt_struct_type_cap * 2
                : 0;
            if (grown != 0) ok = rt_struct_type_resize(grown);
        }
    }
    if (ok && rt_struct_type_len + 1 >= rt_struct_type_cap) ok = 0;
    if (ok) ok = rt_struct_type_insert_raw((uintptr_t)ptr, type_id);
    if (ok) rt_struct_type_mark_used();
    rt_struct_type_wrunlock();
    return ok;
}

static void rt_struct_type_unregister_locked(void* ptr) {
    if (!ptr || rt_struct_type_cap == 0 || rt_struct_type_len == 0) return;
    size_t mask = rt_struct_type_cap - 1;
    size_t index = STRUCT_TYPE_REGISTRY_HASH((uintptr_t)ptr) & mask;
    for (size_t probes = 0; probes < rt_struct_type_cap; probes++) {
        uintptr_t entry = rt_struct_types[index].ptr;
        if (entry == 0) break;
        if (entry == (uintptr_t)ptr) {
            rt_struct_types[index] = (RtStructTypeEntry){RT_STRUCT_TYPE_TOMBSTONE, 0};
            rt_struct_type_len--;
            rt_struct_type_tombs++;
            break;
        }
        index = (index + 1) & mask;
    }
}

static void rt_struct_type_unregister_ptr(void* ptr) {
    if (!ptr || !rt_struct_type_is_used()) return;
    rt_struct_type_wrlock();
    rt_struct_type_unregister_locked(ptr);
    rt_struct_type_wrunlock();
}

static void rt_struct_type_unregister_batch(uint8_t** ptrs, size_t count) {
    if (!ptrs || count == 0 || !rt_struct_type_is_used()) return;
    rt_struct_type_wrlock();
    if (rt_struct_type_cap != 0 && rt_struct_type_len != 0) {
        for (size_t i = 0; i < count; i++) {
            rt_struct_type_unregister_locked(ptrs[i]);
        }
    }
    rt_struct_type_wrunlock();
}

static int rt_struct_type_lookup_ptr(void* ptr, uint64_t* type_id_out) {
    if (!ptr || !rt_struct_type_is_used()) return 0;
    int found = 0;
    rt_struct_type_rdlock();
    if (rt_struct_type_cap != 0 && rt_struct_type_len != 0) {
        size_t mask = rt_struct_type_cap - 1;
        size_t index = STRUCT_TYPE_REGISTRY_HASH((uintptr_t)ptr) & mask;
        for (size_t probes = 0; probes < rt_struct_type_cap; probes++) {
            uintptr_t entry = rt_struct_types[index].ptr;
            if (entry == 0) break;
            if (entry == (uintptr_t)ptr) {
                if (type_id_out) *type_id_out = rt_struct_types[index].type_id;
                found = 1;
                break;
            }
            index = (index + 1) & mask;
        }
    }
    rt_struct_type_rdunlock();
    return found;
}

#endif /* SIMPLE_STRUCT_TYPE_REGISTRY_IMPL_H */
