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

/* CRuby RBasic.flags-style 64-bit object header kind/flag descriptor passed as
 * `type_id` to rt_struct_alloc_typed(size, flags):
 *
 *   63..60 (4 bits): orthogonal behavioral flags (RT_BASIC_FLAG_MASK)
 *     bit 63: RT_BASIC_FL_STRUCT_MARK  (0x8000000000000000ULL) sign-bit struct mark
 *     bit 62: RT_BASIC_FL_IMMORTAL     (0x4000000000000000ULL) reserved lifecycle flag
 *     bit 61: RT_BASIC_FL_BOXED_SCALAR (0x2000000000000000ULL) single-word boxed scalar/unit leaf (T1-L5)
 *     bit 60: RT_BASIC_FL_VALUE_EQ     (0x1000000000000000ULL) structural value hash/eq
 *
 *   59..56 (4 bits): compact non-overlapping kind tag (RT_BASIC_KIND_MASK)
 *     0x0 << 56: RT_BASIC_KIND_CLASS      (0x0000000000000000ULL) class reference (identity hash/eq)
 *     0x1 << 56: RT_BASIC_KIND_STRUCT     (0x0100000000000000ULL) value struct (value hash/eq, todo #1221)
 *     0x2 << 56: RT_BASIC_KIND_BOXED_UNIT (0x0200000000000000ULL) reserved for T1-L5 D2(B) boxed unit/newtype
 *     0x3 << 56: RT_BASIC_KIND_BOXED_U64  (0x0300000000000000ULL) reserved for T1-L5 D3(A) boxed u64 (VAL_U64)
 *
 *   55..0 (56 bits): nominal runtime type ID (RT_BASIC_TYPE_ID_MASK; 0 = unnamed copy block).
 */
#ifndef SIMPLE_RT_BASIC_FLAGS_DEFINED
#define SIMPLE_RT_BASIC_FLAGS_DEFINED 1
#define RT_BASIC_TYPE_ID_MASK         0x00FFFFFFFFFFFFFFULL
#define RT_BASIC_KIND_SHIFT           56
#define RT_BASIC_KIND_MASK            0x0F00000000000000ULL
#define RT_BASIC_FLAG_MASK            0xF000000000000000ULL

#define RT_BASIC_KIND_CLASS           0x0000000000000000ULL
#define RT_BASIC_KIND_STRUCT          0x0100000000000000ULL
#define RT_BASIC_KIND_BOXED_UNIT      0x0200000000000000ULL
#define RT_BASIC_KIND_BOXED_U64       0x0300000000000000ULL

#define RT_BASIC_FL_VALUE_EQ          0x1000000000000000ULL
#define RT_BASIC_FL_BOXED_SCALAR      0x2000000000000000ULL
#define RT_BASIC_FL_IMMORTAL          0x4000000000000000ULL
#define RT_BASIC_FL_STRUCT_MARK       0x8000000000000000ULL

#define RT_BASIC_CLASS_HEADER         (RT_BASIC_KIND_CLASS)
#define RT_BASIC_STRUCT_HEADER        (RT_BASIC_FL_STRUCT_MARK | RT_BASIC_FL_VALUE_EQ | RT_BASIC_KIND_STRUCT)
#define RT_BASIC_BOXED_UNIT_HEADER    (RT_BASIC_FL_BOXED_SCALAR | RT_BASIC_FL_VALUE_EQ | RT_BASIC_KIND_BOXED_UNIT)
#define RT_BASIC_BOXED_U64_HEADER     (RT_BASIC_FL_BOXED_SCALAR | RT_BASIC_FL_VALUE_EQ | RT_BASIC_KIND_BOXED_U64)

#define RT_BASIC_KIND(flags)          (((uint64_t)(flags)) & RT_BASIC_KIND_MASK)
#define RT_BASIC_NOMINAL_ID(flags)    (((uint64_t)(flags)) & RT_BASIC_TYPE_ID_MASK)
#define RT_BASIC_IS_CLASS(flags)      (RT_BASIC_KIND(flags) == RT_BASIC_KIND_CLASS)
#define RT_BASIC_IS_STRUCT(flags)     (RT_BASIC_KIND(flags) == RT_BASIC_KIND_STRUCT)
#define RT_BASIC_IS_BOXED_UNIT(flags) (RT_BASIC_KIND(flags) == RT_BASIC_KIND_BOXED_UNIT)
#define RT_BASIC_IS_BOXED_U64(flags)  (RT_BASIC_KIND(flags) == RT_BASIC_KIND_BOXED_U64)

#define RT_STRUCT_VALUE_BYTES_QUERY_TAG  0x5ULL
#define RT_STRUCT_VALUE_LAYOUT_QUERY_TAG 0x7ULL

/* Out-of-band per-struct field layout packed into `size` of
 * rt_struct_alloc_typed(size, flags) when RT_STRUCT_SIZE_HAS_LAYOUT_BIT is set:
 *   bit 63:     0 (always positive int64_t)
 *   bit 62:     RT_STRUCT_SIZE_HAS_LAYOUT_BIT (1 = bits 20..61 carry layout_desc)
 *   bits 20..61: 42-bit layout_desc:
 *     bit 0:    RT_STRUCT_LAYOUT_PRESENT_BIT (1 = explicit field layout)
 *     bit 1:    RT_STRUCT_LAYOUT_HAS_VTABLE_BIT (1 = word 0 at [ptr+0] is vtable_ptr)
 *     bit 2:    reserved (0)
 *     bits 3..41: up to 13 user field slots x 3-bit RtStructFieldKind
 *   bits 0..19: actual byte size (up to 1 MiB - 1) */
#define RT_STRUCT_SIZE_HAS_LAYOUT_BIT    (1ULL << 62)
#define RT_STRUCT_SIZE_BYTES_MASK        0x00000000000FFFFFULL
#define RT_STRUCT_SIZE_LAYOUT_SHIFT      20
#define RT_STRUCT_LAYOUT_MASK            0x000003FFFFFFFFFFULL
#define RT_STRUCT_LAYOUT_PRESENT_BIT     0x1ULL
#define RT_STRUCT_LAYOUT_HAS_VTABLE_BIT  0x2ULL
#define RT_STRUCT_LAYOUT_MAX_FIELDS      13U

#define RT_SFIELD_AUTO   0U
#define RT_SFIELD_RAW64  1U
#define RT_SFIELD_BOOL   2U
#define RT_SFIELD_F64    3U
#define RT_SFIELD_F32    4U
#define RT_SFIELD_TAGGED 5U

static inline size_t spl_struct_unpack_size(uint64_t size_word) {
    if ((size_word & RT_STRUCT_SIZE_HAS_LAYOUT_BIT) != 0) {
        return (size_t)(size_word & RT_STRUCT_SIZE_BYTES_MASK);
    }
    return (size_t)size_word;
}

static inline uint64_t spl_struct_unpack_layout(uint64_t size_word) {
    if ((size_word & RT_STRUCT_SIZE_HAS_LAYOUT_BIT) != 0) {
        return ((size_word >> RT_STRUCT_SIZE_LAYOUT_SHIFT) & RT_STRUCT_LAYOUT_MASK) |
               RT_STRUCT_LAYOUT_PRESENT_BIT;
    }
    return 0;
}

static inline uint64_t spl_struct_pack_size_layout(size_t bytes, uint64_t layout_desc) {
    if (layout_desc == 0 || bytes == 0 || bytes > (size_t)RT_STRUCT_SIZE_BYTES_MASK) {
        return (uint64_t)bytes;
    }
    uint64_t clean_layout = (layout_desc | RT_STRUCT_LAYOUT_PRESENT_BIT) & RT_STRUCT_LAYOUT_MASK;
    return (uint64_t)bytes | (clean_layout << RT_STRUCT_SIZE_LAYOUT_SHIFT) | RT_STRUCT_SIZE_HAS_LAYOUT_BIT;
}

static inline uint32_t spl_struct_layout_field_kind(uint64_t layout_desc, size_t field_index) {
    if ((layout_desc & RT_STRUCT_LAYOUT_PRESENT_BIT) == 0 || field_index >= RT_STRUCT_LAYOUT_MAX_FIELDS) {
        return RT_SFIELD_AUTO;
    }
    return (uint32_t)((layout_desc >> (3U + 3U * (uint32_t)field_index)) & 0x7ULL);
}
#endif

#ifndef SIMPLE_RT_BASIC_FLAGS_ONLY
#ifndef STRUCT_TYPE_REGISTRY_HASH
#error "define STRUCT_TYPE_REGISTRY_HASH(ptr) before including struct_type_registry_impl.h"
#endif

typedef struct RtStructTypeEntry {
    uintptr_t ptr;
    uint64_t type_id;
    size_t bytes;
    uint64_t layout;
} RtStructTypeEntry;

typedef struct RtStructNominalLayoutEntry {
    uint64_t nominal_id;
    uint64_t layout;
} RtStructNominalLayoutEntry;

#define RT_STRUCT_TYPE_TOMBSTONE ((uintptr_t)1)
#define RT_STRUCT_TYPE_MIN_SHRINK_CAP ((size_t)4096)

static RtStructTypeEntry* rt_struct_types = NULL;
static size_t rt_struct_type_cap = 0;
static size_t rt_struct_type_len = 0;
static size_t rt_struct_type_tombs = 0;
static RtStructNominalLayoutEntry* rt_struct_nominal_layouts = NULL;
static size_t rt_struct_nominal_layout_cap = 0;
static size_t rt_struct_nominal_layout_len = 0;
static int rt_struct_type_ever_used = 0;
static int rt_struct_value_ever_used = 0;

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

static inline int rt_struct_value_is_used(void) {
#if defined(__GNUC__) || defined(__clang__)
    return __atomic_load_n(&rt_struct_value_ever_used, __ATOMIC_ACQUIRE) != 0;
#else
    return 1;
#endif
}

static inline void rt_struct_value_mark_used(void) {
#if defined(__GNUC__) || defined(__clang__)
    __atomic_store_n(&rt_struct_value_ever_used, 1, __ATOMIC_RELEASE);
#else
    rt_struct_value_ever_used = 1;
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

static void rt_struct_nominal_layout_put_locked(uint64_t nominal_id, uint64_t layout) {
    if (nominal_id == 0 || layout == 0) return;
    if (rt_struct_nominal_layout_cap == 0 ||
        (rt_struct_nominal_layout_len + 1) * 4 >= rt_struct_nominal_layout_cap * 3) {
        size_t next_cap = rt_struct_nominal_layout_cap == 0 ? 128 : rt_struct_nominal_layout_cap * 2;
        RtStructNominalLayoutEntry* fresh = (RtStructNominalLayoutEntry*)calloc(
            next_cap, sizeof(RtStructNominalLayoutEntry));
        if (!fresh) return;
        size_t mask = next_cap - 1;
        for (size_t i = 0; i < rt_struct_nominal_layout_cap; i++) {
            uint64_t id = rt_struct_nominal_layouts[i].nominal_id;
            if (id != 0) {
                size_t idx = (size_t)(id ^ (id >> 32)) & mask;
                while (fresh[idx].nominal_id != 0) idx = (idx + 1) & mask;
                fresh[idx] = rt_struct_nominal_layouts[i];
            }
        }
        free(rt_struct_nominal_layouts);
        rt_struct_nominal_layouts = fresh;
        rt_struct_nominal_layout_cap = next_cap;
    }
    size_t mask = rt_struct_nominal_layout_cap - 1;
    size_t idx = (size_t)(nominal_id ^ (nominal_id >> 32)) & mask;
    for (size_t probes = 0; probes < rt_struct_nominal_layout_cap; probes++) {
        uint64_t cur = rt_struct_nominal_layouts[idx].nominal_id;
        if (cur == 0) {
            rt_struct_nominal_layouts[idx] = (RtStructNominalLayoutEntry){nominal_id, layout};
            rt_struct_nominal_layout_len++;
            return;
        }
        if (cur == nominal_id) {
            rt_struct_nominal_layouts[idx].layout = layout;
            return;
        }
        idx = (idx + 1) & mask;
    }
}

static uint64_t rt_struct_nominal_layout_get_locked(uint64_t nominal_id) {
    if (nominal_id == 0 || rt_struct_nominal_layout_cap == 0 || rt_struct_nominal_layout_len == 0) {
        return 0;
    }
    size_t mask = rt_struct_nominal_layout_cap - 1;
    size_t idx = (size_t)(nominal_id ^ (nominal_id >> 32)) & mask;
    for (size_t probes = 0; probes < rt_struct_nominal_layout_cap; probes++) {
        uint64_t cur = rt_struct_nominal_layouts[idx].nominal_id;
        if (cur == 0) return 0;
        if (cur == nominal_id) return rt_struct_nominal_layouts[idx].layout;
        idx = (idx + 1) & mask;
    }
    return 0;
}

static int rt_struct_type_insert_raw(uintptr_t ptr, uint64_t type_id, size_t bytes, uint64_t layout) {
    size_t mask = rt_struct_type_cap - 1;
    size_t index = STRUCT_TYPE_REGISTRY_HASH(ptr) & mask;
    size_t first_tomb = SIZE_MAX;
    for (size_t probes = 0; probes < rt_struct_type_cap; probes++) {
        uintptr_t entry = rt_struct_types[index].ptr;
        if (entry == 0) {
            size_t target = first_tomb == SIZE_MAX ? index : first_tomb;
            rt_struct_types[target] = (RtStructTypeEntry){ptr, type_id, bytes, layout};
            if (first_tomb != SIZE_MAX) rt_struct_type_tombs--;
            rt_struct_type_len++;
            return 1;
        }
        if (entry == RT_STRUCT_TYPE_TOMBSTONE) {
            if (first_tomb == SIZE_MAX) first_tomb = index;
        } else if (entry == ptr) {
            rt_struct_types[index].type_id = type_id;
            rt_struct_types[index].bytes = bytes;
            rt_struct_types[index].layout = layout;
            return 1;
        }
        index = (index + 1) & mask;
    }
    if (first_tomb != SIZE_MAX) {
        rt_struct_types[first_tomb] = (RtStructTypeEntry){ptr, type_id, bytes, layout};
        rt_struct_type_tombs--;
        rt_struct_type_len++;
        return 1;
    }
    return 0;
}

static int rt_struct_type_resize(size_t next_cap) {
    const size_t max_entries = SIZE_MAX / sizeof(RtStructTypeEntry);
    if (next_cap == 0 || (next_cap & (next_cap - 1)) != 0 ||
        next_cap > max_entries || next_cap <= rt_struct_type_len) {
        return 0;
    }
    RtStructTypeEntry* fresh = (RtStructTypeEntry*)calloc(next_cap, sizeof(RtStructTypeEntry));
    if (!fresh) return 0;
    rt_huge_pages(fresh, next_cap * sizeof(RtStructTypeEntry));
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
            if (!rt_struct_type_insert_raw(ptr, old[i].type_id, old[i].bytes, old[i].layout)) {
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

static size_t rt_struct_type_shrink_target(size_t live_count, size_t cur_cap) {
    const size_t max_entries = SIZE_MAX / sizeof(RtStructTypeEntry);
    size_t target_cap = RT_STRUCT_TYPE_MIN_SHRINK_CAP;
    /* Target 25%-50% load after shrink: max(MIN_SHRINK_CAP, next_pow2(live * 4)). */
    size_t desired = live_count <= (max_entries / 4) ? live_count * 4 : max_entries;
    while (target_cap < desired && target_cap < cur_cap && target_cap <= max_entries / 2) {
        target_cap *= 2;
    }
    return target_cap;
}

/* Caller holds rt_struct_type_wrlock().
 * Fail-safe: if resize allocation fails, keeps the existing table intact. */
static void rt_struct_type_maybe_shrink_or_compact_locked(void) {
    if (rt_struct_type_cap == 0) return;
    if (rt_struct_type_cap > RT_STRUCT_TYPE_MIN_SHRINK_CAP) {
        if (rt_struct_type_len == 0) {
            free(rt_struct_types);
            rt_struct_types = NULL;
            rt_struct_type_cap = 0;
            rt_struct_type_tombs = 0;
            return;
        }
        /* Hysteresis: shrink only when live load drops below 12.5% (len * 8 < cap). */
        if (rt_struct_type_len < rt_struct_type_cap / 8) {
            size_t target_cap = rt_struct_type_shrink_target(rt_struct_type_len, rt_struct_type_cap);
            if (target_cap < rt_struct_type_cap) {
                (void)rt_struct_type_resize(target_cap);
                return;
            }
        }
    }
    /* Tombstone compaction: purge tombstones when they occupy >= 50% of slots.
     * Amortized O(1) because at least cap/2 unregisters occur between compactions. */
    if (rt_struct_type_tombs >= rt_struct_type_cap / 2) {
        if (rt_struct_type_len == 0) {
            memset(rt_struct_types, 0, rt_struct_type_cap * sizeof(RtStructTypeEntry));
            rt_struct_type_tombs = 0;
        } else {
            (void)rt_struct_type_resize(rt_struct_type_cap);
        }
    }
}

static int rt_struct_type_needs_rehash(size_t cap) {
    size_t limit = cap - (cap / 4);
    if (limit >= cap && cap > 0) limit = cap - 1;
    if (rt_struct_type_len >= limit) return 1;
    size_t remaining = limit - rt_struct_type_len;
    return rt_struct_type_tombs >= remaining - 1;
}

static int rt_struct_type_register_ptr_full(void* ptr, uint64_t type_id, size_t bytes, uint64_t layout) {
    if (!ptr || (uintptr_t)ptr == RT_STRUCT_TYPE_TOMBSTONE || type_id == 0) return 0;
    uint64_t nominal_id = RT_BASIC_NOMINAL_ID(type_id);
    rt_struct_type_wrlock();
    int ok = 1;
    if (rt_struct_type_cap == 0) {
        ok = rt_struct_type_resize(256);
    } else if (rt_struct_type_needs_rehash(rt_struct_type_cap)) {
        if ((rt_struct_type_len + 1) * 10 < rt_struct_type_cap * 6) {
            size_t target_cap = rt_struct_type_cap;
            if (rt_struct_type_cap > RT_STRUCT_TYPE_MIN_SHRINK_CAP &&
                (rt_struct_type_len + 1) < rt_struct_type_cap / 8) {
                target_cap = rt_struct_type_shrink_target(rt_struct_type_len + 1, rt_struct_type_cap);
            }
            ok = rt_struct_type_resize(target_cap);
        } else {
            size_t grown = rt_struct_type_cap <= (SIZE_MAX / sizeof(RtStructTypeEntry)) / 2
                ? rt_struct_type_cap * 2
                : 0;
            if (grown != 0) {
                ok = rt_struct_type_resize(grown);
            } else if (rt_struct_type_tombs > 0 && rt_struct_type_len + 1 < rt_struct_type_cap) {
                ok = rt_struct_type_resize(rt_struct_type_cap);
            } else {
                ok = 0;
            }
        }
    }
    if (ok && rt_struct_type_len + 1 >= rt_struct_type_cap) ok = 0;
    if (ok && RT_BASIC_IS_STRUCT(type_id) && nominal_id != 0) {
        if (layout != 0) {
            rt_struct_nominal_layout_put_locked(nominal_id, layout);
        } else {
            layout = rt_struct_nominal_layout_get_locked(nominal_id);
        }
    }
    if (ok) ok = rt_struct_type_insert_raw((uintptr_t)ptr, type_id, bytes, layout);
    if (ok) {
        rt_struct_type_mark_used();
        if (RT_BASIC_IS_STRUCT(type_id) && bytes > 0) {
            rt_struct_value_mark_used();
        }
    }
    rt_struct_type_wrunlock();
    return ok;
}

static int rt_struct_type_register_ptr_sized(void* ptr, uint64_t type_id, size_t bytes) {
    return rt_struct_type_register_ptr_full(ptr, type_id, bytes, 0);
}

static int rt_struct_type_register_ptr(void* ptr, uint64_t type_id) {
    return rt_struct_type_register_ptr_full(ptr, type_id, 0, 0);
}

static int rt_struct_type_unregister_locked(void* ptr) {
    if (!ptr || (uintptr_t)ptr == RT_STRUCT_TYPE_TOMBSTONE ||
        rt_struct_type_cap == 0 || rt_struct_type_len == 0) {
        return 0;
    }
    size_t mask = rt_struct_type_cap - 1;
    size_t index = STRUCT_TYPE_REGISTRY_HASH((uintptr_t)ptr) & mask;
    for (size_t probes = 0; probes < rt_struct_type_cap; probes++) {
        uintptr_t entry = rt_struct_types[index].ptr;
        if (entry == 0) break;
        if (entry == (uintptr_t)ptr) {
            rt_struct_types[index] = (RtStructTypeEntry){RT_STRUCT_TYPE_TOMBSTONE, 0, 0, 0};
            rt_struct_type_len--;
            rt_struct_type_tombs++;
            return 1;
        }
        index = (index + 1) & mask;
    }
    return 0;
}

static void rt_struct_type_unregister_ptr(void* ptr) {
    if (!ptr || !rt_struct_type_is_used()) return;
    rt_struct_type_wrlock();
    if (rt_struct_type_unregister_locked(ptr)) {
        rt_struct_type_maybe_shrink_or_compact_locked();
    }
    rt_struct_type_wrunlock();
}

static void rt_struct_type_unregister_batch(uint8_t** ptrs, size_t count) {
    if (!ptrs || count == 0 || !rt_struct_type_is_used()) return;
    rt_struct_type_wrlock();
    if (rt_struct_type_cap != 0 && rt_struct_type_len != 0) {
        for (size_t i = 0; i < count; i++) {
            (void)rt_struct_type_unregister_locked(ptrs[i]);
        }
    }
    rt_struct_type_maybe_shrink_or_compact_locked();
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

static int rt_struct_value_lookup_info(void* ptr, size_t* bytes_out, uint64_t* layout_out) {
    if (!ptr || !rt_struct_value_is_used()) return 0;
    int found = 0;
    rt_struct_type_rdlock();
    if (rt_struct_type_cap != 0 && rt_struct_type_len != 0) {
        size_t mask = rt_struct_type_cap - 1;
        size_t index = STRUCT_TYPE_REGISTRY_HASH((uintptr_t)ptr) & mask;
        for (size_t probes = 0; probes < rt_struct_type_cap; probes++) {
            uintptr_t entry = rt_struct_types[index].ptr;
            if (entry == 0) break;
            if (entry == (uintptr_t)ptr) {
                uint64_t flags = rt_struct_types[index].type_id;
                if (RT_BASIC_IS_STRUCT(flags) && rt_struct_types[index].bytes > 0) {
                    if (bytes_out) *bytes_out = rt_struct_types[index].bytes;
                    if (layout_out) *layout_out = rt_struct_types[index].layout;
                    found = 1;
                }
                break;
            }
            index = (index + 1) & mask;
        }
    }
    rt_struct_type_rdunlock();
    return found;
}

static int rt_struct_value_lookup_bytes(void* ptr, size_t* bytes_out) {
    return rt_struct_value_lookup_info(ptr, bytes_out, NULL);
}
#endif /* !SIMPLE_RT_BASIC_FLAGS_ONLY */

#endif /* SIMPLE_STRUCT_TYPE_REGISTRY_IMPL_H */
