/* Shared immutable enum variants without a payload for freestanding boot runtimes.
 *
 * Compiled code constructs the right-hand side of comparisons such as
 * `state == State.Closed` on every evaluation via rt_enum_new and never frees
 * it. Matching the x86_64 boot runtime (and hosted enum_new_unit_singleton),
 * payloads of nil, 0, true, false, and raw 1 (bool in a native Option) share
 * one object per (enum_id, discriminant, payload) triple.
 *
 * Lock-free open addressing: a slot is claimed (1), populated, then published
 * with release ordering. Concurrent callers that see a claimed slot skip past
 * it; worst case is two equal objects, and equality compares id/discriminant/
 * payload. When no slot is found within SHARED_ENUM_PROBES probes, callers
 * allocate a fresh object and log once.
 */
#ifndef SIMPLEOS_BAREMETAL_SHARED_ENUMS_H
#define SIMPLEOS_BAREMETAL_SHARED_ENUMS_H

#include <stdint.h>

#ifndef SHARED_ENUMS
#define SHARED_ENUMS 2048u /* power of two */
#endif
#ifndef SHARED_ENUM_PROBES
#define SHARED_ENUM_PROBES 64u
#endif

static inline int _shared_enum_is_plain(int64_t payload, int64_t nil_val,
                                        int64_t true_val, int64_t false_val)
{
    return payload == nil_val || payload == 0 || payload == 1 ||
           payload == true_val || payload == false_val;
}

static inline uint32_t _shared_enum_slot_index(uint32_t enum_id,
                                               uint32_t discriminant,
                                               int64_t payload)
{
    return ((enum_id * 31u + discriminant) * 31u + (uint32_t)payload) * 2654435769u >> 21;
}

#define DEFINE_SHARED_ENUM_TABLE(VALUE_T, TABLE_NAME, FULL_NAME) \
    static struct {                                              \
        uint32_t enum_id;                                        \
        uint32_t discriminant;                                   \
        VALUE_T  payload;                                        \
        VALUE_T  value; /* 0 free, 1 claimed, else object */     \
    } TABLE_NAME[SHARED_ENUMS];                                  \
    static int FULL_NAME

#define SHARED_ENUM_LOOKUP(TABLE_NAME, ENUM_ID, DISC, PAYLOAD, VALUE_T, PROBE_VAR, AT_VAR) \
    do {                                                                                   \
        (AT_VAR) = _shared_enum_slot_index((ENUM_ID), (DISC), (int64_t)(PAYLOAD));         \
        for ((PROBE_VAR) = 0; (PROBE_VAR) < SHARED_ENUM_PROBES; (PROBE_VAR)++) {           \
            uint32_t _idx = ((AT_VAR) + (PROBE_VAR)) & (SHARED_ENUMS - 1u);                \
            VALUE_T _v = __atomic_load_n(&(TABLE_NAME)[_idx].value, __ATOMIC_ACQUIRE);     \
            if (_v == (VALUE_T)0) break;                                                   \
            if (_v != (VALUE_T)1 &&                                                        \
                (TABLE_NAME)[_idx].enum_id == (ENUM_ID) &&                                 \
                (TABLE_NAME)[_idx].discriminant == (DISC) &&                               \
                (TABLE_NAME)[_idx].payload == (PAYLOAD)) {                                 \
                return _v;                                                                 \
            }                                                                              \
        }                                                                                  \
    } while (0)

#define SHARED_ENUM_PUBLISH(TABLE_NAME, FULL_NAME, ENUM_ID, DISC, PAYLOAD, NEW_VAL, VALUE_T, PROBE_VAR, AT_VAR, LOG_FN) \
    do {                                                                                                                \
        for (; (PROBE_VAR) < SHARED_ENUM_PROBES; (PROBE_VAR)++) {                                                       \
            uint32_t _idx = ((AT_VAR) + (PROBE_VAR)) & (SHARED_ENUMS - 1u);                                             \
            VALUE_T _exp = (VALUE_T)0;                                                                                  \
            if (!__atomic_compare_exchange_n(&(TABLE_NAME)[_idx].value, &_exp, (VALUE_T)1,                              \
                                             0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) continue;                          \
            (TABLE_NAME)[_idx].enum_id = (ENUM_ID);                                                                     \
            (TABLE_NAME)[_idx].discriminant = (DISC);                                                                   \
            (TABLE_NAME)[_idx].payload = (PAYLOAD);                                                                     \
            __atomic_store_n(&(TABLE_NAME)[_idx].value, (NEW_VAL), __ATOMIC_RELEASE);                                   \
            break;                                                                                                      \
        }                                                                                                               \
        if ((PROBE_VAR) == SHARED_ENUM_PROBES && !__atomic_exchange_n(&(FULL_NAME), 1, __ATOMIC_RELAXED)) {             \
            LOG_FN("[runtime] no slot for a shared enum value; such values now use heap at each use\r\n");              \
        }                                                                                                               \
    } while (0)

#endif /* SIMPLEOS_BAREMETAL_SHARED_ENUMS_H */
