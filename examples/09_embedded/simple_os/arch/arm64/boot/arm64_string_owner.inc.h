/* Single-owner ARM64 arena. Keep ownership outside RuntimeString so the
 * compiler's length and byte offsets remain unchanged. Only an exact live
 * handle may release storage. Borrowed pointers never serve as metadata. */
typedef struct ArmStringOwner {
    /* Keep next last so refs does not abut RuntimeString.hdr.type and get
     * merged by -O2 into an unaligned 8-byte store when the MMU is off. */
    uint32_t bytes;
    uint32_t refs;
    struct ArmStringOwner *next;
} ArmStringOwner;
_Static_assert(sizeof(ArmStringOwner) == 16, "preserve heap alignment");

#define ARM_STRING_BUCKETS 16384u
static ArmStringOwner *arm_strings[ARM_STRING_BUCKETS];
static ArmStringOwner *arm_string_bins[LARGE_ALLOC_MIN / 16u];

static ArmStringOwner **arm_string_slot(const void *s)
{
    uintptr_t key = (uintptr_t)s >> 4;
    return &arm_strings[(key ^ (key >> 14)) & (ARM_STRING_BUCKETS - 1u)];
}

static ArmStringOwner **arm_string_find(RuntimeValue value)
{
    if (!IS_HEAP(value)) return NULL;
    const void *s = DECODE_PTR(value);
    ArmStringOwner **slot = arm_string_slot(s);
    while (*slot) {
        if ((const void *)(*slot + 1) == s) return slot;
        slot = &(*slot)->next;
    }
    return NULL;
}

static RuntimeString *arm_string_alloc(size_t bytes)
{
    if (bytes < sizeof(RuntimeString) + 1 || bytes > sizeof(_heap) - 31u) return NULL;
    size_t size = (bytes + sizeof(ArmStringOwner) + 15u) & ~(size_t)15;
    ArmStringOwner *owner;
    if (size < LARGE_ALLOC_MIN && arm_string_bins[size / 16u]) {
        owner = arm_string_bins[size / 16u];
        arm_string_bins[size / 16u] = owner->next;
        g_heap_reused_bytes += size;
    } else {
        owner = (ArmStringOwner *)malloc(size);
        if (!owner) return NULL;
    }
    RuntimeString *s = (RuntimeString *)(owner + 1);
    ArmStringOwner **slot = arm_string_slot(s);
    owner->bytes = (uint32_t)size;
    owner->refs = 1;
    owner->next = *slot;
    *slot = owner;
    return s;
}

/* Containers in this arena do not issue matching reference drops. Once
 * stored in one, keep the string for the arena lifetime. Unlink permanent
 * values so literal cache churn cannot grow the live lookup chains. */
static RuntimeValue arm_string_pin(RuntimeValue value)
{
    ArmStringOwner **slot = arm_string_find(value);
    if (slot) *slot = (*slot)->next;
    return value;
}

static RuntimeValue arm_string_literal(RuntimeValue data, RuntimeValue length)
{
    return arm_string_pin(rt_string_new(data, length));
}

int8_t rt_rc_retain(int64_t value)
{
    ArmStringOwner **slot = arm_string_find(value);
    if (!slot || (*slot)->refs == UINT32_MAX) return 0;
    ++(*slot)->refs;
    return 1;
}

static RuntimeValue arm_string_alias(RuntimeValue value)
{
    rt_rc_retain(value);
    return value;
}

int64_t rt_string_free(int64_t value)
{
    ArmStringOwner **slot = arm_string_find(value);
    if (!slot) return 0;
    ArmStringOwner *owner = *slot;
    RuntimeString *s = (RuntimeString *)(owner + 1);
    if (s->hdr.type != HEAP_STRING || owner->refs == UINT32_MAX) return 0;
    if (owner->refs > 1) {
        --owner->refs;
        return 0;
    }
    *slot = owner->next;
    s->hdr.type = 0;
    if (owner->bytes < LARGE_ALLOC_MIN) {
        size_t bin = owner->bytes / 16u;
        owner->next = arm_string_bins[bin];
        arm_string_bins[bin] = owner;
        g_heap_freed_bytes += owner->bytes;
    } else {
        free(owner);
    }
    return 1;
}
