/* Private capture implementation shared by core-C and Rust-owned runtimes.
 * Runtime text, builder, and nil values are accessed only through runtime.h.
 * The including translation unit supplies the standard C headers. */
#ifndef SIMPLE_RUNTIME_COLLECTION_CAPTURE_IMPL_H
#define SIMPLE_RUNTIME_COLLECTION_CAPTURE_IMPL_H

/* Run-scoped collection telemetry. The active path does no file I/O and the
 * inactive path is one atomic load. The driver owns .sprof validation/writing
 * after finish(), outside interpreted or native collection operations. */
#define RT_COLLECTION_CAPTURE_INIT_SLOTS 256u
#define RT_COLLECTION_CAPTURE_MAX_SLOTS 32768u
/* Each site writes one collection sample and up to seven named P6 metric samples.
 * The .sprof loader admits at most 100000 samples across both record kinds. */
#define RT_COLLECTION_CAPTURE_MAX_SITES 14285u
#define RT_COLLECTION_CAPTURE_MAX_RECORDS 100000u
#define RT_COLLECTION_CAPTURE_MAX_SITE_BYTES 4096u
#define RT_COLLECTION_CAPTURE_MAX_TARGET_BYTES 256u

#define RT_COLLECTION_CAPTURE_FLAG_HASH_PROBE 1u
#define RT_COLLECTION_CAPTURE_FLAG_FILTER 2u
#define RT_COLLECTION_CAPTURE_FLAG_LOOP 4u

#ifndef SPL_COLLECTION_CAPTURE_TEXT_COPY
/* Core-C owns NUL-terminated runtime texts and trusted raw C strings. Keep
 * reads bytewise so a short raw allocation need not span the token limit. */
static int64_t spl_collection_capture_core_text_copy(int64_t value, char* buffer,
                                                     size_t max_len) {
    const char* text = rt_interp_cstr(value);
    if (!text || !buffer || max_len > RT_COLLECTION_CAPTURE_MAX_SITE_BYTES) return 0;
    for (size_t i = 0; i <= max_len; i++) {
        if (!text[i]) { buffer[i] = '\0'; return 1; }
        if (i == max_len) return 0;
        buffer[i] = text[i];
    }
    return 0;
}
#define SPL_COLLECTION_CAPTURE_TEXT_COPY(value, buffer, max_len) \
    spl_collection_capture_core_text_copy((value), (buffer), (max_len))
#endif

static const char* spl_collection_capture_text(int64_t value, char* buffer,
                                              size_t max_len) {
    return SPL_COLLECTION_CAPTURE_TEXT_COPY(value, buffer, max_len) ? buffer : NULL;
}

typedef struct RtCollectionCaptureEntry {
    char* site;
    uint64_t hash;
    int64_t current_size;
    int64_t peak_size;
    int64_t lookups;
    int64_t hits;
    int64_t misses;
    int64_t materializations;
    int64_t hash_probes;
    int64_t hash_collisions;
    int64_t filter_evaluated;
    int64_t filter_accepted;
    int64_t loop_trips;
    uint8_t observed_flags;
} RtCollectionCaptureEntry;

static atomic_flag spl_collection_capture_lock = ATOMIC_FLAG_INIT;
static _Atomic int spl_collection_capture_active = 0;
static RtCollectionCaptureEntry* spl_collection_capture_slots = NULL;
static size_t spl_collection_capture_capacity = 0;
static char* spl_collection_capture_target = NULL;
static size_t spl_collection_capture_count = 0;
static size_t spl_collection_capture_record_count = 0;
static int spl_collection_capture_error = 0;

static void spl_collection_capture_lock_enter(void) {
    while (atomic_flag_test_and_set_explicit(&spl_collection_capture_lock,
                                             memory_order_acquire)) { }
}

static void spl_collection_capture_lock_leave(void) {
    atomic_flag_clear_explicit(&spl_collection_capture_lock, memory_order_release);
}

static int spl_collection_capture_token_valid(const char* text, size_t max_len,
                                             int require_site) {
    if (!text) return 0;
    size_t len = strlen(text);
    if (len == 0 || len > max_len) return 0;
    if (require_site && (len < 6 || memcmp(text, "ast://", 6) != 0)) return 0;
    for (size_t i = 0; i < len; i++) {
        if (text[i] == ';' || text[i] == '\n' || text[i] == '\r') return 0;
    }
    return 1;
}

static char* spl_collection_capture_copy(const char* text) {
    size_t len = strlen(text);
    char* copy = (char*)malloc(len + 1);
    if (copy) memcpy(copy, text, len + 1);
    return copy;
}

static uint64_t spl_collection_capture_hash(const char* site) {
    uint64_t hash = UINT64_C(14695981039346656037);
    for (const unsigned char* p = (const unsigned char*)site; *p; p++) {
        hash = (hash ^ *p) * UINT64_C(1099511628211);
    }
    return hash;
}

static void spl_collection_capture_free_slots(RtCollectionCaptureEntry* slots, size_t cap) {
    if (!slots) return;
    for (size_t i = 0; i < cap; i++) free(slots[i].site);
    free(slots);
}

static int spl_collection_capture_rehash_locked(void) {
    if (spl_collection_capture_capacity >= RT_COLLECTION_CAPTURE_MAX_SLOTS) return 1;
    size_t new_cap = spl_collection_capture_capacity ? spl_collection_capture_capacity * 2u
                                                     : RT_COLLECTION_CAPTURE_INIT_SLOTS;
    if (new_cap > RT_COLLECTION_CAPTURE_MAX_SLOTS) new_cap = RT_COLLECTION_CAPTURE_MAX_SLOTS;
    RtCollectionCaptureEntry* new_slots = (RtCollectionCaptureEntry*)calloc(
        new_cap, sizeof(RtCollectionCaptureEntry));
    if (!new_slots) return 0;
    size_t mask = new_cap - 1u;
    for (size_t i = 0; i < spl_collection_capture_capacity; i++) {
        if (!spl_collection_capture_slots[i].site) continue;
        size_t idx = (size_t)(spl_collection_capture_slots[i].hash & mask);
        while (new_slots[idx].site) idx = (idx + 1u) & mask;
        new_slots[idx] = spl_collection_capture_slots[i];
    }
    free(spl_collection_capture_slots);
    spl_collection_capture_slots = new_slots;
    spl_collection_capture_capacity = new_cap;
    return 1;
}

static RtCollectionCaptureEntry* spl_collection_capture_find_site_locked(const char* site) {
    if (!spl_collection_capture_slots || spl_collection_capture_capacity == 0) return NULL;
    uint64_t hash = spl_collection_capture_hash(site);
    size_t cap = spl_collection_capture_capacity;
    size_t mask = cap - 1u;
    size_t first = (size_t)(hash & mask);
    for (size_t probe = 0; probe < cap; probe++) {
        RtCollectionCaptureEntry* entry = &spl_collection_capture_slots[(first + probe) & mask];
        if (entry->site) {
            if (entry->hash == hash && strcmp(entry->site, site) == 0) return entry;
            continue;
        }
        return NULL;
    }
    return NULL;
}

static RtCollectionCaptureEntry* spl_collection_capture_site_locked(const char* site) {
    RtCollectionCaptureEntry* existing = spl_collection_capture_find_site_locked(site);
    if (existing) return existing;
    if (spl_collection_capture_count >= RT_COLLECTION_CAPTURE_MAX_SITES ||
            spl_collection_capture_record_count > RT_COLLECTION_CAPTURE_MAX_RECORDS - 5u)
        return NULL;
    if ((spl_collection_capture_count + 1u) * 10u >= spl_collection_capture_capacity * 7u &&
            spl_collection_capture_capacity < RT_COLLECTION_CAPTURE_MAX_SLOTS) {
        if (!spl_collection_capture_rehash_locked()) return NULL;
    }
    uint64_t hash = spl_collection_capture_hash(site);
    size_t cap = spl_collection_capture_capacity;
    size_t mask = cap - 1u;
    size_t first = (size_t)(hash & mask);
    for (size_t probe = 0; probe < cap; probe++) {
        RtCollectionCaptureEntry* entry = &spl_collection_capture_slots[(first + probe) & mask];
        if (entry->site) continue;
        entry->site = spl_collection_capture_copy(site);
        if (!entry->site) return NULL;
        entry->hash = hash;
        spl_collection_capture_count++;
        spl_collection_capture_record_count += 5u;
        return entry;
    }
    return NULL;
}

static int spl_collection_capture_target_matches_locked(const char* target) {
    return target && (target[0] == '\0' ||
        (spl_collection_capture_target && strcmp(target, spl_collection_capture_target) == 0));
}

int64_t spl_collection_capture_begin(int64_t target_value) {
    char target_buffer[RT_COLLECTION_CAPTURE_MAX_TARGET_BYTES + 1];
    const char* target = spl_collection_capture_text(target_value, target_buffer,
        RT_COLLECTION_CAPTURE_MAX_TARGET_BYTES);
    if (!spl_collection_capture_token_valid(target, RT_COLLECTION_CAPTURE_MAX_TARGET_BYTES, 0))
        return 0;
    char* owned_target = spl_collection_capture_copy(target);
    RtCollectionCaptureEntry* slots = (RtCollectionCaptureEntry*)calloc(
        RT_COLLECTION_CAPTURE_INIT_SLOTS, sizeof(RtCollectionCaptureEntry));
    if (!owned_target || !slots) {
        free(owned_target);
        free(slots);
        return 0;
    }
    spl_collection_capture_lock_enter();
    if (atomic_load_explicit(&spl_collection_capture_active, memory_order_relaxed)) {
        spl_collection_capture_lock_leave();
        free(owned_target);
        free(slots);
        return 0;
    }
    spl_collection_capture_slots = slots;
    spl_collection_capture_capacity = RT_COLLECTION_CAPTURE_INIT_SLOTS;
    spl_collection_capture_target = owned_target;
    spl_collection_capture_count = 0;
    spl_collection_capture_record_count = 0;
    spl_collection_capture_error = 0;
    atomic_store_explicit(&spl_collection_capture_active, 1, memory_order_release);
    spl_collection_capture_lock_leave();
    return 1;
}

/* Shared prologue of every note_* entry point. Returns 0 (lock NOT held) when
 * capture is inactive or the target does not match: the caller returns 1.
 * Returns 1 with the lock held and *site_out decoded into site_buffer. */
static int spl_collection_capture_enter_site(int64_t site_value, int64_t target_value,
                                             char* site_buffer, const char** site_out) {
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_acquire)) return 0;
    char target_buffer[RT_COLLECTION_CAPTURE_MAX_TARGET_BYTES + 1];
    const char* target = spl_collection_capture_text(target_value, target_buffer,
        RT_COLLECTION_CAPTURE_MAX_TARGET_BYTES);
    spl_collection_capture_lock_enter();
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_relaxed) ||
            !spl_collection_capture_target_matches_locked(target)) {
        spl_collection_capture_lock_leave();
        return 0;
    }
    *site_out = spl_collection_capture_text(site_value, site_buffer,
        RT_COLLECTION_CAPTURE_MAX_SITE_BYTES);
    return 1;
}

static int64_t spl_collection_capture_note_size_active(int64_t site_value, int64_t target_value,
                                                      int64_t size) {
    char site_buffer[RT_COLLECTION_CAPTURE_MAX_SITE_BYTES + 1];
    const char* site = NULL;
    if (!spl_collection_capture_enter_site(site_value, target_value, site_buffer, &site))
        return 1;
    if (size < 0 || !spl_collection_capture_token_valid(site,
            RT_COLLECTION_CAPTURE_MAX_SITE_BYTES, 1)) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    RtCollectionCaptureEntry* entry = spl_collection_capture_site_locked(site);
    if (!entry) spl_collection_capture_error = 1;
    else {
        entry->current_size = size;
        if (size > entry->peak_size) entry->peak_size = size;
    }
    spl_collection_capture_lock_leave();
    return entry ? 1 : 0;
}

int64_t spl_collection_capture_note_size(int64_t site_value, int64_t target_value,
                                        int64_t size) {
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_acquire))
        return 1;
    return spl_collection_capture_note_size_active(site_value, target_value, size);
}

static int64_t spl_collection_capture_note_lookup_active(int64_t site_value, int64_t target_value,
                                                        int64_t found) {
    char site_buffer[RT_COLLECTION_CAPTURE_MAX_SITE_BYTES + 1];
    const char* site = NULL;
    if (!spl_collection_capture_enter_site(site_value, target_value, site_buffer, &site))
        return 1;
    if ((found != 0 && found != 1) || !spl_collection_capture_token_valid(site,
            RT_COLLECTION_CAPTURE_MAX_SITE_BYTES, 1)) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    RtCollectionCaptureEntry* entry = spl_collection_capture_site_locked(site);
    if (!entry || entry->lookups == INT64_MAX ||
            (found && entry->hits == INT64_MAX) ||
            (!found && entry->misses == INT64_MAX)) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    entry->lookups++;
    if (found) entry->hits++;
    else entry->misses++;
    spl_collection_capture_lock_leave();
    return 1;
}

int64_t spl_collection_capture_note_lookup(int64_t site_value, int64_t target_value,
                                          int64_t found) {
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_acquire))
        return 1;
    return spl_collection_capture_note_lookup_active(site_value, target_value, found);
}

static int64_t spl_collection_capture_note_materialization_active(int64_t site_value,
                                                                 int64_t target_value) {
    char site_buffer[RT_COLLECTION_CAPTURE_MAX_SITE_BYTES + 1];
    const char* site = NULL;
    if (!spl_collection_capture_enter_site(site_value, target_value, site_buffer, &site))
        return 1;
    if (!spl_collection_capture_token_valid(site, RT_COLLECTION_CAPTURE_MAX_SITE_BYTES, 1)) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    RtCollectionCaptureEntry* entry = spl_collection_capture_site_locked(site);
    if (!entry || entry->materializations == INT64_MAX) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    entry->materializations++;
    spl_collection_capture_lock_leave();
    return 1;
}

int64_t spl_collection_capture_note_materialization(int64_t site_value,
                                                   int64_t target_value) {
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_acquire))
        return 1;
    return spl_collection_capture_note_materialization_active(site_value, target_value);
}

static int64_t spl_collection_capture_note_hash_probe_active(int64_t site_value,
                                                            int64_t target_value,
                                                            int64_t probes,
                                                            int64_t collisions) {
    char site_buffer[RT_COLLECTION_CAPTURE_MAX_SITE_BYTES + 1];
    const char* site = NULL;
    if (!spl_collection_capture_enter_site(site_value, target_value, site_buffer, &site))
        return 1;
    if (probes < 1 || collisions < 0 || collisions > probes ||
            !spl_collection_capture_token_valid(site,
                RT_COLLECTION_CAPTURE_MAX_SITE_BYTES, 1)) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    RtCollectionCaptureEntry* entry = spl_collection_capture_find_site_locked(site);
    int adds_hash_metrics = !entry || !(entry->observed_flags & RT_COLLECTION_CAPTURE_FLAG_HASH_PROBE);
    size_t new_records = (entry ? 0u : 5u) + (adds_hash_metrics ? 2u : 0u);
    if (spl_collection_capture_record_count > RT_COLLECTION_CAPTURE_MAX_RECORDS - new_records) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    if (!entry) entry = spl_collection_capture_site_locked(site);
    if (!entry || entry->hash_probes > INT64_MAX - probes ||
            entry->hash_collisions > INT64_MAX - collisions) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    entry->hash_probes += probes;
    entry->hash_collisions += collisions;
    if (adds_hash_metrics) spl_collection_capture_record_count += 2u;
    entry->observed_flags |= RT_COLLECTION_CAPTURE_FLAG_HASH_PROBE;
    spl_collection_capture_lock_leave();
    return 1;
}

int64_t spl_collection_capture_note_hash_probe(int64_t site_value,
                                              int64_t target_value,
                                              int64_t probes,
                                              int64_t collisions) {
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_acquire))
        return 1;
    return spl_collection_capture_note_hash_probe_active(site_value, target_value, probes, collisions);
}

static int64_t spl_collection_capture_note_filter_active(int64_t site_value,
                                                        int64_t target_value,
                                                        int64_t evaluated,
                                                        int64_t accepted) {
    char site_buffer[RT_COLLECTION_CAPTURE_MAX_SITE_BYTES + 1];
    const char* site = NULL;
    if (!spl_collection_capture_enter_site(site_value, target_value, site_buffer, &site))
        return 1;
    if (evaluated < 0 || accepted < 0 || accepted > evaluated ||
            !spl_collection_capture_token_valid(site,
                RT_COLLECTION_CAPTURE_MAX_SITE_BYTES, 1)) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    /* Empty input has no selectivity denominator and contributes no sample. */
    if (evaluated == 0) {
        spl_collection_capture_lock_leave();
        return 1;
    }
    RtCollectionCaptureEntry* entry = spl_collection_capture_find_site_locked(site);
    int adds_filter_metric = !entry || !(entry->observed_flags & RT_COLLECTION_CAPTURE_FLAG_FILTER);
    size_t new_records = (entry ? 0u : 5u) + (adds_filter_metric ? 1u : 0u);
    if (spl_collection_capture_record_count > RT_COLLECTION_CAPTURE_MAX_RECORDS - new_records) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    if (!entry) entry = spl_collection_capture_site_locked(site);
    if (!entry || entry->filter_evaluated > INT64_MAX - evaluated ||
            entry->filter_accepted > INT64_MAX - accepted) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    entry->filter_evaluated += evaluated;
    entry->filter_accepted += accepted;
    if (adds_filter_metric) spl_collection_capture_record_count++;
    entry->observed_flags |= RT_COLLECTION_CAPTURE_FLAG_FILTER;
    spl_collection_capture_lock_leave();
    return 1;
}

int64_t spl_collection_capture_note_filter(int64_t site_value,
                                           int64_t target_value,
                                           int64_t evaluated,
                                           int64_t accepted) {
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_acquire))
        return 1;
    return spl_collection_capture_note_filter_active(site_value, target_value, evaluated, accepted);
}

/* A loop completion belongs to an already observed collection site. It must
 * not invent a zero-cardinality collection for an unknown loop identity. */
static int64_t spl_collection_capture_note_loop_active(int64_t site_value,
                                                      int64_t target_value,
                                                      int64_t trips) {
    char site_buffer[RT_COLLECTION_CAPTURE_MAX_SITE_BYTES + 1];
    const char* site = NULL;
    if (!spl_collection_capture_enter_site(site_value, target_value, site_buffer, &site))
        return 1;
    RtCollectionCaptureEntry* entry = NULL;
    if (trips >= 0 && spl_collection_capture_token_valid(site,
            RT_COLLECTION_CAPTURE_MAX_SITE_BYTES, 1))
        entry = spl_collection_capture_find_site_locked(site);
    if (!entry || entry->loop_trips > INT64_MAX - trips ||
            (!(entry->observed_flags & RT_COLLECTION_CAPTURE_FLAG_LOOP) &&
             spl_collection_capture_record_count >= RT_COLLECTION_CAPTURE_MAX_RECORDS)) {
        spl_collection_capture_error = 1;
        spl_collection_capture_lock_leave();
        return 0;
    }
    entry->loop_trips += trips;
    if (!(entry->observed_flags & RT_COLLECTION_CAPTURE_FLAG_LOOP))
        spl_collection_capture_record_count++;
    entry->observed_flags |= RT_COLLECTION_CAPTURE_FLAG_LOOP;
    spl_collection_capture_lock_leave();
    return 1;
}

int64_t spl_collection_capture_note_loop(int64_t site_value,
                                         int64_t target_value,
                                         int64_t trips) {
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_acquire))
        return 1;
    return spl_collection_capture_note_loop_active(site_value, target_value, trips);
}

/* Return floor(accepted * 1000000 / evaluated) without overflowing i64. */
static int64_t spl_collection_capture_filter_selectivity(int64_t evaluated,
                                                         int64_t accepted) {
    const uint64_t scale = UINT64_C(1000000);
    uint64_t denominator = (uint64_t)evaluated;
    uint64_t numerator = (uint64_t)accepted;
    if (denominator == 0 || numerator > denominator) return -1;
    if (numerator == denominator) return (int64_t)scale;

    uint64_t whole = denominator / scale;
    uint64_t remainder = denominator % scale;
    uint64_t low = 0;
    uint64_t high = scale + 1;
    while (low + 1 < high) {
        uint64_t candidate = low + (high - low) / 2;
        uint64_t partial = candidate * remainder;
        uint64_t needed = candidate * whole + partial / scale +
            (partial % scale == 0 ? 0 : 1);
        if (numerator >= needed) low = candidate;
        else high = candidate;
    }
    return (int64_t)low;
}

static int spl_collection_capture_entry_order(const void* left, const void* right) {
    const RtCollectionCaptureEntry* a = *(const RtCollectionCaptureEntry* const*)left;
    const RtCollectionCaptureEntry* b = *(const RtCollectionCaptureEntry* const*)right;
    return strcmp(a->site, b->site);
}

int64_t spl_collection_capture_finish(void) {
    spl_collection_capture_lock_enter();
    if (!atomic_load_explicit(&spl_collection_capture_active, memory_order_relaxed)) {
        spl_collection_capture_lock_leave();
        return rt_value_nil();
    }
    atomic_store_explicit(&spl_collection_capture_active, 0, memory_order_release);
    RtCollectionCaptureEntry* slots = spl_collection_capture_slots;
    size_t cap = spl_collection_capture_capacity;
    char* target = spl_collection_capture_target;
    size_t count = spl_collection_capture_count;
    int failed = spl_collection_capture_error;
    spl_collection_capture_slots = NULL;
    spl_collection_capture_capacity = 0;
    spl_collection_capture_target = NULL;
    spl_collection_capture_count = 0;
    spl_collection_capture_record_count = 0;
    spl_collection_capture_error = 0;
    spl_collection_capture_lock_leave();

    RtCollectionCaptureEntry** ordered = count ?
        (RtCollectionCaptureEntry**)malloc(count * sizeof(*ordered)) : NULL;
    if (count && !ordered) failed = 1;
    if (!failed) {
        size_t next = 0;
        for (size_t i = 0; i < cap; i++) {
            if (slots[i].site) ordered[next++] = &slots[i];
        }
        if (next != count) failed = 1;
    }
    if (!failed && count) qsort(ordered, count, sizeof(*ordered),
                               spl_collection_capture_entry_order);
    int64_t builder = failed ? 0 : rt_string_builder_new();
    if (!failed && !builder) failed = 1;
    size_t next_metric_sample = count;
    for (size_t i = 0; !failed && i < count; i++) {
        char row[8192];
        RtCollectionCaptureEntry* entry = ordered[i];
        int len = snprintf(row, sizeof(row),
            "%scollection;sample=%zu;site=%s;target=%s;samples=1;size_p95=%lld;lookup_p95=%lld;hits_p95=%lld;misses_p95=%lld",
            i ? "\n" : "", i, entry->site, target,
            (long long)entry->peak_size, (long long)entry->lookups,
            (long long)entry->hits, (long long)entry->misses);
        if (len < 0 || (size_t)len >= sizeof(row)) {
            failed = 1;
            break;
        }
        int64_t text = rt_string_new((const uint8_t*)row, (uint64_t)len);
        if (text == rt_value_nil() || !rt_string_builder_push(builder, text)) failed = 1;
    }
    for (size_t i = 0; !failed && i < count; i++) {
        RtCollectionCaptureEntry* entry = ordered[i];
        const char* names[8] = {
            "collection_size", "lookup_count", "distinct_key_count",
            "materialization_count", "hash_probe_count", "hash_collision_count",
            "filter_selectivity", "loop_trip_count"
        };
        const int64_t values[8] = {
            entry->peak_size, entry->lookups, entry->current_size,
            entry->materializations, entry->hash_probes, entry->hash_collisions,
            spl_collection_capture_filter_selectivity(entry->filter_evaluated,
                entry->filter_accepted), entry->loop_trips
        };
        for (size_t metric = 0; !failed && metric < 8; metric++) {
            if ((metric == 4 || metric == 5) &&
                    !(entry->observed_flags & RT_COLLECTION_CAPTURE_FLAG_HASH_PROBE)) continue;
            if (metric == 6 && !(entry->observed_flags & RT_COLLECTION_CAPTURE_FLAG_FILTER)) continue;
            if (metric == 7 && !(entry->observed_flags & RT_COLLECTION_CAPTURE_FLAG_LOOP)) continue;
            char row[8192];
            size_t sample_id = next_metric_sample++;
            int len = snprintf(row, sizeof(row),
                "\nmetric;sample=%zu;site=%s;target=%s;name=%s;value=%lld",
                sample_id, entry->site, target, names[metric],
                (long long)values[metric]);
            if (len < 0 || (size_t)len >= sizeof(row)) {
                failed = 1;
                break;
            }
            int64_t text = rt_string_new((const uint8_t*)row, (uint64_t)len);
            if (text == rt_value_nil() || !rt_string_builder_push(builder, text))
                failed = 1;
        }
    }
    int64_t result = failed ? rt_value_nil() : rt_string_builder_finish(builder);
    if (failed && builder) rt_string_builder_free(builder);
    free(ordered);
    spl_collection_capture_free_slots(slots, cap);
    free(target);
    return result;
}

int64_t spl_collection_capture_abort(void) {
    spl_collection_capture_lock_enter();
    atomic_store_explicit(&spl_collection_capture_active, 0, memory_order_release);
    RtCollectionCaptureEntry* slots = spl_collection_capture_slots;
    size_t cap = spl_collection_capture_capacity;
    char* target = spl_collection_capture_target;
    spl_collection_capture_slots = NULL;
    spl_collection_capture_capacity = 0;
    spl_collection_capture_target = NULL;
    spl_collection_capture_count = 0;
    spl_collection_capture_record_count = 0;
    spl_collection_capture_error = 0;
    spl_collection_capture_lock_leave();
    spl_collection_capture_free_slots(slots, cap);
    free(target);
    return 1;
}

#endif
