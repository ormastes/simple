/* Scoped parser-heap reclamation self-check.
 *
 * The core-C bootstrap runtime capsule compiles and runs this check.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "../runtime.h"

extern int64_t rt_dict_new(int64_t cap_hint);
extern int64_t rt_dict_get(int64_t dict, int64_t key);
extern int8_t rt_dict_set(int64_t dict, int64_t key, int64_t value);

static int failures = 0;

static void check(int condition, const char* message) {
    if (condition) {
        printf("  ok   %s\n", message);
    } else {
        printf("  FAIL %s\n", message);
        failures++;
    }
}

/* A check that could not run is named and counted, never dropped silently. */
static int skipped = 0;

static void skip(int required, const char* message) {
    if (required) {
        check(0, message);
        return;
    }
    printf("  SKIP %s\n", message);
    skipped++;
}

static clock_t time_empty_scopes(int count) {
    clock_t start = clock();
    if (start == (clock_t)-1) return (clock_t)-1;
    for (int i = 0; i < count; i++) {
        if (!rt_transient_array_scope_begin() || !rt_transient_array_scope_end()) {
            return (clock_t)-1;
        }
    }
    clock_t finish = clock();
    return finish == (clock_t)-1 ? (clock_t)-1 : finish - start;
}

typedef struct Graph {
    SplArray* outer;
    SplArray* inner;
    int64_t dict;
    int64_t enum_value;
    int64_t closure;
    int64_t float_value;
} Graph;

static Graph make_graph(int32_t enum_id) {
    Graph graph = {0};
    graph.outer = rt_array_new(2);
    graph.inner = rt_array_new(2);
    graph.dict = rt_dict_new(0);
    graph.float_value = rt_value_float(0.125);
    graph.enum_value = rt_enum_new(enum_id, 1, graph.float_value);
    graph.closure = rt_closure_new(1, 1);
    rt_array_push(graph.outer, graph.dict);
    rt_dict_set(graph.dict, graph.enum_value, graph.closure);
    rt_closure_set_capture(graph.closure, 0, (int64_t)(uintptr_t)graph.inner);
    rt_array_push(graph.inner, graph.float_value);
    rt_array_push(graph.inner, (int64_t)(uintptr_t)graph.outer);
    return graph;
}

/* Same ABI fixture links independently against core-C and Rust bootstrap
 * providers. It mirrors the typed text-array owner used by surface freezing. */
static void check_retained_text_array(void) {
    const char *persistent_bytes = "persistent surface name outside the transient retention scope";
    const char *transient_bytes = "fresh logical surface name inside the transient retention scope";
    const char *discarded_bytes = "discarded text not reachable from the retained surface names";
    int64_t persistent = rt_string_new((const uint8_t*)persistent_bytes, strlen(persistent_bytes));
    check(rt_transient_array_scope_begin() == 1, "text owner scope begins");
    int64_t fresh = rt_string_new((const uint8_t*)transient_bytes, strlen(transient_bytes));
    int64_t discarded = rt_string_new((const uint8_t*)discarded_bytes, strlen(discarded_bytes));
    SplArray *unpaused = rt_array_new(1);
    rt_array_push(unpaused, fresh);
    check(rt_transient_heap_promote((int64_t)(uintptr_t)unpaused) == 0,
          "unpaused graph promotion failure propagates");
    check(rt_transient_array_scope_pause() == 1, "text owner scope pauses");
    SplArray *names = rt_array_new(4);
    rt_array_push(names, fresh);
    rt_array_push(names, fresh); /* canonical alias of the logical name */
    rt_array_push(names, persistent);
    rt_array_push(names, persistent);
    check(rt_transient_heap_promote((int64_t)(uintptr_t)names) == 1,
          "mixed transient and persistent aliased texts promote as a graph");
    check(rt_transient_heap_promote((int64_t)(uintptr_t)names) == 1,
          "graph success is idempotent, not a membership predicate");
    rt_array_free(names); /* shallow: do not leak the temporary owner */
    check(rt_transient_array_scope_end() == 1, "text owner scope ends");
    check(rt_string_len(fresh) == (int64_t)strlen(transient_bytes) &&
              memcmp(rt_string_data(fresh), transient_bytes, strlen(transient_bytes)) == 0,
          "fresh scalar text survives owner disposal and scope release");
    check(rt_string_len(persistent) == (int64_t)strlen(persistent_bytes) &&
              memcmp(rt_string_data(persistent), persistent_bytes, strlen(persistent_bytes)) == 0,
          "pre-existing persistent scalar text survives");
    check(rt_string_free(discarded) == 0, "unreachable transient text was reclaimed");
    SplArray *outside = rt_array_new(1);
    rt_array_push(outside, fresh);
    check(rt_transient_heap_promote((int64_t)(uintptr_t)outside) == 0,
          "missing scope graph promotion failure propagates");
    rt_array_free(outside);
    check(rt_string_free(fresh) == 1, "retained fresh text has final release ownership");
    check(rt_string_free(persistent) == 1, "persistent text has final release ownership");
}

/* One scope that grows the transient raw table past its retained capacity
 * (2^21 entries) must not make every later scope end scan and clear that
 * high-water table, and the regrown table must still register, promote and
 * reclaim raw blocks. 3.2M blocks drive the table to 2^23 entries. */
static void check_raw_table_release_after_oversized_scope(void) {
    const int64_t oversized_blocks = 3200000;
    check(rt_transient_array_scope_begin() == 1, "oversized raw scope begins");
    int allocated = 1;
    for (int64_t i = 0; i < oversized_blocks && allocated; i++) {
        int64_t* block = (int64_t*)rt_alloc((int64_t)sizeof(int64_t));
        if (!block) {
            allocated = 0;
        } else {
            block[0] = i;
        }
    }
    check(allocated, "oversized scope allocates 3.2M raw blocks");
    check(rt_transient_array_scope_end() == 1, "oversized raw scope ends and reclaims");

    int small_ok = 1;
    clock_t start = clock();
    for (int i = 0; i < 200 && small_ok; i++) {
        if (!rt_transient_array_scope_begin()) {
            small_ok = 0;
            break;
        }
        int64_t* block = (int64_t*)rt_alloc((int64_t)sizeof(int64_t));
        if (!block) {
            small_ok = 0;
        } else {
            block[0] = i;
        }
        if (!rt_transient_array_scope_end()) small_ok = 0;
    }
    clock_t finish = clock();
    check(small_ok, "200 one-block scopes run after the oversized scope");
    double seconds = (start == (clock_t)-1 || finish == (clock_t)-1)
        ? 1e9 : (double)(finish - start) / (double)CLOCKS_PER_SEC;
    check(seconds < 0.5,
          "one-block scope ends do not rescan the oversized raw table");

    check(rt_transient_array_scope_begin() == 1, "post-release raw scope begins");
    int64_t* kept = (int64_t*)rt_alloc((int64_t)sizeof(int64_t));
    check(kept != NULL, "post-release raw block allocates");
    if (kept != NULL) kept[0] = 0x7AB1E;
    check(rt_transient_array_scope_pause() == 1, "post-release raw scope pauses");
    check(kept != NULL && rt_transient_heap_promote((int64_t)((uintptr_t)kept | 1)) == 1,
          "regrown raw table still classifies and promotes a scope-born block");
    check(rt_transient_array_scope_end() == 1, "post-release raw scope ends");
    check(kept != NULL && kept[0] == 0x7AB1E, "promoted block survives the regrown scope end");
    if (kept != NULL) rt_free(kept);
}

/* A raw aggregate field that holds a text's UNTAGGED data pointer (what
 * rt_interp_cstr returns, and what Stage-2-compiled code stores for a text
 * read out of an array) must keep the owning transient string alive across
 * promotion. Before the fix the word classified as "not heap", promotion
 * skipped it, and scope end freed the string under a live AST.
 * doc/08_tracking/bug/transient_promote_misses_raw_text_data_pointer_2026-10-25.md */
static void check_raw_text_data_pointer_promotes(void) {
    check(rt_transient_array_scope_begin() == 1, "raw-text scope begins");
    const char* name = "print";
    int64_t text = rt_string_new((const uint8_t*)name, strlen(name));
    int64_t* holder = (int64_t*)rt_alloc((int64_t)(2 * sizeof(int64_t)));
    int64_t* other = (int64_t*)rt_alloc((int64_t)(4 * sizeof(int64_t)));
    check(text != 0 && holder != NULL && other != NULL, "raw-text graph allocates");
    if (holder == NULL || other == NULL || text == 0) return;
    memset(other, 0, 4 * sizeof(int64_t));
    holder[0] = (int64_t)(uintptr_t)rt_interp_cstr(text);
    /* An aligned interior word that is not a string's data pointer must not
     * be classified as one (its w-16 is a raw block, never a string). This
     * only proves the walk tolerates it (no crash, promote still 1); it does
     * not observe whether `other` was promoted. */
    holder[1] = (int64_t)(uintptr_t)(other + 2);
    check((holder[0] & 7) == 0 && holder[0] != text, "data pointer is an untagged word");
    check(rt_transient_array_scope_pause() == 1, "raw-text scope pauses");
    check(rt_transient_heap_promote((int64_t)((uintptr_t)holder | 1)) == 1,
          "raw holder with an untagged text data pointer promotes");
    check(rt_transient_array_scope_end() == 1, "raw-text scope ends");
    check(rt_heap_ref_registered_c(text) == 1, "text reached only by its data pointer survives");
    check(memcmp((const char*)(uintptr_t)holder[0], name, strlen(name) + 1) == 0,
          "surviving text keeps its bytes");
    rt_free(holder);
}

/* The compiler's `Any`/`T` call-argument boxer (box_runtime_generic_argument_v1,
 * 50.mir/_MirLoweringExpr/expr_dispatch.spl) turns a raw text data pointer
 * back into its owner's handle with `(word - 16) | 1`, accepted only when
 * rt_string_data(candidate) answers the same word. This pins that contract:
 * the candidate IS the original handle, an ownerless or interior word is
 * refused without a dereference, and promoting the candidate keeps the string
 * the caller still points at. Promoting a copy (the old boundary) did not.
 * doc/08_tracking/bug/stage3_selfbuild_raw_text_strict_extern_2026-11-18.md */
static int64_t generic_argument_owner_candidate(int64_t word) {
    if (word <= 0x10010) return 0;
    int64_t candidate = (int64_t)(((uint64_t)word - 16u) | 1u);
    return (int64_t)(uintptr_t)rt_string_data(candidate) == word ? candidate : 0;
}

static void check_generic_argument_owner_identity(void) {
    static const char literal[] = "an ownerless literal that is long enough";
    check(rt_transient_array_scope_begin() == 1, "owner-identity scope begins");
    const char* name = "/some/long/path/file_name_that_is_rather_long.spl";
    int64_t text = rt_string_new((const uint8_t*)name, strlen(name));
    int64_t copied = rt_string_new((const uint8_t*)name, strlen(name));
    int64_t word = (int64_t)(uintptr_t)rt_interp_cstr(text);
    check(generic_argument_owner_candidate(word) == text,
          "data pointer resolves to its owning handle");
    check(generic_argument_owner_candidate(word + 8) == 0,
          "interior text word has no owner candidate");
    check(generic_argument_owner_candidate((int64_t)(uintptr_t)literal) == 0,
          "ownerless literal has no owner candidate");
    check(generic_argument_owner_candidate(0) == 0 && generic_argument_owner_candidate(3) == 0,
          "nil-like words have no owner candidate");
    check(rt_transient_array_scope_pause() == 1, "owner-identity scope pauses");
    check(rt_transient_heap_promote(generic_argument_owner_candidate(word)) == 1,
          "owner candidate promotes");
    int64_t boundary_copy = rt_string_new((const uint8_t*)(uintptr_t)
        rt_interp_cstr(copied), strlen(name));
    check(rt_transient_heap_promote(boundary_copy) == 1, "boundary copy promotes (old lowering)");
    check(rt_transient_array_scope_end() == 1, "owner-identity scope ends");
    check(rt_heap_ref_registered_c(text) == 1, "text promoted through its data pointer survives");
    check(memcmp((const char*)(uintptr_t)word, name, strlen(name) + 1) == 0,
          "caller's data pointer still reads the text");
    check(rt_heap_ref_registered_c(copied) == 0,
          "text whose boundary copy was promoted is freed (the defect)");
}

/* rt_free / rt_realloc on the header of a text. Its registry entry must go
 * too: the scope end would free the text a second time, and a raw block that
 * gets the address would be taken for the text. "--freed-text-only" runs this
 * alone, for the address sanitizer (it delays the reuse of an address, unless
 * ASAN_OPTIONS=quarantine_size_mb=0:thread_local_quarantine_size_kb=0). */
static int64_t* text_header(int64_t text) { return (int64_t*)((uintptr_t)text & ~(uintptr_t)7); }

static void check_text_freed_by_rt_free(int needs_reuse) {
    enum { SIZE = 2048 };
    char letters[SIZE];
    memset(letters, 'x', sizeof(letters));
    const uint64_t length = SIZE - 17; /* 16 bytes header, 1 end byte */
    const int64_t base = rt_heap_registry_count();

    check(rt_transient_array_scope_begin() == 1, "freed-text scope begins");
    rt_free(text_header(rt_string_new((const uint8_t*)letters, length)));
    check(rt_heap_registry_count() == base, "rt_free removes the entry of a scope-born text");
    int64_t* moved = (int64_t*)rt_realloc(
        text_header(rt_string_new((const uint8_t*)letters, length)), 4 * SIZE);
    check(rt_heap_registry_count() == base, "rt_realloc removes the entry of a scope-born text");
    check(rt_transient_array_scope_end() == 1, "freed-text scope ends");
    check(moved != NULL && ((const char*)moved)[16] == 'x', "the moved bytes are not freed by the scope end");
    rt_free(moved);

    int64_t text = rt_string_new((const uint8_t*)letters, length);
    int64_t* freed = text_header(text);
    int64_t header = freed[0];
    rt_free(freed);
    int64_t* blocks[256];
    int count = 0;
    do {
        blocks[count] = (int64_t*)rt_alloc(SIZE);
    } while (blocks[count++] != freed && count < 256);
    int64_t* raw = blocks[count - 1];
    if (raw == freed) {
        memset(raw, 0, SIZE);
        raw[0] = header;           /* looks like the header of a text */
        raw[1] = (int64_t)1 << 40; /* of a terabyte */
        check(rt_string_len((int64_t)((uintptr_t)raw | 1)) < SIZE, "a raw block at the address is no text");
        check(rt_string_free((int64_t)((uintptr_t)raw | 1)) == 0, "a raw block at the address is not freed as a text");
        check(rt_heap_registry_count() == base, "the address has no entry");
    } else {
        skip(needs_reuse, "raw block at the address of a freed text (3 checks): the address did not come back");
    }
    while (count > 0) rt_free(blocks[--count]);
}

/* The count row goes with the text, and a text somebody else holds stays. */
static void check_counted_text_freed_by_rt_free(int needs_reuse) {
    enum { SIZE = 2048 };
    char letters[SIZE];
    memset(letters, 'y', sizeof(letters));
    const uint64_t length = SIZE - 17;
    const int64_t base = rt_heap_registry_count();

    int64_t first = rt_string_new((const uint8_t*)letters, length);
    check(rt_rc_share(first) == 1, "a text is counted");
    rt_free(text_header(first));
    check(rt_heap_registry_count() == base, "rt_free frees a text with one count");

    check(rt_transient_array_scope_begin() == 1, "counted-text scope begins");
    int64_t texts[256];
    int count = 0;
    do {
        texts[count] = rt_string_new((const uint8_t*)letters, length);
    } while (texts[count++] != first && count < 256);
    int64_t again = texts[count - 1];
    if (again == first) {
        check(rt_rc_count(again) == -1, "a text at the address has no count");
        check(rt_rc_share(again) == 1, "a text at the address is counted");
    }
    check(rt_transient_array_scope_end() == 1, "counted-text scope ends");
    if (again == first) {
        check(rt_heap_registry_count() == base + 1, "the scope end keeps the counted text");
        if (rt_heap_registry_count() == base + 1) rt_string_free(again);
    } else {
        skip(needs_reuse, "counted text at the address of a freed text (3 checks): the address did not come back");
    }

    int64_t held = rt_string_new((const uint8_t*)letters, length);
    check(rt_rc_share(held) == 1 && rt_rc_retain(held) == 1, "a text has two counts");
    check(rt_realloc(text_header(held), 4 * SIZE) == NULL, "rt_realloc refuses a counted text");
    check(rt_rc_count(held) == 2, "a refused rt_realloc keeps both counts");
    rt_free(text_header(held));
    check(rt_rc_count(held) == 1 && rt_string_len(held) == (int64_t)length, "rt_free drops one of two counts");
    rt_free(text_header(held));
    check(rt_heap_registry_count() == base, "rt_free frees the text with the last count");

    static const uint8_t literal[] = "a literal of the program";
    int64_t cached[2] = {rt_string_new((const uint8_t*)"z", 1), rt_string_new_literal(literal, sizeof(literal) - 1)};
    const int64_t with_cached = rt_heap_registry_count();
    for (int i = 0; i < 2; i++) {
        check(rt_realloc(text_header(cached[i]), 4 * SIZE) == NULL, "rt_realloc refuses a cached text");
        rt_free(text_header(cached[i]));
    }
    check(rt_heap_registry_count() == with_cached, "rt_free refuses a cached text");
    check(rt_string_len(rt_string_new((const uint8_t*)"z", 1)) == 1, "the short text stays readable");
    check(rt_string_len(rt_string_new_literal(literal, sizeof(literal) - 1)) == (int64_t)sizeof(literal) - 1,
          "the literal stays readable");
}

static void report_skipped(void) {
    if (skipped) printf("SELFCHECK SKIPPED (%d)\n", skipped);
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--freed-text-only") == 0) {
        check_text_freed_by_rt_free(1);
        check_counted_text_freed_by_rt_free(1);
        printf("SELFCHECK %s (%d failures)\n", failures ? "FAILED" : "PASSED", failures);
        return failures ? 1 : 0;
    }
    if (argc == 2 && strcmp(argv[1], "--retained-text-array-only") == 0) {
        check_retained_text_array();
        printf("SELFCHECK %s (%d failures)\n", failures ? "FAILED" : "PASSED", failures);
        return failures ? 1 : 0;
    }
    check_text_freed_by_rt_free(0);
    check_counted_text_freed_by_rt_free(0);
    const int64_t baseline = rt_heap_registry_count();

    check(rt_transient_array_scope_begin() == 1, "unpromoted scope begins");
    Graph reclaimed = make_graph(700001);
    check(reclaimed.outer && reclaimed.inner && reclaimed.dict && reclaimed.enum_value &&
              reclaimed.closure && reclaimed.float_value,
          "unpromoted graph allocates");
    check(rt_heap_registry_count() == baseline + 6, "all unpromoted graph nodes register");
    check(rt_transient_array_scope_end() == 1, "unpromoted scope ends");
    check(rt_heap_registry_count() == baseline, "unpromoted graph is reclaimed and unregistered");

    check(rt_transient_array_scope_begin() == 1, "promoted scope begins");
    Graph kept = make_graph(700002);
    int64_t* carrier_child = (int64_t*)rt_alloc((int64_t)sizeof(int64_t));
    int64_t* carrier_root = (int64_t*)rt_alloc((int64_t)sizeof(int64_t));
    check(carrier_child && carrier_root, "raw aggregate carriers allocate");
    carrier_child[0] = (int64_t)(uintptr_t)kept.inner;
    carrier_root[0] = (int64_t)(uintptr_t)kept.outer;
    rt_array_push(kept.outer, (int64_t)(uintptr_t)carrier_child);
    check(rt_transient_array_scope_pause() == 1, "scope pauses before promotion");
    int carriers_promoted =
        rt_transient_heap_promote((int64_t)((uintptr_t)carrier_root | 1));
    check(carriers_promoted == 1,
          "tagged raw root promotes through collection and raw aggregate edges");
    check(rt_transient_heap_promote(kept.dict) == 1,
          "a second promotion of the retained graph succeeds");
    check(rt_transient_array_scope_end() == 1, "promoted scope ends");
    if (carriers_promoted) {
        rt_free(carrier_root);
        rt_free(carrier_child);
    }
    check(rt_heap_registry_count() == baseline + 6, "promoted graph registry count is bounded");
    check(rt_array_len(kept.outer) == 2, "promoted array survives");
    check(rt_dict_get(kept.dict, kept.enum_value) == kept.closure,
          "promoted dict key and value survive");
    check(rt_enum_payload(kept.enum_value) == kept.float_value,
          "promoted enum payload survives");
    check(rt_closure_get_capture(kept.closure, 0) == (int64_t)(uintptr_t)kept.inner,
          "promoted closure capture survives");
    check(rt_array_get(kept.inner, 0) == kept.float_value &&
              rt_value_as_float(kept.float_value) == 0.125,
          "promoted nested array and boxed float survive");

    check(rt_transient_array_scope_begin() == 1, "follow-up scope begins");
    check(rt_array_new(1) != NULL, "follow-up scoped allocation succeeds");
    check(rt_transient_array_scope_end() == 1, "follow-up scope ends");
    check(rt_heap_registry_count() == baseline + 6,
          "later reclamation leaves the promoted registry bound unchanged");

    /* CONTRACT (ast_arena_reset_inside_transient_scope_2026-08-01): an object
     * born inside a scope and NOT promoted is DEAD after scope end -- and the
     * death is SILENT, not a crash. A caller that parks process-lifetime state
     * (e.g. the flat-AST arena globals stmt_tag, expr_tag, decl_tag) in a
     * scope gets an
     * array that reports no length forever, drops every push, and no-ops every
     * clear. That is what produced the Stage 4 `[stmt_get_tag] OOB ...
     * arena_len=0` flood: ast_reset() reallocated arena state while a transient
     * parse scope was still active, and scope end then freed it. This case pins
     * the behaviour so the hazard stays visible to anyone adding a new
     * rt_transient_array_scope_begin() call site. The CONTROL array allocated
     * outside the scope must stay healthy, so this cannot pass vacuously. */
    SplArray* outside_control = rt_array_new(0);
    check(rt_array_push(outside_control, 41) == 1 &&
              rt_array_push(outside_control, 42) == 1 &&
              rt_array_len(outside_control) == 2,
          "scope-death CONTROL array (allocated outside) is healthy");
    check(rt_transient_array_scope_begin() == 1, "scope-death scope begins");
    SplArray* born_in_scope = rt_array_new(0);
    check(born_in_scope != NULL && rt_array_push(born_in_scope, 7) == 1 &&
              rt_array_len(born_in_scope) == 1,
          "array born inside the scope is healthy WHILE the scope is open");
    check(rt_transient_array_scope_end() == 1, "scope-death scope ends");
    check(rt_array_len(born_in_scope) <= 0,
          "unpromoted scope-born array reports no length after scope end");
    check(rt_array_push(born_in_scope, 8) == 0,
          "push into an unpromoted scope-born array is SILENTLY dropped");
    check(rt_array_len(born_in_scope) <= 0,
          "an unpromoted scope-born array can never grow again");
    check(rt_array_clear(born_in_scope) == 0,
          "clear on an unpromoted scope-born array is a SILENT no-op");
    check(rt_array_len(outside_control) == 2 && rt_array_get(outside_control, 1) == 42,
          "scope-death CONTROL array is unaffected by the scope");

    /* CONTRACT: a raw rt_alloc block born in a scope and left unpromoted is
     * reclaimed at scope end. Under SIMPLE_MEM_GUARD_RATE that block can be a
     * SAMPLED GUARD SLOT -- a page-aligned mmap mapping, not a libc heap chunk
     * -- so reclamation must route it through the guard's own free path and
     * never through free(). Handing an mmap slot to free() is undefined
     * behaviour and aborts under glibc. Without this case the guard-slot branch
     * of transient raw reclamation is never entered, so it would ship
     * unverified. The CONTROL block is promoted and read back after scope end,
     * so a broken rt_alloc cannot let this pass vacuously. Run this file with
     * SIMPLE_MEM_GUARD_RATE=1 to exercise the sampled path. */
    check(rt_transient_array_scope_begin() == 1, "raw-reclaim scope begins");
    int64_t* raw_dropped = (int64_t*)rt_alloc((int64_t)sizeof(int64_t) * 4);
    int64_t* raw_control = (int64_t*)rt_alloc((int64_t)sizeof(int64_t) * 4);
    check(raw_dropped != NULL && raw_control != NULL,
          "scope-born raw blocks allocate");
    raw_dropped[0] = 0x5AFE;
    check(raw_dropped[0] == 0x5AFE, "unpromoted scope-born raw block is writable");
    check(rt_transient_array_scope_pause() == 1, "raw-reclaim scope pauses");
    check(rt_transient_heap_promote((int64_t)((uintptr_t)raw_control | 1)) == 1,
          "raw CONTROL block promotes");
    raw_control[0] = 0x600D;
    check(rt_transient_array_scope_end() == 1,
          "scope end reclaims the unpromoted raw block without aborting");
    check(raw_control[0] == 0x600D,
          "promoted raw CONTROL block survives reclamation of its sibling");
    rt_free(raw_control);

    /* OWNER-MODE REGRESSION: runtime_memory owns the bytes while
     * runtime_native owns the canonical raw registry. Scope end must reclaim
     * and clear that registry so an unpromoted raw allocation cannot poison
     * the next scope's begin check. */
    check(rt_transient_array_scope_begin() == 1,
          "follow-up raw scope begins after owner-mode reclamation");
    int64_t* raw_follow_up = (int64_t*)rt_alloc((int64_t)sizeof(int64_t));
    check(raw_follow_up != NULL, "follow-up scope raw allocation succeeds");
    if (raw_follow_up != NULL) raw_follow_up[0] = 0x51C0;
    check(rt_transient_array_scope_end() == 1,
          "follow-up raw scope ends and reclaims its allocation");

    int64_t string_base = rt_heap_registry_count();
    check(rt_transient_array_scope_begin() == 1, "direct-string scope begins");
    int64_t direct_string = rt_string_new(
        (const uint8_t*)"transient-direct-string", 23);
    check(rt_heap_registry_count() == string_base + 1,
          "ordinary pre-pause string registers in the scope");
    check(rt_transient_array_scope_end() == 1, "direct-string scope ends");
    check(rt_heap_registry_count() == string_base,
          "unpromoted ordinary string is reclaimed");

    check(rt_transient_array_scope_begin() == 1, "aliased-string scope begins");
    int64_t aliased = rt_string_new((const uint8_t*)"aliased-transient", 17);
    SplArray* alias_a = rt_array_new(1);
    SplArray* alias_b = rt_array_new(1);
    rt_array_push(alias_a, aliased);
    rt_array_push(alias_b, aliased);
    check(rt_heap_registry_count() == string_base + 3,
          "one string alias and two owners register once each");
    check(rt_transient_array_scope_end() == 1, "aliased-string scope ends");
    check(rt_heap_registry_count() == string_base,
          "aliased string graph is reclaimed exactly once");

    check(rt_transient_array_scope_begin() == 1, "direct promoted-string scope begins");
    int64_t direct_promoted = rt_string_new((const uint8_t*)"direct-promoted", 15);
    check(rt_transient_array_scope_pause() == 1 &&
              rt_transient_heap_promote(direct_promoted) == 1,
          "a direct string root promotes");
    check(rt_transient_array_scope_end() == 1 && rt_string_len(direct_promoted) == 15,
          "direct promoted string survives");
    check(rt_string_free(direct_promoted) == 1,
          "direct promoted string remains explicitly reclaimable");

    int64_t graph_base = rt_heap_registry_count();
    check(rt_transient_array_scope_begin() == 1, "promoted-string graph scope begins");
    int64_t promoted_text = rt_string_new((const uint8_t*)"promoted-text-value", 19);
    (void)rt_string_new((const uint8_t*)"unreachable-sibling", 19);
    SplArray* promoted_root = rt_array_new(3);
    int64_t promoted_dict = rt_dict_new(0);
    int64_t promoted_enum = rt_enum_new(700003, 1, promoted_text);
    int64_t promoted_closure = rt_closure_new(1, 1);
    rt_closure_set_capture(promoted_closure, 0, promoted_text);
    rt_array_push(promoted_root, promoted_text);
    rt_array_push(promoted_root, promoted_dict);
    rt_array_push(promoted_root, promoted_closure);
    rt_dict_set(promoted_dict, promoted_text, promoted_enum);
    rt_dict_set(promoted_dict, promoted_enum, (int64_t)(uintptr_t)promoted_root);
    check(rt_transient_array_scope_pause() == 1, "promoted-string graph pauses");
    check(rt_transient_heap_promote((int64_t)(uintptr_t)promoted_root) == 1,
          "promotion walks string aliases, dict keys, enum payloads, and cycle");
    check(rt_transient_array_scope_end() == 1, "promoted-string graph scope ends");
    check(rt_string_len(promoted_text) == 19 &&
              rt_dict_get(promoted_dict, promoted_text) == promoted_enum &&
              rt_enum_payload(promoted_enum) == promoted_text &&
              rt_closure_get_capture(promoted_closure, 0) == promoted_text,
          "promoted string graph survives scope end");
    check(rt_heap_registry_count() == graph_base + 5,
          "unreachable sibling string is reclaimed while five graph nodes survive");

    static const uint8_t scoped_literal[] = "scope-shared-literal";
    int64_t shared_base = rt_heap_registry_count();
    check(rt_transient_array_scope_begin() == 1, "shared-string scope begins");
    int64_t shared_short = rt_string_new((const uint8_t*)"q", 1);
    int64_t shared_literal = rt_string_new_literal(
        scoped_literal, sizeof(scoped_literal) - 1);
    check(rt_transient_array_scope_end() == 1, "shared-string scope ends");
    check(rt_string_len(shared_short) == 1 &&
              rt_string_len(shared_literal) == (int64_t)sizeof(scoped_literal) - 1,
          "shared cache and literal-intern strings survive first creation in a scope");
    check(rt_string_new((const uint8_t*)"q", 1) == shared_short &&
              rt_string_new_literal(scoped_literal, sizeof(scoped_literal) - 1) == shared_literal,
          "shared cache and literal intern preserve pointer identity");
    check(rt_string_new_literal((const uint8_t*)"q", 1) == shared_short &&
              rt_string_free(shared_short) == 0,
          "one-byte literal reuses the ordinary short cache and refuses free");
    check(rt_heap_registry_count() == shared_base + 2,
          "shared strings remain registered without transient duplicates");

    int64_t paused_base = rt_heap_registry_count();
    check(rt_transient_array_scope_begin() == 1 &&
              rt_transient_array_scope_pause() == 1,
          "post-pause string scope begins and pauses");
    int64_t post_pause = rt_string_new((const uint8_t*)"post-pause-persistent", 21);
    check(rt_transient_array_scope_end() == 1, "post-pause string scope ends");
    check(rt_heap_registry_count() == paused_base + 1 && rt_string_len(post_pause) == 21,
          "ordinary post-pause string remains persistent by current scope contract");
    check(rt_string_free(post_pause) == 1 && rt_heap_registry_count() == paused_base,
          "post-pause test string remains explicitly reclaimable");

    int64_t repeated_base = rt_heap_registry_count();
    int repeated_ok = 1;
    for (int round = 0; round < 128; round++) {
        if (!rt_transient_array_scope_begin()) repeated_ok = 0;
        for (int item = 0; item < 256; item++) {
            char dynamic[48];
            int len = snprintf(dynamic, sizeof(dynamic),
                "scope-%d-transient-string-%d", round, item);
            if (rt_string_new((const uint8_t*)dynamic, (uint64_t)len) == 3) repeated_ok = 0;
        }
        if (!rt_transient_array_scope_end()) repeated_ok = 0;
        if (rt_heap_registry_count() != repeated_base) repeated_ok = 0;
    }
    check(repeated_ok, "repeated string scopes return the registry to a fixed bound");

    enum { PERSISTENT_STRINGS = 100000, PERSISTENT_ARRAYS = 20000, TIMED_SCOPES = 1024 };
    clock_t before_strings = time_empty_scopes(TIMED_SCOPES);
    int64_t persistent_base = rt_heap_registry_count();
    char text[64];
    for (int i = 0; i < PERSISTENT_STRINGS; i++) {
        int len = snprintf(text, sizeof(text), "persistent-scope-cost-probe-%d", i);
        (void)rt_string_new((const uint8_t*)text, (uint64_t)len);
    }
    check(rt_heap_registry_count() == persistent_base + PERSISTENT_STRINGS,
          "persistent strings remain registered");
    clock_t after_strings = time_empty_scopes(TIMED_SCOPES);
    double before_seconds = (double)before_strings / CLOCKS_PER_SEC;
    double after_seconds = (double)after_strings / CLOCKS_PER_SEC;
    check(before_strings != (clock_t)-1 && after_strings != (clock_t)-1 &&
              after_seconds <= before_seconds * 20.0 + 0.10,
          "scope-end cost stays bounded after 100000 persistent strings");

    int64_t array_base = rt_heap_registry_count();
    int arrays_ok = 1;
    for (int i = 0; i < PERSISTENT_ARRAYS; i++) {
        if (rt_array_new(0) == NULL) arrays_ok = 0;
    }
    check(arrays_ok, "persistent arrays allocate");
    check(rt_heap_registry_count() == array_base + PERSISTENT_ARRAYS,
          "persistent arrays remain registered");
    clock_t after_arrays = time_empty_scopes(TIMED_SCOPES);
    double after_array_seconds = (double)after_arrays / CLOCKS_PER_SEC;
    check(after_arrays != (clock_t)-1 &&
              after_array_seconds <= after_seconds * 20.0 + 0.10,
          "scope-end cost stays bounded after 20000 persistent arrays");

    check_raw_table_release_after_oversized_scope();
    check_raw_text_data_pointer_promotes();
    check_generic_argument_owner_identity();

    report_skipped();
    printf("%s (%d failure%s)\n", failures ? "SELFCHECK FAILED" : "SELFCHECK PASSED",
           failures, failures == 1 ? "" : "s");
    return failures ? 1 : 0;
}
