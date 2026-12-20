/* Selfcheck for per-block pointer maps (src/runtime/rt_ptrmap.h) in the core-C
 * lane: runtime_native.c owns the transient graph walk, runtime_memory.c owns
 * the raw allocations (SIMPLE_RUNTIME_MEMORY_OWNER=1).
 *
 * Bug: doc/08_tracking/bug/mir_unit_per_module_cost_scales_with_closure_2026-11-28.md
 * (round 4).  A struct built by the pure-Simple LLVM lane is a bare rt_alloc
 * block.  An i64 field whose bits equal the start of a live block was walked
 * as a reference by rt_transient_heap_promote / rt_transient_heap_adopt.
 *
 * Verifies, for promote and for adopt:
 * 1) enforce: a declared-scalar word equal to a live scope-owned block start
 *    (untagged and |1-tagged) is NOT followed; the block is reclaimed at scope
 *    end.  A real reference in a pointer slot IS followed.
 * 2) enforce: an unmapped block with the same bits is walked conservatively.
 * 3) off (the default) and census: a mapped block is walked conservatively;
 *    census counts the aliasing scalar word.
 * 4) the map moves to the persistent registry on promotion and is honoured
 *    when the block is reached again in a later scope.
 * 5) rt_realloc and rt_free drop the map; ineligible blocks are unmapped.
 *
 * Build and run: sh src/runtime/test/check_rt_ptrmap.shs
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../runtime.h"
#include "../rt_ptrmap.h"

extern void* rt_realloc(void* ptr, int64_t size);
extern void rt_free(void* ptr);
extern int64_t rt_transient_raw_words(
    int64_t value, const uintptr_t** words, uintptr_t* canonical_ptr);
extern int64_t spl_transient_raw_words_ptrmap_v1(
    int64_t value, const uintptr_t** words, uintptr_t* canonical_ptr,
    uint64_t* ptrmap);
extern int32_t spl_transient_ptrmap_mode_v1(int32_t mode);
extern void spl_transient_ptrmap_census_v1(uint64_t* blocks, uint64_t* hits, int32_t reset);

static int failures = 0;

static void check(int condition, const char* message) {
    if (condition) {
        printf("  ok   %s\n", message);
    } else {
        printf("  FAIL %s\n", message);
        failures++;
    }
}

static int block_live(const void* ptr) {
    return rt_transient_raw_words((int64_t)(uintptr_t)ptr, NULL, NULL) >= 0;
}

static uint64_t block_map(const void* ptr, int64_t* words_out) {
    uint64_t map = 0;
    int64_t words = spl_transient_raw_words_ptrmap_v1((int64_t)(uintptr_t)ptr, NULL, NULL, &map);
    if (words_out) *words_out = words;
    return map;
}

/* Root {word0: i64 == victim start, word1: i64 == victim start | 1,
 * word2: reference to child}.  Returns bit 0 = victim still registered after
 * scope end, bit 1 = child still registered. */
static int run_aliasing_root(int mapped, int adopt) {
    uint32_t session = 0;
    if (adopt) {
        session = rt_session_heap_begin();
        if (!session) return -1;
    }
    if (rt_transient_array_scope_begin() != 1) return -1;
    int64_t* victim = (int64_t*)rt_alloc(16);
    int64_t* child = (int64_t*)rt_alloc(16);
    int64_t* root = mapped
        ? (int64_t*)rt_alloc_ptrmap(24, 0x4) /* only word 2 holds a reference */
        : (int64_t*)rt_alloc(24);
    if (!victim || !child || !root) return -1;
    root[0] = (int64_t)(uintptr_t)victim;
    root[1] = (int64_t)((uintptr_t)victim | 1u);
    root[2] = (int64_t)(uintptr_t)child;
    if (rt_transient_array_scope_pause() != 1) return -1;
    int8_t walked = adopt
        ? rt_transient_heap_adopt((int64_t)(uintptr_t)root)
        : rt_transient_heap_promote((int64_t)(uintptr_t)root);
    if (walked != 1) return -1;
    if (rt_transient_array_scope_end() != 1) return -1;
    int result = (block_live(victim) ? 1 : 0) | (block_live(child) ? 2 : 0);
    if (!block_live(root)) result = -1;
    if (result >= 0) {
        if (result & 1) rt_free(victim);
        if (result & 2) rt_free(child);
        rt_free(root);
    }
    if (adopt && rt_session_heap_end(session) != 1) return -1;
    return result;
}

static void test_walk(int adopt) {
    const char* name = adopt ? "adopt" : "promote";
    char message[160];

    spl_transient_ptrmap_mode_v1(RT_PTRMAP_MODE_ENFORCE);
    snprintf(message, sizeof(message),
        "%s enforce: scalar words equal to a live block are not followed, the reference is", name);
    check(run_aliasing_root(1, adopt) == 2, message);
    snprintf(message, sizeof(message),
        "%s enforce: an unmapped block with the same bits is walked conservatively", name);
    check(run_aliasing_root(0, adopt) == 3, message);

    spl_transient_ptrmap_mode_v1(RT_PTRMAP_MODE_OFF);
    snprintf(message, sizeof(message),
        "%s off (default): a mapped block is walked conservatively", name);
    check(run_aliasing_root(1, adopt) == 3, message);

    spl_transient_ptrmap_mode_v1(RT_PTRMAP_MODE_CENSUS);
    spl_transient_ptrmap_census_v1(NULL, NULL, 1);
    snprintf(message, sizeof(message),
        "%s census: a mapped block is walked conservatively", name);
    check(run_aliasing_root(1, adopt) == 3, message);
    uint64_t blocks = 0;
    uint64_t hits = 0;
    spl_transient_ptrmap_census_v1(&blocks, &hits, 1);
    snprintf(message, sizeof(message),
        "%s census: both aliasing scalar words are counted", name);
    check(blocks >= 1 && hits >= 2, message);
    spl_transient_ptrmap_mode_v1(RT_PTRMAP_MODE_OFF);
}

/* An array handle kept in a field declared i64 is a real reference that
 * enforcement would stop following: census must report it, and (walking
 * conservatively) must still promote the array. */
static void test_census_heap_object(void) {
    spl_transient_ptrmap_mode_v1(RT_PTRMAP_MODE_CENSUS);
    spl_transient_ptrmap_census_v1(NULL, NULL, 1);
    check(rt_transient_array_scope_begin() == 1, "heap-object census scope begins");
    SplArray* handle = rt_array_new(1);
    int64_t* root = (int64_t*)rt_alloc_ptrmap(16, 0x2);
    root[0] = (int64_t)(uintptr_t)handle;
    check(rt_transient_array_scope_pause() == 1, "heap-object census scope pauses");
    check(rt_transient_heap_promote((int64_t)(uintptr_t)root) == 1, "census root promotes");
    check(rt_transient_array_scope_end() == 1, "heap-object census scope ends");
    uint64_t blocks = 0;
    uint64_t hits = 0;
    spl_transient_ptrmap_census_v1(&blocks, &hits, 1);
    check(blocks >= 1 && hits >= 1,
          "census reports a heap object held in a declared-scalar word");
    check(rt_array_push(handle, 7 << 3) == 1 && rt_array_len(handle) == 1,
          "census walks conservatively: the array was promoted and is usable");
    rt_array_free(handle);
    rt_free(root);
    spl_transient_ptrmap_mode_v1(RT_PTRMAP_MODE_OFF);
}

static void test_map_lifetime(void) {
    int64_t words = 0;
    spl_transient_ptrmap_mode_v1(RT_PTRMAP_MODE_ENFORCE);

    check(rt_transient_array_scope_begin() == 1, "scope 1 begins");
    int64_t* root = (int64_t*)rt_alloc_ptrmap(24, 0x4);
    check(root != NULL && block_map(root, &words) == 0x4 && words == 3,
          "a scope-owned mapped block reports its map");
    check(rt_transient_array_scope_pause() == 1, "scope 1 pauses");
    check(rt_transient_heap_promote((int64_t)(uintptr_t)root) == 1, "mapped root promotes");
    check(rt_transient_array_scope_end() == 1, "scope 1 ends");
    check(block_map(root, &words) == 0x4 && words == 3,
          "the map moves to the persistent registry on promotion");

    check(rt_transient_array_scope_begin() == 1, "scope 2 begins");
    int64_t* victim = (int64_t*)rt_alloc(8);
    int64_t* child = (int64_t*)rt_alloc(8);
    root[0] = (int64_t)(uintptr_t)victim;
    root[1] = (int64_t)((uintptr_t)victim | 1u);
    root[2] = (int64_t)(uintptr_t)child;
    check(rt_transient_array_scope_pause() == 1, "scope 2 pauses");
    check(rt_transient_heap_promote((int64_t)(uintptr_t)root) == 1,
          "persistent mapped root promotes again");
    check(rt_transient_array_scope_end() == 1, "scope 2 ends");
    check(!block_live(victim), "scalar words of a persistent mapped block are not followed");
    check(block_live(child), "the reference of a persistent mapped block is followed");

    /* Growing a mapped block while its scope owns it: words copied, map dropped. */
    check(rt_transient_array_scope_begin() == 1, "realloc scope begins");
    int64_t* scoped = (int64_t*)rt_alloc_ptrmap(16, 0x2);
    scoped[0] = 0x1111;
    scoped[1] = 0x2222;
    int64_t* scoped_grown = (int64_t*)rt_realloc(scoped, 64);
    check(scoped_grown != NULL && block_map(scoped_grown, &words) == RT_PTRMAP_ALL && words == 8,
          "in-scope rt_realloc of a mapped block registers the result unmapped");
    check(scoped_grown != NULL && scoped_grown[0] == 0x1111 && scoped_grown[1] == 0x2222 &&
              scoped_grown[2] == 0,
          "in-scope rt_realloc copies the block words and zero-fills the growth");
    check(rt_transient_array_scope_end() == 1, "realloc scope ends");
    check(!block_live(scoped_grown), "the unpromoted resized block is reclaimed at scope end");

    int64_t* grown = (int64_t*)rt_realloc(root, 32);
    check(grown != NULL && block_map(grown, &words) == RT_PTRMAP_ALL && words == 4,
          "rt_realloc registers the resized block unmapped");
    check(grown != NULL && grown[2] == (int64_t)(uintptr_t)child,
          "rt_realloc of a mapped block copies its words");
    rt_free(grown);
    check(!block_live(grown), "rt_free removes the registry entry");
    int64_t* mapped = (int64_t*)rt_alloc_ptrmap(32, 0);
    check(mapped != NULL && block_map(mapped, &words) == 0 && words == 4,
          "an all-scalar block reports an empty map");
    rt_free(mapped);
    int64_t* reused = (int64_t*)rt_alloc(32);
    check(reused != NULL && block_map(reused, &words) == RT_PTRMAP_ALL && words == 4,
          "a plain allocation after the free of a mapped block is unmapped");
    rt_free(reused);
    rt_free(child);

    static const struct { int64_t size; int64_t map; int64_t words; uint64_t expected; } cases[] = {
        {240, 0, 30, 0},               /* 30 words: the largest mapped block */
        {248, 0, 31, RT_PTRMAP_ALL},   /* 31 words: conservative */
        {12, 0, 1, RT_PTRMAP_ALL},     /* not whole words */
        {16, 0x3, 2, RT_PTRMAP_ALL},   /* every word a reference */
        {16, -1, 2, RT_PTRMAP_ALL},    /* bits past the block are ignored */
    };
    int eligible_ok = 1;
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        void* block = rt_alloc_ptrmap(cases[i].size, cases[i].map);
        if (!block || block_map(block, &words) != cases[i].expected || words != cases[i].words) {
            printf("  case size=%lld map=%lld got words=%lld\n",
                (long long)cases[i].size, (long long)cases[i].map, (long long)words);
            eligible_ok = 0;
        }
        rt_free(block);
    }
    check(eligible_ok, "blocks that cannot carry a map are registered unmapped");
    check(rt_alloc_ptrmap(0, 0) == NULL, "a zero-size mapped allocation is refused like rt_alloc");

    spl_transient_ptrmap_mode_v1(RT_PTRMAP_MODE_OFF);
    void* off_block = rt_alloc_ptrmap(16, 0);
    check(off_block != NULL && block_map(off_block, &words) == RT_PTRMAP_ALL && words == 2,
          "with enforcement off the walk sees every word of a mapped block");
    rt_free(off_block);
}

int main(void) {
    printf("rt_ptrmap selfcheck\n");
    test_walk(0);
    test_walk(1);
    test_census_heap_object();
    test_map_lifetime();
    if (failures != 0) {
        printf("FAIL - %d check(s) failed\n", failures);
        return 1;
    }
    printf("PASS - pointer maps honoured by promote and adopt\n");
    return 0;
}
