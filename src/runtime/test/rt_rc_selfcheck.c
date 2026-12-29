/* Self-check for the object-graph refcount (BSM P4): rt_rc_share/retain/
 * release/count and rt_heap_graph_bytes in runtime_native.c.
 *
 * Build + run:
 *   clang -std=gnu11 -O1 -o /tmp/rtrc src/runtime/test/rt_rc_selfcheck.c \
 *      src/runtime/runtime_native.c -lm -lpthread && /tmp/rtrc
 * Perf/RSS lane: `rtrc leak <n>` / `rtrc release <n>` builds <n> rounds of a
 * 100k-object graph and either leaks it or rc-releases it.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../runtime.h"

extern int64_t rt_string_new(const uint8_t* bytes, uint64_t len);
extern int64_t rt_string_len(int64_t value);
extern int64_t rt_heap_registry_count(void);
extern int64_t rt_dict_new(int64_t cap_hint);
extern int8_t rt_dict_set(int64_t dict, int64_t key, int64_t value);
extern int64_t rt_rc_share_fresh_value(int64_t value);
extern int64_t rt_rc_retain_value(int64_t value);
extern int64_t rt_rc_release_value(int64_t value);
extern int64_t rt_raw_i64_to_string(int64_t value);

static int failures = 0;

static void check(int cond, const char* what) {
    printf("  %s %s\n", cond ? "ok  " : "FAIL", what);
    if (!cond) failures++;
}

static int64_t mkstr(const char* s) {
    return rt_string_new((const uint8_t*)s, (uint64_t)strlen(s));
}

static int64_t arr(void) { return (int64_t)(uintptr_t)rt_array_new(0); }
static void push(int64_t a, int64_t v) { rt_array_push((SplArray*)(uintptr_t)a, v); }

static void set_cycle_check(int on) {
#if defined(_WIN32)
    _putenv(on ? "SIMPLE_RC_CYCLE_CHECK=1" : "SIMPLE_RC_CYCLE_CHECK=");
#else
    if (on) setenv("SIMPLE_RC_CYCLE_CHECK", "1", 1); else unsetenv("SIMPLE_RC_CYCLE_CHECK");
#endif
}

static void set_raw_graph(int on) {
#if defined(_WIN32)
    _putenv(on ? "SIMPLE_RC_RAW_GRAPH=1" : "SIMPLE_RC_RAW_GRAPH=");
#else
    if (on) setenv("SIMPLE_RC_RAW_GRAPH", "1", 1); else unsetenv("SIMPLE_RC_RAW_GRAPH");
#endif
}

/* One array root holding n distinct strings: n + 1 registered objects. */
static int64_t build_graph(int n) {
    int64_t root = arr();
    char buf[32];
    for (int i = 0; i < n; i++) {
        snprintf(buf, sizeof(buf), "rc-node-%08d", i);
        push(root, mkstr(buf));
    }
    return root;
}

static int perf_lane(const char* mode, int rounds) {
    int release = strcmp(mode, "release") == 0;
    clock_t start = clock();
    for (int r = 0; r < rounds; r++) {
        int64_t g = build_graph(100000);
        if (release && (!rt_rc_share(g) || !rt_rc_release(g))) return 1;
    }
    double secs = (double)(clock() - start) / CLOCKS_PER_SEC;
    printf("rc perf lane mode=%s rounds=%d objects/round=100001 cpu=%.3fs registry=%lld\n",
           mode, rounds, secs, (long long)rt_heap_registry_count());
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 3) return perf_lane(argv[1], atoi(argv[2]));

    printf("(a) share/retain/release lifecycle\n");
    int64_t child = arr();                 /* rc-root child */
    push(child, mkstr("child-text"));
    check(rt_rc_share(child) == 1 && rt_rc_count(child) == 1, "child shared rc=1");
    int64_t root = arr();
    push(root, mkstr("owned-text"));
    push(root, child);
    check(rt_rc_retain(child) == 1 && rt_rc_count(child) == 2, "root's edge retains child rc=2");
    check(rt_rc_share(root) == 1 && rt_rc_count(root) == 1, "share -> 1");
    check(rt_rc_share(root) == 1 && rt_rc_count(root) == 1, "share idempotent on rc root");
    check(rt_rc_retain(root) == 1 && rt_rc_count(root) == 2, "retain -> 2");
    check(rt_rc_release(root) == 1 && rt_rc_count(root) == 1, "release -> 1");
    int64_t before = rt_heap_registry_count();
    check(rt_rc_release(root) == 1, "release -> 0");
    check(rt_heap_registry_count() == before - 2, "root + owned string left the registry");
    check(rt_rc_count(root) == -1, "freed root is no longer an rc root");
    check(rt_rc_count(child) == 1, "rc-root child only decremented");
    before = rt_heap_registry_count();
    check(rt_rc_release(child) == 1 && rt_heap_registry_count() == before - 2,
          "child release frees child + its string");

    printf("(b) release on non-rc\n");
    int64_t plain = arr();
    push(plain, mkstr("plain-text"));
    before = rt_heap_registry_count();
    check(rt_rc_release(plain) == 0 && rt_rc_retain(plain) == 0, "release/retain refuse non-rc");
    check(rt_rc_release(rt_value_int(7)) == 0 && rt_rc_count(rt_value_int(7)) == -1,
          "immediate int is not an rc root");
    check(rt_heap_registry_count() == before, "nothing freed");

    printf("(c) graph bytes\n");
    int64_t g = arr();                     /* cap 4 */
    push(g, mkstr("abcd"));
    push(g, mkstr("efghij"));
    int64_t g_rc = arr();
    push(g_rc, mkstr("never-counted"));
    rt_rc_share(g_rc);
    push(g, g_rc);
    /* RtCoreArray 32 + 4 slots * 8 = 64; RtCoreString 16 + 4 = 20; 16 + 6 = 22;
     * rc-root child contributes 0. */
    check(rt_heap_graph_bytes(g) == 64 + 20 + 22, "graph bytes = 106 (hand-computed)");
    check(rt_heap_graph_bytes(rt_value_int(1)) == -1, "invalid root -> -1");

    printf("(d) share inside an active transient scope\n");
    check(rt_transient_array_scope_begin() == 1, "scope begin");
    int64_t scoped = arr();
    int64_t scoped_text = mkstr("scoped-text-value");
    push(scoped, scoped_text);
    int64_t scoped_leak = arr();           /* not shared: scope end frees it */
    (void)scoped_leak;
    check(rt_rc_share(scoped) == 1, "share in scope");
    before = rt_heap_registry_count();
    check(rt_transient_array_scope_end() == 1, "scope end");
    check(rt_heap_registry_count() == before - 1, "scope end freed only the unshared array");
    check(rt_string_len(scoped_text) == 17, "shared graph's string survives scope end");
    before = rt_heap_registry_count();
    check(rt_rc_release(scoped) == 1 && rt_heap_registry_count() == before - 2,
          "release frees moved graph");

    printf("(e) SIMPLE_RC_CYCLE_CHECK\n");
    int64_t d = rt_dict_new(0);
    rt_dict_set(d, mkstr("self-key"), d);
    set_cycle_check(1);
    check(rt_rc_share(d) == 0 && rt_rc_count(d) == -1, "self-containing dict refused");
    int64_t dag = arr();
    int64_t leaf = arr();
    push(dag, leaf);
    push(dag, leaf);                       /* diamond, not a cycle */
    check(rt_rc_share(dag) == 1, "DAG with shared edge accepted");
    set_cycle_check(0);
    rt_rc_release(dag);

    printf("(f) 100k-object graph share + release\n");
    before = rt_heap_registry_count();
    int64_t big = build_graph(100000);
    clock_t t0 = clock();
    int shared = rt_rc_share(big);
    clock_t t1 = clock();
    int released = rt_rc_release(big);
    clock_t t2 = clock();
    check(shared && released && rt_heap_registry_count() == before, "100k graph fully freed");
    printf("  info share=%.3fms release=%.3fms (100001 objects)\n",
           1000.0 * (t1 - t0) / CLOCKS_PER_SEC, 1000.0 * (t2 - t1) / CLOCKS_PER_SEC);

    printf("(g) raw-struct owned children (SIMPLE_RC_RAW_GRAPH)\n");
    /* A MirModule-like graph: rc-root array -> persistent raw struct (rt_alloc
     * outside any scope) -> word 0 an array holding a string, word 1 a
     * scalar.  Before the raw walk the rc graph stopped at the raw pointer and
     * the array behind it leaked on release (mir_shard_staged_batch_rss_growth
     * "SIMPLE_BATCH_MIR_RECLAIM reclaims 14,672 bytes"). */
    {
        /* Mapped: word 0 a reference, word 1 a scalar (unmapped blocks are
         * not walked, see (h)). */
        int64_t* raw = (int64_t*)rt_alloc_ptrmap(2 * (int64_t)sizeof(int64_t), 1);
        int64_t inner = arr();                 /* 64 */
        push(inner, mkstr("raw-held"));       /* 16 + 8 = 24 */
        raw[0] = inner;
        raw[1] = rt_value_int(5);
        int64_t holder = arr();                /* 64 */
        push(holder, (int64_t)(uintptr_t)raw);
        set_raw_graph(0);
        check(rt_heap_graph_bytes(holder) == 64, "off: walk stops at the raw struct");
        set_raw_graph(1);
        check(rt_heap_graph_bytes(holder) == 64 + 16 + 64 + 24,
              "on: graph bytes include raw struct + array + string behind it");
        before = rt_heap_registry_count();
        check(rt_rc_share(holder) == 1 && rt_rc_release(holder) == 1, "share + release");
        check(rt_heap_registry_count() == before - 3,
              "release frees holder + array + string behind the raw struct");
        set_raw_graph(0);

        /* A raw value is never an rc root. */
        int64_t* lone = (int64_t*)rt_alloc((int64_t)sizeof(int64_t));
        lone[0] = arr();
        set_raw_graph(1);
        check(rt_rc_share((int64_t)(uintptr_t)lone) == 0, "raw value refused as rc root");
        set_raw_graph(0);
        int64_t lone_inner = lone[0];
        rt_free(lone);
        rt_rc_share(lone_inner);
        rt_rc_release(lone_inner);
    }

    printf("(h) raw walk is conservative (known limit (a))\n");
    /* Never free on a guess.  Run with SIMPLE_TRANSIENT_PTRMAP unset: the rc
     * walk must honour a recorded map in every mode.  Checks use registry
     * deltas only; the possibly-freed victim is never dereferenced, and it is
     * cleaned up only when it provably survived. */
    {
        set_raw_graph(1);
        /* (h1) a scalar-marked i64 word equal to a mapped raw address. */
        int64_t* victim = (int64_t*)rt_alloc_ptrmap(2 * (int64_t)sizeof(int64_t), 1);
        int64_t victim_inner = arr();
        push(victim_inner, mkstr("victim-held"));
        victim[0] = victim_inner;
        victim[1] = rt_value_int(9);
        int64_t* parent = (int64_t*)rt_alloc_ptrmap(2 * (int64_t)sizeof(int64_t), 1);
        parent[0] = rt_value_int(0);
        parent[1] = (int64_t)(uintptr_t)victim;   /* declared i64 scalar */
        int64_t holder = arr();
        push(holder, (int64_t)(uintptr_t)parent);
        check(rt_heap_graph_bytes(holder) == 64 + 16,
              "scalar word equal to a raw address is not an edge");
        before = rt_heap_registry_count();
        int ok_h1 = rt_rc_share(holder) == 1 && rt_rc_release(holder) == 1 &&
            rt_heap_registry_count() == before - 1;
        check(ok_h1, "release frees holder + parent, not the scalar-addressed block");
        if (ok_h1) {
            rt_free(victim);
            rt_rc_share(victim_inner);
            rt_rc_release(victim_inner);
        }

        /* (h2) an unmapped (RT_PTRMAP_ALL) child raw block is left live. */
        int64_t* unmapped = (int64_t*)rt_alloc(2 * (int64_t)sizeof(int64_t));
        int64_t unmapped_inner = arr();
        push(unmapped_inner, mkstr("unmapped-held"));
        unmapped[0] = unmapped_inner;
        unmapped[1] = rt_value_int(3);
        int64_t holder2 = arr();
        push(holder2, (int64_t)(uintptr_t)unmapped);
        check(rt_heap_graph_bytes(holder2) == 64, "walk stops at an unmapped raw block");
        before = rt_heap_registry_count();
        int ok_h2 = rt_rc_share(holder2) == 1 && rt_rc_release(holder2) == 1 &&
            rt_heap_registry_count() == before - 1;
        check(ok_h2, "release leaves the unmapped block and its children live");
        if (ok_h2) {
            rt_free(unmapped);
            rt_rc_share(unmapped_inner);
            rt_rc_release(unmapped_inner);
        }
        set_raw_graph(0);
    }

    printf("enum box roots (native RC stage 3):\n");
    {
        int64_t payload = arr();
        check(rt_rc_share_fresh_value(payload) == 1, "payload array is a fresh root");
        check(rt_rc_share_fresh_value(rt_enum_new(1, 1, rt_value_nil())) == 0,
              "a unit-payload singleton is refused");
        int64_t interned = rt_enum_new(0, 0, payload);
        check(rt_rc_share_fresh_value(interned) == 0, "the interned box for its key is refused");
        /* Fill the intern table: later boxes are private allocations. */
        for (int64_t i = 1; i <= 4096; i++) rt_enum_new(9, 0, rt_value_int(i));
        int64_t boxed = rt_enum_new(0, 1, payload);
        rt_rc_retain_value(payload); /* the box's count of its payload */
        check(rt_rc_share_fresh_value(boxed) == 1 && rt_rc_count(boxed) == 1,
              "a private enum box is an rc root");
        check(rt_enum_release_fresh(boxed) == 0 && rt_enum_box_free(boxed) == 0,
              "explicit box frees refuse a rooted box");
        check(rt_rc_release_value(payload) == 1 && rt_rc_count(payload) == 1,
              "the creator's release leaves the box's count");
        int64_t before = rt_heap_registry_count();
        check(rt_rc_release_value(boxed) == 1 && rt_rc_count(payload) == -1 &&
              rt_heap_registry_count() == before - 2,
              "the box's last release frees it and cascades into its payload");
    }

    printf("(i) leaf-string fast path (tagged, data pointer, transient scope)\n");
    {
        int64_t ls = mkstr("leaf-string-fastpath-uncached");
        int64_t ls_data = (int64_t)(uintptr_t)rt_string_data(ls);
        int64_t before = rt_heap_registry_count();
        check(rt_rc_share_fresh_value(ls) == 1 && rt_rc_count(ls) == 1,
              "fresh leaf string shares in one pass with rc=1");
        check(rt_rc_share_fresh_value(ls) == 0 && rt_rc_share(ls) == 1 && rt_rc_count(ls) == 1,
              "share_fresh refuses already-rooted string; share is idempotent");
        check(rt_rc_retain_value(ls_data) == 1 && rt_rc_count(ls) == 2 && rt_rc_count(ls_data) == 2,
              "interior data pointer retains leaf string to rc=2");
        check(rt_rc_release_value(ls) == 1 && rt_rc_count(ls_data) == 1,
              "release drops leaf string to rc=1");
        check(rt_rc_release_value(ls_data) == 1 && rt_rc_count(ls) == -1 &&
              rt_heap_registry_count() == before - 1,
              "final release via data pointer frees leaf string");

        /* Transient leaf string promoted via rt_rc_share_fresh_value survives scope end. */
        check(rt_transient_array_scope_begin() == 1, "scope begin for transient leaf string");
        int64_t ts = rt_raw_i64_to_string(987654321);
        check(rt_rc_share_fresh_value(ts) == 1 && rt_rc_count(ts) == 1,
              "transient leaf string shared as rc=1");
        int64_t before_end = rt_heap_registry_count();
        check(rt_transient_array_scope_end() == 1, "scope end");
        check(rt_heap_registry_count() == before_end && rt_string_len(ts) == 9,
              "shared leaf string survives transient scope end");
        check(rt_rc_release_value(ts) == 1 && rt_heap_registry_count() == before_end - 1,
              "final release frees survived leaf string");
    }

    printf("(j) shared/immortal cached strings refused\n");
    {
        int64_t empty = mkstr("");
        int64_t one = mkstr("Z");
        int64_t one_data = (int64_t)(uintptr_t)rt_string_data(one);
        int64_t before = rt_heap_registry_count();
        check(rt_rc_share_fresh_value(empty) == 0 && rt_rc_share(empty) == 0,
              "empty cached string refused by share_fresh and share");
        check(rt_rc_share_fresh_value(one) == 0 && rt_rc_share(one) == 0 &&
              rt_rc_share(one_data) == 0,
              "1-byte cached string refused by share_fresh and share");
        check(rt_rc_retain_value(one) == 0 && rt_rc_release_value(one) == 0 &&
              rt_rc_retain_value(one_data) == 0 && rt_rc_release_value(one_data) == 0 &&
              rt_rc_count(one) == -1 && rt_heap_registry_count() == before,
              "retain/release/count leave shared cached string untouched");
    }

    printf("(k) leaf packed [u8] array and integer/tag collision guards\n");
    {
        int64_t ba = (int64_t)(uintptr_t)rt_byte_array_new(8);
        int64_t ls = mkstr("collision-guard-leaf-string-123");
        int64_t ls_data = (int64_t)(uintptr_t)rt_string_data(ls);
        int64_t before = rt_heap_registry_count();
        check(rt_rc_share_fresh_value(ba) == 1 && rt_rc_share_fresh_value(ls) == 1,
              "leaf [u8] array and leaf string both shared");
        /* Forged integers that collide with rc_table keys under wrong kind/tag: */
        int64_t forged_str_data_of_arr = ba + (ls_data - (ls & ~(int64_t)7));
        int64_t forged_untagged_str_hdr = ls & ~(int64_t)7;
        int64_t forged_unreg_heap = (int64_t)0x10000001ULL;
        check(rt_rc_retain_value(0) == 0 && rt_rc_release_value(0) == 0 &&
              rt_rc_retain_value(-1) == 0 && rt_rc_release_value(-1) == 0 &&
              rt_rc_retain_value(rt_value_nil()) == 0 && rt_rc_release_value(rt_value_nil()) == 0 &&
              rt_rc_retain_value(rt_value_int(42)) == 0 && rt_rc_release_value(rt_value_int(42)) == 0,
              "immediates and nil rejected without touching registry");
        check(rt_rc_retain_value(forged_str_data_of_arr) == 0 &&
              rt_rc_release_value(forged_str_data_of_arr) == 0 &&
              rt_rc_count(ba) == 1,
              "array+string_data_offset integer does not false-hit rooted array");
        check(rt_rc_retain_value(forged_untagged_str_hdr) == 0 &&
              rt_rc_release_value(forged_untagged_str_hdr) == 0 &&
              rt_rc_count(ls) == 1,
              "untagged string header integer does not false-hit rooted string");
        check(rt_rc_retain_value(forged_unreg_heap) == 0 &&
              rt_rc_release_value(forged_unreg_heap) == 0,
              "unregistered heap-tagged integer safely rejected");
        check(rt_rc_retain_value(ba) == 1 && rt_rc_count(ba) == 2 &&
              rt_rc_release_value(ba) == 1 && rt_rc_count(ba) == 1 &&
              rt_rc_release_value(ba) == 1 && rt_rc_release_value(ls) == 1 &&
              rt_heap_registry_count() == before - 2,
              "leaf [u8] array and leaf string release cleanly");
    }

    printf("(l) cycle-check mid-process toggle and empty-table early return\n");
    {
        int64_t cyc = rt_dict_new(0);
        rt_dict_set(cyc, mkstr("self"), cyc);
        int64_t cyc2 = rt_dict_new(0);
        rt_dict_set(cyc2, mkstr("self2"), cyc2);
        int64_t leaf_str = mkstr("leaf-with-cycle-check-enabled");
        set_cycle_check(1);
        check(rt_rc_share_fresh_value(leaf_str) == 1 && rt_rc_count(leaf_str) == 1,
              "leaf string fast path succeeds with SIMPLE_RC_CYCLE_CHECK=1");
        check(rt_rc_share(cyc) == 0 && rt_rc_count(cyc) == -1,
              "cycle check=1 refuses cyclic dict");
        set_cycle_check(0);
        check(rt_rc_share(cyc) == 1 && rt_rc_count(cyc) == 1,
              "cycle check=0 accepts previously refused dict after toggle");
        set_cycle_check(1);
        check(rt_rc_share(cyc2) == 0 && rt_rc_count(cyc2) == -1,
              "cycle check toggled back to 1 refuses new cyclic dict");
        set_cycle_check(0);
        check(rt_rc_release_value(leaf_str) == 1, "leaf string released");
        /* cyc has a self-edge (not an rc child), so release frees cyc + its key. */
        check(rt_rc_release(cyc) == 1 && rt_rc_count(cyc) == -1, "toggled dict released");
        /* Table should now be empty (len == 0): verify early returns work cleanly. */
        int64_t unshared = arr();
        check(rt_rc_retain(unshared) == 0 && rt_rc_release(unshared) == 0 &&
              rt_rc_retain_value(unshared) == 0 && rt_rc_release_value(unshared) == 0,
              "empty rc table early returns cleanly on retain/release");
    }

    printf("(m) RtCoreRcWalk inline stack fast path, boundary=16, spill>16, empty leaf fast path\n");
    {
        /* Empty array and empty dict leaf fast path (with cycle check on and off). */
        int64_t empty_a = arr();
        int64_t empty_d = rt_dict_new(0);
        int64_t before = rt_heap_registry_count();
        set_cycle_check(1);
        check(rt_rc_share_fresh_value(empty_a) == 1 && rt_rc_count(empty_a) == 1,
              "empty array shares via leaf fast path with SIMPLE_RC_CYCLE_CHECK=1");
        check(rt_rc_share(empty_d) == 1 && rt_rc_count(empty_d) == 1,
              "empty dict shares via leaf fast path with SIMPLE_RC_CYCLE_CHECK=1");
        set_cycle_check(0);
        check(rt_rc_release_value(empty_a) == 1 && rt_rc_release(empty_d) == 1 &&
              rt_heap_registry_count() == before - 2,
              "empty array and empty dict release cleanly");

        /* Exact inline boundary (16 nodes: 1 root + 15 rc-root string children) in rt_rc_release_value. */
        before = rt_heap_registry_count();
        int64_t exact16 = arr();
        for (int i = 0; i < 15; i++) {
            char buf[32];
            snprintf(buf, sizeof(buf), "inline-exact-%02d", i);
            int64_t s = mkstr(buf);
            rt_rc_share_fresh_value(s);
            push(exact16, s);
        }
        check(rt_rc_share_fresh_value(exact16) == 1 && rt_rc_count(exact16) == 1,
              "16-node array shares cleanly");
        check(rt_rc_release_value(exact16) == 1 && rt_heap_registry_count() == before,
              "16-node inline walk releases root + 15 rc children without heap spill");

        /* Spill across RT_CORE_RC_WALK_INLINE_CAP (40 nodes: 1 root + 39 rc-root children,
         * including duplicate references to verify dedup across inline->heap spill). */
        before = rt_heap_registry_count();
        int64_t spill40 = arr();
        int64_t shared_dup = mkstr("spill-shared-dup-node");
        rt_rc_share_fresh_value(shared_dup);
        rt_rc_retain_value(shared_dup); /* extra count so it survives spill40 release */
        for (int i = 0; i < 39; i++) {
            char buf[32];
            snprintf(buf, sizeof(buf), "spill-node-%03d", i);
            int64_t s = mkstr(buf);
            rt_rc_share_fresh_value(s);
            push(spill40, s);
        }
        push(spill40, shared_dup);
        check(rt_rc_share_fresh_value(spill40) == 1, "40+ node array shares cleanly");
        check(rt_rc_release_value(spill40) == 1 && rt_rc_count(shared_dup) == 1 &&
              rt_heap_registry_count() == before + 1,
              "40+ node spilled walk frees root + 39 children and preserves retained dup");
        check(rt_rc_release_value(shared_dup) == 1 && rt_heap_registry_count() == before,
              "retained dup releases cleanly afterwards");

        /* Spill inside transient scope share (core_rc_collect owned > 16 nodes). */
        check(rt_transient_array_scope_begin() == 1, "scope begin for spilled transient graph");
        int64_t t_root = arr();
        int64_t t_last = 0;
        for (int i = 0; i < 24; i++) {
            char buf[32];
            snprintf(buf, sizeof(buf), "transient-spill-%02d", i);
            t_last = mkstr(buf);
            push(t_root, t_last);
        }
        check(rt_rc_share(t_root) == 1, "25-node transient graph shares across inline->heap spill");
        int64_t before_end = rt_heap_registry_count();
        check(rt_transient_array_scope_end() == 1, "scope end after spilled share");
        check(rt_heap_registry_count() == before_end && rt_string_len(t_last) == 18,
              "all 25 spilled nodes untagged and survive scope end");
        check(rt_rc_release(t_root) == 1 && rt_heap_registry_count() == before_end - 25,
              "spilled graph releases all 25 nodes");
    }

    if (failures) printf("SELFCHECK FAILED (%d failures)\n", failures);
    else printf("SELFCHECK PASSED (0 failures)\n");
    return failures ? 1 : 0;
}
