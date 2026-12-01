# String temporaries: where the bytes and the time go, and what to fix first

Date: 2026-12-01. Lane K, `release/1.0.0` at `0a91b52faef`.
Status: plan only. No runtime change ships with this document; section 5 says why.
Update 2026-12-01 (Lane K2): item 1 landed in the seed (`lowering_expr_builtin.rs`, `array_move.rs`); `"k{i}_v"` x 200k is now 14.9 MB. Trap: the C runtime's `rt_to_string` returns a string argument unchanged, so a conversion counts as fresh only for a scalar source. The pure-Simple twin is open: `doc/08_tracking/bug/pure_simple_twin_string_temporaries_never_dropped_2026-12-01.md`.

## 1. What was measured, and with which binary

| Item | Value |
|---|---|
| Compiler | interim Rust seed `f43f68c218e` (`~/.cache/simple-interim-seed/f43f68c218e/simple`, sha256 `f5e6d28ee6bb6585...`), `compile --native`, opt-level aggressive |
| Runtime | C runtime from this tree (`src/runtime/runtime_native.c`), rebuilt by the seed into `build/simple-core/libsimple_runtime.a`; cwd and `SIMPLE_LIB` both pinned to the worktree |
| Host | aarch64 Linux, load average 17-24 during the runs (shared box) |
| Peer | CPython 3 (`python3`), same loops |
| Bytes | `LD_PRELOAD` malloc/free/realloc counter (`malloc_usable_size`); `live_exit` is everything still allocated at exit, so it includes registry slots, not only string objects |
| Time | `LD_PRELOAD` `SIGPROF` sampler (pc + link register), symbolised with `nm`; 300-530 samples per profile, so shares are good to about +/-4 points |
| Call counts | gdb breakpoints with ignore counts on 1,000-iteration copies of each probe |

`perf` is unavailable on this host (`perf_event_paranoid=4`).
Wall times are the minimum of 5 runs, alternating Simple and CPython, and include process start.

Not measured here: the pure-Simple compiler (no current binary), the seed interpreter, the Rust runtime.

## 2. The premise needs one correction

The earlier wave plan said `s = s + "ab12"` x 5000 costs 50 MB because every `rt_string_concat` result is immortal.
On this seed that plain loop costs 1.8 MB and 2.7 ms (CPython: 12.4 ms).
The seed already rewrites it to `rt_string_builder_new/push/finish` (`src/compiler_rust/compiler/src/mir/string_accum.rs`).
gdb confirms 5,001 builder pushes and one concat.

The 50 MB figure is exact for every shape the rewrite refuses, and for the plain loop with `SIMPLE_NO_STRING_BUILDER=1`:

| Probe (5,000 appends of 4 bytes) | Simple native | Peak RSS | Bytes retained | CPython plain loop |
|---|---|---|---|---|
| `s = s + x` (rewritten to builder) | 2.7 ms | 1.8 MB | 0.28 MB | 12.4 ms |
| `s = s + x`, pass disabled | not timed | 50.6 MB | 50.3 MB | |
| `s = s + x; n = n + s.len()` (read mid-loop) | 23.4 ms | 50.6 MB | 50.3 MB | 13.0 ms |
| two appends per iteration | 42.1 ms | 99.6 MB | 100.4 MB | 12.6 ms |
| `b.data = b.data + x` (field) | 20.4 ms | 50.8 MB | 50.3 MB | 12.1 ms |
| `s = add(s, x)` (helper function) | 19.3 ms | 50.6 MB | 50.3 MB | 12.2 ms |
| `s = "{s}ab12"`, `s += x`, conditional append | as the first row | 1.8 MB | 0.28 MB | |

The CPython column for rows 3-6 is the read-mid-loop loop, the closest equivalent; it is a reference, not a like-for-like row.

Retained bytes are the sum of every intermediate length: N^2 x 4 / 2 = 50 MB.
No free happens at all in the refused shapes (0 frees against 5,072 mallocs).

Two more facts about the rewrite:

- The pure-Simple twin (`src/compiler/60.mir_opt/mir_opt/string_builder_opt.spl`) is opt-in behind `SIMPLE_MIR_STRING_BUILDER_OPT=1`. A pure-Simple compiler build therefore shows the 50 MB behaviour on the plain loop by default.
- The `run_string_build` row in the interpreter peer spec (#13067) runs on the seed's Rust interpreter and Rust runtime. One run of the plain loop under `<seed> run` took 0.15 s and 29.7 MB. Nothing in the C runtime moves that row.

## 3. Short-lived temporaries

| Probe | Iterations | Simple native | Peak RSS | CPython | Retained per iteration (inclusive) | Registered objects per iteration |
|---|---|---|---|---|---|---|
| `val t = "k{i}_v"` | 200,000 | 72.7 ms | 31.6 MB | 42.7 ms | 155 B | 3 strings |
| `val t = "k" + i.to_string() + "_v"` | 200,000 | 63.9 ms | 14.9 MB | 45.9 ms | 60 B | 3 made, 2 freed |
| `line.split(",")` (8 parts) then `join("-")` | 50,000 | 83.1 ms | 32.5 MB | 37.0 ms | 545 B | 8 strings + array + 1 string |
| `line.substring(4, 20)` | 200,000 | 20.0 ms | 15.2 MB | 22.3 ms | 57 B | 1 string |
| `terminal_ansi_throughput` scaled to 200,000 lines | 200,000 | 0.85 s | 168.8 MB | not run | 742 B | about 14 |

Per-iteration bytes come from the 1-2 million iteration copies of each probe, so fixed start-up cost is negligible.
A 16-byte slice costs 57 B: a 48-byte malloc chunk plus about 9 B of registry slot at the table's average load.

The `+` chain row shows that the seed already frees some temporaries.
`lowering_expr_ops.rs:551-562` emits `Drop` (lowered to `rt_string_free`) for a fresh operand of a string `+`.
The interpolation lowering does not, so the same expression written as `"k{i}_v"` keeps all three strings: 2.1x the RSS and 14% more time.

Suite workloads at their shipped size are too short to profile (10-20 ms, 3-24 samples).
`json_parse_serialize` retains 6.6 MB over 115,649 mallocs and `terminal_ansi_throughput` 3.9 MB over 69,770.
The malloc counter crashes `word_freq_hash` (a defect in the counter, not the workload), so that row is unavailable.

## 4. Time split

Short temporaries (shares of all samples):

| Where | `"k{i}_v"` x 1M | `substring` x 2M | terminal x 200k |
|---|---|---|---|
| Registry insert, direct (`rt_core_immortal_registry_insert_raw` called for the new pointer) | 44% | 43% | 50% |
| Registry insert, rehash on table growth | 18% | 16% | 8% |
| `rt_core_register_immortal_ptr` itself (shard lock, load check) | 13% | 13% | 12% |
| libc, caller not in the binary (malloc internals and kernel page-fault time; not separable with this sampler) | 17% | 12% | 14% |
| Membership probe (`rt_core_is_registered_immortal_ptr`) | 1% | 3% | 6% |
| Byte copy | under 2% | under 2% | 1% |

Registering a string costs 71-74% of the run; copying its bytes costs almost nothing.
The direct/rehash split comes from the two return addresses inside `rt_core_register_immortal_ptr`.
The direct insert averages roughly 90 ns. The hash mixes well and the load factor is at most 0.7, so the cost is consistent with cache and TLB misses on tables that reach tens of megabytes across 64 shards. That cause is inferred, not measured.

Large accumulator the builder pass refuses (read mid-loop, 20,000 appends, 784 MB):

| Where | Share |
|---|---|
| `memcpy` inside `rt_core_concat_bytes_v1`, including first-touch faults on fresh pages | 79% |
| `spl_core_string_is_ascii` (the first `.len()` on each new string scans all of it) | 11% |
| other libc | 10% |

## 5. Options, ranked

### Rejected: runtime-only in-place append (option a)

`RtCoreString` is `{kind, flags, len, data[]}`: no reference count, no capacity, and the length lives in the header every holder shares.
A text value is the tagged pointer, so `t = s` copies the pointer.
Appending in place would change `t`.
The runtime cannot tell `n = n + s.len()` from `t = s`; both are just a second use of the same word.
A transient scope id does not help either: no scope-end reclaim was observed in native code from this seed (0 frees), and a scope says when an object dies, not how many holders it has.
Uniqueness has to come from the compiler.

### Ranked work

| # | Change | Where | Measured upside | Risk and cost |
|---|---|---|---|---|
| 1 | Drop fresh pieces in the interpolation lowering, as string `+` already does | seed MIR lowering; pure-Simple twin has no equivalent yet | `"k{i}_v"`: RSS 31.6 -> 14.9 MB, 72.7 -> 63.9 ms (the `+` chain row is the after state) | Low. Reuses `is_fresh_string_expr` and `rt_string_free`, which refuses shared and unregistered strings. Needs a seed rebuild; the twin needs Stage 2. The builder pass must keep relocating the Drop (see `1e013967380`). |
| 2 | Widen the builder rewrite: several append sites on one local; `.len()`-only reads served by `rt_string_builder_len` | `string_accum.rs` and `string_builder_opt.spl` | two-site loop 99.6 MB / 42 ms and read-mid-loop 50.6 MB / 23 ms fall to the builder row (1.8 MB / 2.7 ms) | Medium. Every relaxed rule needs its own negative test. `rt_string_builder_len` returns bytes, while `.len()` counts code points, so the rewrite is valid only for byte-length reads or needs a code-point count in the builder. |
| 3 | Turn the pure-Simple builder pass on by default | `string_builder_opt.spl` | plain loop 50 MB -> 1.8 MB on pure-Simple builds | Needs a Stage 2 binary to verify; none exists today. |
| 4 | Scope-end Drop for string locals that never escape (option b) | MIR lowering, both compilers | removes the last retained string per iteration: 57 B (`substring`), 60 B (`+` chain), most of 545 B (`split`/`join`) | Medium-high. Needs an escape check: not stored, passed, returned or captured. Array results of `split` need element ownership rules. |
| 5 | Owned-left concat: `rt_string_concat_owned(left, right)` emitted only when the compiler proves `left` is fresh | new runtime entry point plus codegen | covers accumulators through fields and helpers that rule 2 cannot (50 MB each) | High. New ABI symbol in both runtimes; field and helper shapes need real ownership analysis. No layout change is required if growth uses `realloc`, but the registry entry must move with the pointer. |
| 6 | Small-string slab modelled on the float slab, so membership is a range check | `runtime_native.c` only | attacks the 71-74% registry share for short strings; frees no memory | High. The float slab has 105 integration points (reclaim, rc graph, fork overlay, thread exit); strings add variable size. Rust twin parity. |
| 7 | Propagate the ASCII memo to concat, slice and split results | `runtime_native.c` only | at most 11% on the read-mid-loop accumulator, 4-5% on `substring`; no bytes | Low. The memo is set only inside `spl_core_string_is_ascii`, so literals are usually unflagged; the rule must scan a short unflagged operand or it never fires. |

### Why nothing was implemented in this lane

The brief allowed a runtime change only if it was runtime-only, safe and provable.

- Reclaim (options a and b) is not runtime-only: section 5 shows the runtime cannot know uniqueness or liveness.
- Item 6 is runtime-only but not safe to land in one lane.
- Item 7 is runtime-only and safe, but it reclaims nothing, moves only two synthetic probes by 4-11%, and cannot be seen in the 17-workload suite, whose string workloads run for 10-20 ms.

Items 1-3 carry almost all of the payoff and all need a compiler build.

## 6. Acceptance for whichever item lands

Value semantics, each as a failing-first test:

- `t = s; s = s + x` leaves `t` unchanged, for a local, a field and a helper-returned value.
- A piece that is also held elsewhere (`val p = "{i}"; s = s + p; use(p)`) is not freed.
- A slice or split part outlives its source string and the reverse.
- Literals and one-byte strings (`RT_CORE_STRING_FLAG_SHARED`) are never freed.
- A string created in one thread and appended in another; run under TSan.
- A fork child appends to and frees a string inherited from the parent (frozen registry overlay).
- `rt_core_heap_registry_count` returns to its starting value after a loop of dropped temporaries.

Numbers: time and peak RSS, 5 alternating runs, binary identity recorded, all 17 suite checksums unchanged, plus the probes of sections 2 and 3.

Gates: `check-c-runtime-compiles-push.shs` (compare base and branch; it is reported red on the base), `check-runtime-api-regression-push.shs`, `check-rt-dual-implementation-ratchet.shs`.

## 7. Measurement traps met in this lane

- `compile --native --no-strip` fails its post-link check with `genuinely undefined rt_* symbol(s) [rt_heap_set_external_ptr_checker]`. The symbol is a weak extern guarded by a null test (`runtime_native.c:3209-3218`); the default stripped build passes. Symbolised probes were built with `SIMPLE_ALLOW_UNRESOLVED_RT=1`; every timing in sections 2 and 3 comes from default stripped builds.
- gdb ignore-count breakpoints on every `rt_*` symbol take minutes at 200,000 iterations; count on 1,000-iteration copies.
- A profile of a 10-20 ms workload has under 30 samples. Scale the loop before quoting a share.
