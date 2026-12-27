# `cs` caret dashboard grows ~0.6-5 GB/h under the seed JIT lane (JIT never frees)

- **Date:** 2026-11-14
- **Severity:** P1 (two live `cs` sessions reached 17.7 GB and 13.0 GB RSS after 22 h,
  starved the host, and made a bootstrap Stage 2 fail its RSS cap)
- **Status:** REOPENED 2026-12-12 for the native AOT LLVM lane (the Cranelift JIT / Rust MIR fix BF-3 of 2026-11-26 stands for the seed JIT lane only).
- **Owner layer:** pure-Simple MIR lowering (`src/compiler/50.mir`). The JIT half was Rust seed codegen. The old claim here that LLVM `emit_drop` is a no-op is STALE for the Rust seed (`codegen/llvm/emitter.rs:2021` now emits `rt_string_free` / `rt_rc_release`) and IRRELEVANT for the deployed cs: the native `cs` is emitted by the pure-Simple compiler, whose LLVM backend treats `Drop` as a deliberate marker no-op (`70.backend/backend/_MirToLlvm/core_codegen.spl:1912`); frees there are explicit calls emitted by lowering. Not `src/app/llm_caret`.
- **Related:** `seed_jit_array_copy_never_freed_2026-10-19.md` (same mechanism, array-copy case),
  `doc/01_research/compiler/memory_model/engine_memory_model_study_2026-11-14.md` P14
  (records the same live processes but does not attribute them; this record attributes them).

## Symptom

`<seed> run src/app/llm_caret/cs_main.spl caret-p3` and `... caret-ctr` were started on
2026-11-13 with seed `seedhead` (sha256 `55a6b4d18e17c117…38ccbb05`, built Nov 13 19:04).
After 22 h they held 17.7 GB and 13.0 GB RSS. They were still growing at about 0.65 GB/h
(17.70 → 18.08 GB in about 35 min). RSS equals the peak, so nothing is ever returned.

## Root cause

The memory is allocated by the JIT lane, which never frees it. `cs_run_live` itself
does not accumulate.

- `MirInst::Drop` is a no-op for every type
  (`src/compiler_rust/compiler/src/codegen/instr/mod.rs`, the `MirInst::Drop` arm).
  The only free that lowering emits is for one narrow case: `rt_array_free` of the old
  value when a uniquely owned struct array field is reassigned
  (`mir/lower/lowering_stmt.rs`, the 2026-10-19 fix). Text, other array and struct
  temporaries are never freed. So every temporary
  a JIT-compiled tick allocates is kept forever. That includes the clock text, frame
  rows, `chars()` arrays, captured screen rows and the per-2 s roster rebuild.
- On the Nov 6 seed (`seed-try-target`, sha256 `87693d9e927f9bd5…c78284aa7`),
  `cs_main.spl` fails HIR lowering
  (`cannot infer field type while lowering PureDatabase._do_select_bitmap_owned_v1`).
  The whole module drops to the interpreter, and memory stays flat.
- On `seedhead` the module is admitted to hybrid JIT (`reason=hybrid-interp-splice`
  for only a list of `rt_*` externs). So the old no-free gap now applies to a 22-hour
  loop. It is inferred, not measured, that no new leak was introduced: the Nov 6 seed
  never ran this module on the JIT, so there is no same-lane comparison.
- App code was checked and is bounded. Every per-tick value in `cs_run_live` (`prev`,
  `d`, `last_clock`, the frame) is replaced each tick, and smux VT history is capped at
  2000 rows (`vt_screen.spl` `history_limit`). Captures are bounded too. The only
  list that grows without limit is `CsDashboard.log`. It gets one entry per operator
  command or launch, so it grows with commands, not with time, and cannot cause
  idle growth.

## Evidence (same source: origin/release/1.0.0 `fc3ffeeccf9`)

Each run was live mode inside an isolated tmux server, under
`systemd-run --user --scope -p MemoryMax=4G timeout --foreground`, with VmRSS sampled
every 30 s. `--foreground` is required. Without it `timeout` puts the seed in a
background process group and the dashboard stops on SIGTTOU.

| seed / engine | scenario | duration | VmRSS |
|---|---|---|---|
| seedhead, default (hybrid JIT) | idle, 0 agents | 10 min | 596.7 → 660.8 MB over the last 6.5 min (+4.9 MB/30 s ≈ 0.6 GB/h, the live rate) |
| seedhead, default (hybrid JIT) | 1 quiet Claude Code pane | 8.5 min | 683.5 → 1449.4 MB (+45 MB/30 s ≈ 5.4 GB/h) |
| seedhead, default (hybrid JIT) | + `opencode` shim flooding 20 lines/s | 2 min | 1593 → 1818 MB (+56 MB/30 s) |
| seedhead, `SIMPLE_EXECUTION_MODE=interpreter` | idle, 0 agents | 5 min | 390.6 → 383.8 MB (flat) |
| seedhead, `SIMPLE_EXECUTION_MODE=interpreter` | 1 Claude Code pane | 3 min | 346.6 → 346.6 MB (flat) |
| Nov 6 seed (whole-module interpreter) | idle, 0 agents | 7 min | 467.6 → 465.3 MB |
| Nov 6 seed (whole-module interpreter) | 1 quiet Claude Code pane | 6 min | 405.8 → 400.3 MB |
| Nov 6 seed (whole-module interpreter) | line flood 20 lines/s, past the 2000-row cap | 7 min | 358.9 → 358.4 MB |
| Nov 6 seed (whole-module interpreter) | full-screen SGR redraw 10 fps, 2 agents | 3.5 min | 357.5 → 341.0 MB |

On the interpreter the dashboard stayed functional: the clock advanced, `/launch claude`
worked, and the roster and screen updated.

### Minimal repro (same binary, two engines)

```
use app.io.mod.{file_read}

fn rss_kb() -> text:
    for line in file_read("/proc/self/status").split("\n"):
        if line.starts_with("VmRSS:"):
            return line.replace("VmRSS:", "").trim()
    "?"

fn main() -> i64:
    print "start rss " + rss_kb()
    var keep = ""
    var i = 0
    while i < 200000:
        keep = "x" + i.to_text()
        i = i + 1
    print "end rss " + rss_kb() + " " + keep
    0
```

| `SIMPLE_EXECUTION_MODE` (seedhead) | start | end | per iteration |
|---|---|---|---|
| `jit` | 143.4 MB | 181.8 MB | ~197 B kept per iteration |
| `interpreter` | 113.9 MB | 114.1 MB | ~1 B |

## Mitigation (verified)

Run long-lived `cs` sessions with `SIMPLE_EXECUTION_MODE=interpreter`. That is flat
on the same binary and source. A 50 ms-tick dashboard has no throughput need for the JIT. The
two live sessions can only be reclaimed by restarting them. Their owner should restart
them with this variable set.

## Fix (not attempted here)

The real fix is deallocation on the JIT lane: ownership or refcount release in codegen
for text, array and struct temporaries. That is a design item, not a local patch. The
2026-10-19 record already reverted one broader attempt that made things worse; only
its narrow field-store free remains live. Until it
lands, every long-running program that is admitted to the JIT has the same linear
growth, proportional to its allocation rate.

## Side findings (not fixed here)

- `bin/cs` exports `CARET_ENTRY=src/app/llm_caret/cs_main.spl`, but the source
  fallback in `bin/caret` ignores it and always runs `src/app/llm_caret/main.spl`.
- `CsDashboard.log` has no limit (it grows per command). It is not the cause above.

## Resolution & Verification (2026-11-26, BF-3)

Fixed remaining Cranelift JIT (`lower_to_mir_jit`) string reclamation gaps on top of the `MirInst::Drop` / `string_overwrite_locals` / `block_release_locals` landing:

- `src/compiler_rust/compiler/src/mir/lower/array_move.rs`:
  - Extracted shared `StringReadScan` / `scan_pure_string_consumer` used by both `ReleaseScan` (`block_release_locals`) and `StringOverwriteScan` (`string_overwrite_locals`) so read-only non-aliasing string consumers (`+` concat, `< <= > >= == !=`, `print`/`println`/`eprint*`/`rt_string_concat`/`rt_value_to_string`/`rt_value_format_string`/`rt_term_write`, and pure scalar string methods such as `starts_with`/`ends_with`/`contains`/`find`/`index_of`/`parse_*`/`char_code_at`/`byte_at`) no longer disqualify `keep` / `line` locals from reclamation.
  - Permitted self-referential overwrites (`body = body + ...` without nested block expressions) in `StringOverwriteScan` and non-defer `HirStmt::Return(Some(Local))` / top-level tail `HirStmt::Expr(Local)` returns (such as `cs_live_paint`).
- `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`:
  - Removed the stale `!expr_mentions_local(value, *local_idx)` gate on `release_old_string` (since `value` is already evaluated before loading `old`, storing `store_val`, and dropping `old`).
- `src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs`:
  - Emitted `MirInst::Drop` (`TypeId::STRING`) under `block_array_release` for fresh intermediate string operands of `rt_string_concat` / `rt_value_to_string` / `rt_value_format_string` (interpolated f-strings) and fresh temporary strings produced/passed to `print`/`println`/`eprint`/`eprintln`/`print_raw`/`eprint_raw`/`dprint`.

Verified (debug profile, `-j 2`):
- `compiler/tests/jit_caret_string_rss_reclaim.rs`: `5 passed; 0 failed` (O(1) retained `RuntimeString` count across 5,000 loop iterations with `keep = "x" + i.to_text()` + `"end " + keep`, interpolated f-strings, `body = body + ...` self-append + explicit/tail return, block-scoped strings + 200x `println("frame_" + i.to_text())`, and aliasing/`defer` soundness).
- `compiler/tests/jit_array_field_release.rs`: `8 passed; 0 failed`.
- `simple-compiler --lib array_release_tests`: `32 passed; 0 failed; 5028 filtered out`.

## 2026-12-12: native AOT LLVM lane still leaks (measured, macOS arm64)

Deployed `build/bootstrap/caret-package/cs` (built by `cross-compile-platform-tools.shs
--platform darwin-arm64` -> `bin/simple native-build --backend llvm`; `bin/simple` =
`bin/release/aarch64-apple-darwin-macho/simple`, the pure-Simple self-hosted stage4 compiler,
"Simple v1.0.0-rc.1", Dec 12 15:24) idles at ~0.4-0.46 GB/h: pid 94540 at ~758 MB after
1h51m with 0 agents (starts ~14 MB); pid 94034 at 917 MB.

Repro: minimal `while` loops built with the same compiler (`SDKROOT=$(xcrun --show-sdk-path)
MACOSX_DEPLOYMENT_TARGET=11.0 bin/simple native-build x.spl -o x --backend llvm`), max RSS from
`/usr/bin/time -l`:

| loop body | 1M iter | 2M iter | verdict |
|---|---|---|---|
| `val p = pair(7); acc += p.0` (`fn pair(i) -> (i64, i64)`) | 84.8 MB | 168.0 MB | **leaks ~83 B/iter, linear** |
| `val p = sz(7); acc += p.w` (`fn sz(i) -> Sz`, a 2-field struct) | 1.5 MB | - | flat |
| `val s = i.to_string()` (fresh text each iter) | 56.2 MB | - | **leaks ~55 B/iter** |
| `val s = (7).to_string()` (same text) | 1.5 MB | 1.5 MB | flat |
| `val s = "a" + i.to_string()` | 108.9 MB | - | leaks |
| `"clock " + i.to_string() + ":" + (i%60).to_string()` via fn | 140.4 MB | - | leaks |
| `var r: [i64] = []; r.push(i)` | 1.5 MB | - | flat |

Disassembly (`otool -tV`): `pair` calls `_rt_alloc` and `__simple_main`'s loop never calls
`rt_free` on the result; the text loop calls `_rt_raw_i64_to_string` / `_rt_interp_cstr` with no
`rt_string_free`.

Root cause: `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` (opt-in
`free_returned_structs`, AOT LLVM) frees the outer `rt_alloc` block of a call-returned
**struct** consumed only through field reads, but has no **tuple** arm, so
`val (w, h) = cs_effective_size(...)`-shaped calls leak their tuple block every tick; and a
fresh non-literal text local (`to_string()`, concat) bound by `val` in a loop body gets no
`rt_string_free` at block end (only the accumulator / boxed-copy sites in
`text_accum_release_v1.spl`, `expr_dispatch.spl:2476`, `switch_operators_calls.spl:2207` free).
The cs idle tick (`cs_run_live`, 50 ms) hits both classes, plus a frame rebuild once a second.

Coverage gap: `test/01_unit/compiler/mir/jit_caret_string_reclaim_prevention_spec.spl` only
greps Rust seed files, so it never covered this lane.

Fix plan (not landed): add a tuple arm to the returned-struct free pass (field = `TupleIndex`
reads) and a block-end `rt_string_free` for fresh text `val` locals that never escape, each with
a MIR-shape spec. Either needs a **compiler redeploy** (bootstrap) to reach `cs`; not attempted
here because another session holds Stage 2 admission.

### 2026-12-12 (later): magnitude correction — `[text]` arrays dominate, not tuples

The tuple class above is real but small: ~83 B/tick x 20 ticks/s ~= 6 MB/h, about 1.5% of the
observed 400-460 MB/h. Further bisection (same compiler, same flags):

| loop body | iters | max RSS | per iter |
|---|---|---|---|
| `var r: [text] = []; 20x r.push("row")` (literals, never returned) | 20k | 33.3 MB | **~1.6 KB** |
| same with `r.push("row " + k.to_string())` | 20k | 39.9 MB | ~1.9 KB |
| `val rr = rows_ret(i)` (returns that `[text]`) | 20k / 40k | 41.4 / 78.7 MB | **~1.9 KB, linear** |
| `val (a, b) = pair(7)` (destructuring, the cs shape) | 1M | 83.8 MB | ~83 B |
| `var r: [i64] = []; r.push(i)` | 1M | 1.5 MB | flat |

So the dominant class is a **text-element array** built by push in a loop body: its buffer is
never released, while a primitive-element array is. In `returned_struct_free_v1.spl` the
push-filled `var r: [T] = []` arm (modes 4/5, `maybe_register_array_let_v1`) and the returned
fresh-array arm are admitted only when `rsf_array_prim_elem_v1` / `RSF_PRIM_LAYOUT_V1` holds,
so `[text]` never registers a release. This matches `cs_frame_rows` (a `[text]` frame rebuilt
every second) far better than the tuple class.

Revised fix plan: admit `[text]` in the push-filled and fresh-return array arms, freeing the
buffer plus elements that are provably fresh (concat / `to_string()` results) and the buffer only
otherwise; then the tuple arm (including destructuring lets). Not landed: the native specs
(`test/01_unit/compiler/mir/*_native_spec.spl`) build through `SIMPLE_NATIVE_COMPILER`, i.e. a
deployed compiler, so a source change to this 6k-line escape analysis cannot be exercised
without a compiler redeploy (bootstrap), which was off-limits during this session.

### 2026-12-13: partial fix deployed; RC route assessed

- Landed #16508 (release/1.0.0) and #16546 (main): `[text]` arrays get a buffer-only
  `rt_array_free` at death. Deployed on macOS as stage2 from main `09d522ffd65` + patch
  (sha256 `0ce2ec5ae0aa4d0e...`, 2026-12-13 08:02). `[text]` repro 33.3 -> 27.7 MB at 20k,
  49.6 MB at 40k: still ~1.1 KB/iter, because `push` copies each text (`rt_string_new`)
  and nothing owns the copies after the buffer dies.
- cs keeps each frame across ticks (`prev = frame`) and reads its elements, so no static
  escape rule can free those copies soundly.
- Reference counting: the runtime already has an object-graph RC (`rt_rc_share` /
  `rt_rc_retain` / `rt_rc_release`, side table keyed by pointer, runtime_native.c
  ~12135, Rust twin `rc_graph.rs`) plus transient allocation scopes
  (`rt_transient_array_scope_begin/end`). RC rows exist only for objects that were
  `rt_rc_share`d; `rt_rc_release` on anything else is a no-op. Wiring it into the native
  lane soundly needs a retain at EVERY alias-creating site (local copy, param, field/array
  store, capture, return) before any release site is enabled; a partial retain set turns
  each missed alias into a use-after-free. It must also reconcile the existing explicit
  frees (`text_accum_release_v1`, `rt_string_free` call sites, `returned_struct_free_v1`
  array/struct frees, transient scopes). Not done in this pass; open.

### 2026-12-13 (later): RC wiring feasibility probe — blocked on the native text representation

Probed with the deployed compiler (`bin/release/aarch64-apple-darwin{,-macho}/simple`,
Dec 13 08:02), `native-build --backend llvm`, macOS arm64. Nothing deployed or landed.

- **The primitive works on tagged handles.** A hand-written loop (`extern fn ... (v: i64)`)
  that `rt_rc_share`s an `rt_raw_i64_to_string` result, retains it into a kept slot and
  releases the previous one: max RSS **1.6 MB at 1M and 1.6 MB at 2M** iterations (flat),
  final count 1, ~0.85 us/iter for share + retain + 2 releases. Single-char strings stay
  unshared (process cache, `FLAG_SHARED`) by design.
- **Compiled `text` values are mostly not tagged handles.** `otool -tV` of
  `val s = k.to_string()` shows `rt_raw_i64_to_string` immediately followed by
  `rt_interp_cstr`, i.e. the local holds the string's interior `data` pointer. Through a
  `text`-typed extern, `rt_rc_share` returned 0 for a `to_string()` local, a function-
  returned text and an `a[1]` element read; only a `+` concat (`rt_strcat_tagged`) result
  was accepted. A `text` local can therefore be a tagged handle, an interior data pointer,
  a rodata literal, or a raw `rt_strcat` malloc. `core_rc_node` (runtime_native.c ~12284)
  accepts only the first, so a compiler retain at a copy site would silently no-op for the
  others, and enabling release would turn every such alias into a use-after-free.
- **`rt_string_free` / `rt_array_free` do not touch the rc table** (runtime_native.c
  ~12110, ~11694): freeing a shared object leaves a stale row the next allocation at that
  address inherits. Every existing explicit free site must be made rc-aware or kept
  disjoint from shared values before any release is enabled.

Prerequisites before Stage 1 (retain-only) is meaningful:
1. Normalise in the RC entry points: `core_rc_node` should map an interior data pointer to
   its `RtCoreString` via `rt_core_string_from_data_pointer` (a registry probe; returns NULL
   for rodata and raw `rt_strcat` buffers, so those stay leaked, never freed). Twin in
   `src/compiler_rust/runtime/src/value/rc_graph.rs`. Needs the native runtime archive
   rebuilt and redeployed alongside the compiler.
2. Make `rt_string_free` / `rt_array_free` release (or refuse) rc-rowed objects.
3. Only then add a type-keyed post-lowering pass (AOT LLVM only, gated like
   `free_returned_structs`) that emits `rt_rc_retain` at Copy / param / field-store /
   push / element-read / capture / return, with a spec asserting `rt_rc_count` rises per
   alias kind.

## Status 2026-12-13: native text/array RC, opt-in (`SIMPLE_NATIVE_TEXT_RC`)

The flag is folded into `native_build_cache_scope_key`, so flag-on and flag-off
objects never share a cache entry.

- `=1`: stage 1 retains at copy sites (PRs #16619 main, #16620 release).
- `=2`: stage 2 releases text on overwrite and at return (#16626 main). Fresh
  producers are shared at birth.
- `=3`: stage 3 also counts arrays from creation (rt_array_new, array literals,
  rt_strcat_tagged). An array receiver call borrows its array.
  - push/set/insert retain the stored element.
  - Release is shallow: at 0 the root is freed and its rc-root children lose one
    count.
- Since stage 3, every local of a counted type is a holder, temporaries
  included. Stage 2 counted only `var` locals, so a `val` alias could be freed
  by an overwrite of its source. Erased-type locals retain when they are stored
  or returned.

macOS arm64, peak RSS, flag 0 vs 3:

| Repro | flag 0 | flag 3 |
|---|---|---|
| to_string, 1M | 54.9 MB | 1.6 MB |
| to_string, 2M | 106 MB | 1.6 MB |
| [text] rows, 20k | 54.5 MB | 1.9 MB |
| [text] rows, 40k | 105 MB | 1.9 MB |

Hello world, read-after-array-death and src/app/info give identical output with
the flag on and off. `cs` is still built without the flag; turning it on is the
next step.

### 2026-12-13: lifted lambdas instrumented (review follow-up)

- Review finding: lifted lambdas ended with `end_function()` and skipped the
  RC pass, but `_mir_optimize_closures_v1` can rewrite a known-target closure
  call into a direct `Source` call, whose caller then adopts the result and
  skips retaining the arguments. Fix: `native_text_rc_v1`
  (`array_move/rc_retain_v1.spl`) is the single RC entry point, called for
  function bodies and for every lifted lambda
  (`_MirLoweringExpr/switch_operators_calls.spl`). The pass also copies
  `func.locals` before adding its slots instead of pushing into the input.
- Repro status: on the tested shapes (`\x: x` called with a fresh
  `to_string()` and then overwritten; `\x: out.push(x)` in a loop) the
  rewrite never fired. Trace probes at the devirtualisation site printed
  nothing for them or for `test/fixtures/native_capturing_lambda_values`.
  Direct calls were beta-reduced before MIR, and the reassigned-`var` forms
  stayed indirect. So there was no observed use-after-free before the fix;
  the fix makes the invariant hold by construction.
- Spec `test/01_unit/compiler/mir/native_rc_level3_spec.spl`, fixture
  `test/fixtures/native_rc_level3/main.spl`, run at level 3 under
  MallocScribble/MallocGuardEdges: array counts, an element read out of a dead
  array, and both lambda shapes. Like the other native RC specs, it fails when
  `SIMPLE_NATIVE_COMPILER` is unset.
- Results at levels 2 and 3: to_string 1M/2M uses 1.5 MB at both levels.
  `[text]` 20k/40k uses 1.8 MB at level 3; level 2 does not count arrays.
  Hello world runs. src/app/info gives identical output with the flag on and
  off. A full `cs` build at level 3 compiled all 1063 objects; the earlier
  HIR/MIR errors did not recur. It stopped at link on `_rt_package_chmod`, a
  runtime-bundle/source mismatch with no RC involvement.

### 2026-12-13: stage 3 leak gaps from review (opt-in, `SIMPLE_NATIVE_TEXT_RC=3`)

All four review findings were safe leaks; the fixes keep the rule "when
unsure, retain".

- **Displaced elements.** A *clean* array is born fresh in the function
  (`rt_array_new` or a literal) and is used only as an array receiver, a
  shallow `rt_array_free`, or a Copy/Move/Cast into another clean local. For a
  clean array, `rt_array_set` reads the old element with `rt_array_get` and
  releases it after the set, and a `rt_array_pop` / `rt_array_remove` result
  adopts the slot's count. Other arrays keep leaking, because a param, field
  or runtime-copied array may hold an element word without its count.
  `rt_array_clear` still leaks the cleared elements, since no loop is emitted.
- **Pushed copies are roots.** `rt_string_new` is fresh at stage 3. Pushing
  text copies it, and that copy was a non-root that RC could never free. A
  fresh value whose only use is a push / set / insert or an array literal is
  shared at birth, and the slot adopts that count.
- **User-call results in an erased i64/u64 word** (generic `T`) are holders.
  A discarded or word-bound result now drops the callee's `Ret` count;
  `rt_*` callee names are excluded.
- **Array borrows.** Arrays passed to `rt_contains`, `rt_array_index_of`,
  `rt_array_join_any`, `rt_array_len_safe` or `rt_array_is_byte_packed` are no
  longer retained. I read the C bodies: they neither store the array nor copy
  element words out. Any other runtime callee still retains its arguments
  permanently.
- **Nested lambdas.** `MirLowering.native_rc_lifts` carries the RC opt-in into
  a lift's child lowering, so a lambda nested in a lambda runs
  `native_text_rc_v1`. With the flag unset this changes nothing; a
  nested-lambda program disassembles identically.

Pushed copies are rooted only in a CLEAN array, and only in a function with
no `rt_array_pop` / `rt_array_remove`. `pop()` boxes the element with
`rt_enum_new` (Some), and `rt_enum_new` retains it permanently. Rooting the
copy there kept a dead root per iteration: pop measured 107 -> 150 MB before
this gate.

Peak RSS, macOS arm64, MiB:

| Repro | flag 0 | flag 3 before | flag 3 after |
|---|---|---|---|
| `a[0] = i.to_string()`, 1M | 102 | 59 | 1.6 |
| push + `val q = a.pop()`, 1M | 169 | 102 | 101 |
| `keep(i.to_string())` (generic, discarded), 1M | 53 | 95 | 93 |
| to_string 1M / 2M | 54 / 102 | 1.6 / 1.6 | 1.6 / 1.6 |
| `[text]` rows 20k / 40k | 53 / 101 | 1.8 / 1.8 | 1.8 / 1.8 |

Open, recorded rather than fixed:

- **pop still leaks.** The Option box retains the popped element permanently.
  Releasing it needs an RC model for enums.
- **Generic boxing.** Passing text to a generic `T` param goes through runtime
  calls outside the borrow lists (`rt_string_data`, among others). Each one
  retains the argument permanently, about 9 counts per call. This is why the
  generic loop uses more memory at flag 3 than at flag 0.

Fixture `test/fixtures/native_rc_level3_gaps/main.spl` and spec
`test/01_unit/compiler/mir/native_rc_level3_gaps_spec.spl` cover these cases.
They run under MallocScribble / MallocGuardEdges: a displaced-element count
drop, a discarded generic result that stays balanced, pop, `a[i] = a[j]`, a
param array set in a callee, a slice copy, and nested lambdas.

### 2026-12-14: idle growth attributed (RC=3 build, macOS `heap`/`leaks`/`malloc_history`)

Private idle copy of the `SIMPLE_NATIVE_TEXT_RC=3` `cs` binary, 0 agents,
`MallocStackLogging=1`, 261 s logged. Measurements:
- RSS 8.5 -> 41 MB, about 7.5 MB/min.
- Malloc bytes grew about 6.4 MB/min; live blocks went from 12.3k to 359k.
- Physical footprint 4.9 -> 36.7 MB.

6.4 MB/min is about 0.38 GB/h, close to the pre-RC 0.4-0.46 GB/h measured
above. RC=3 has barely moved the idle rate.

**`leaks` reports 0 leaks, but this proves nothing.** The immortal registry
(`runtime_native.c:2383-2385`, `rt_core_register_immortal_ptr` at :3300)
stores every object's address in `rt_core_immortal_shards[64]` (:2430), so
`leaks` sees every block as reachable whatever happens. The registry masks the
leak. The real problem is objects that are never released. Objects leave the
registry through `rt_core_unregister_immortal_ptr` (:3445), transient /
scope reclaim (`core_reclaim_tracked_object_locked`, :3461-3504), the RC
free path (:12747), or the closure free paths (:15876, :15936).

Top growth sources (call tree; stacks are only one Simple frame deep; rates
over 261 s):

| ~MB/min | Simple caller | allocator | note |
|---|---|---|---|
| 1.5 | `utf8.char_from_code` (85,654 live blocks) | array helper next to `rt_string_bytes` | the local `[u8]` scratch array (`utf8.spl:411`; 48 B header + 32 B data); local `[u8]` temporaries never released |
| 1.2 | `text_bytes.text_byte_buffer` (3,612) | same helper, ~1.4 KB each, plus an `rt_enum_new` wrapper | byte buffers from `external_text` / `file_session_read_bounded_fd` |
| 0.7 | (registry) | `calloc(cap+1, 8)`, cap 4096 (:3279) | the registry's own tables: 64 x 48 KB = `RT_CORE_IMMORTAL_SHARDS` 64 (:2408) |
| 0.6 | `_paint`, `cs_frame_rows`, `terminal_get_size`, `make_style`, `cs_a2ui_tick` | small (~40 B) block at `+0xb67294` | struct/tuple temporaries |
| 0.4 | `rt_string_bytes` <- `text_codepoints` | malloc | `[u8]` arrays |
| 0.25 | `_cs_fit_impl` | `rt_string_repeat` | padding text |
| 0.2 | `external_text`, `text_byte_buffer`, `file_read_borrowed_bytes` | `rt_enum_new` | Option/Result wrappers |
| 0.1 | `terminal_get_size`, `terminal_read_stdin_timeout` | `rt_tuple_new` | one tuple per 50 ms poll |

Only about 8.5k `rt_string_new` blocks are live, so text values are not the
main source. Local `[u8]` arrays, enum wrappers, tuples and struct temporaries
are never released or unregistered (the RC gaps listed above).

**Recommended next fix:**
1. Release or unregister local `[u8]` scratch arrays at scope end (start with
   `char_from_code` and `text_byte_buffer`).
2. Add scope-end drops for `rt_enum_new` / `rt_tuple_new` temporaries.
3. Then re-measure, keeping in mind that the registry blinds `leaks`.

### 2026-12-14: `[u8]` scratch arrays counted at stage 3 (`char_from_code`)

Cause: a `var b: [u8] = []` lowers to `rt_byte_array_new` and its pushes to
`rt_typed_bytes_u8_push` (packed bytes), not `rt_array_new` / `rt_array_push`.
Neither name was in the stage-3 sets, so the array was never an rc root
(`rt_rc_count` = -1). The push and the `rt_bytes_to_text` call were treated
as escapes. Fix (`rc_retain_v1.spl`):
- `rt_byte_array_new` is a fresh birth;
- `rt_typed_bytes_u8_push` is an array receiver (it stores an int byte);
- `rt_bytes_to_text` borrows its array. Its C (`runtime_native.c`,
  `runtime.c`) and Rust bodies all copy the bytes.

A byte-packed array has no rc children (`core_rc_child_count` is 0), so a
shallow release frees only the array.

Peak RSS at flag 3, `char_from_codepoint` loop, MallocScribble, output
unchanged:

| loop | before | after |
|---|---|---|
| ASCII 1M / 2M | 71.5 / 139 MB | 1.6 / 1.6 MB |
| U+4E2D 1M / 2M | 124 / 240 MB | 56 / 108 MB |

The CJK loop still leaks the `[i64]` that `utf8_encode_one` returns as an
array literal (~56 B/call). That gap is open. Spec:
`test/01_unit/compiler/mir/native_rc_level3_bytes_spec.spl`, fixture
`test/fixtures/native_rc_level3_bytes/main.spl`. With the old compiler the
fixture prints `born=-1`.

### 2026-12-14 (later): fresh `text?` from `rt_bytes_to_text` adopted at stage 3

**Attribution correction.** The CJK leak that remained after the `[u8]` fix
(about 50 B/call) came from the TEXT returned by `rt_bytes_to_text(..) ?? ""`.
The `[i64]` returned by `utf8_encode_one` was not the leak. Probes at flag 3
on the unpatched compiler:
- `utf8_encode_one` alone, its literal, and a caller indexing it: all flat at
  1.6 MB for 1M calls.
- `rt_bytes_to_text(b) ?? ""` alone: 53.3 / 101.5 MB for 1M / 2M calls,
  `rt_rc_count` = -1.

**Cause.** `f(..) ?? d` lowers to `t = f(..)`, `rt_is_some(t)` / `If`, then
`rt_unwrap_or_self(t)` and a `Copy` into the result in the Some block. The
extern is a Foreign-origin call, so the birth was never recognised as fresh.
`rt_is_some` and `rt_unwrap_or_self` were also treated as escapes, which
retained `t` permanently.

**Fix (`rc_retain_v1.spl`, stage 3 only).** `RCS_FRESH_OPTION_FNS` holds
`rt_bytes_to_text`. Its result is a fresh rc root
(`spl_text_from_utf8_strict` -> `rt_string_new`, the same as the
`rt_string_new` birth; nil and cached strings are refused by
`rt_rc_share_fresh_value`).

The root is adopted by the counted holder that the Some arm's
`rt_unwrap_or_self` result is copied into, but only when all of these hold:
- `t` has no other definition, and its only other reads are `rt_is_some`
  calls in the birth block, after the birth and before the unwrap;
- there is exactly one unwrap;
- the unwrap is in the birth block, or in a block whose only predecessor is
  the birth block, which ends in `If`. So it runs at most once per birth.

The `rt_is_some` / unwrap reads of an adopted birth do not retain. Every
other `rt_is_some` / `rt_unwrap_or_self` keeps its retain.

Peak RSS, MallocScribble + MallocGuardEdges, output unchanged:

| probe | before | after |
|---|---|---|
| `char_from_codepoint(0x4E2D..)` 1M / 2M | 52.9 / 101.8 MB | 1.7 / 1.7 MB |
| `rt_bytes_to_text(b) ?? ""` 1M / 2M | 53.3 / 101.5 MB | 1.7 / 1.6 MB |
| fixture (200k: coalesce through an overwritten holder + CJK) | 32.4 MB | 1.6 MB |

Flags 0 and 2 are unchanged (about 115 MB on the fixture). Spec:
`test/01_unit/compiler/mir/native_rc_level3_option_text_spec.spl`, fixture
`test/fixtures/native_rc_level3_option_text/main.spl`. With the old compiler
the fixture prints `born=-1`.

**Still open (diagnosed, not fixed):**
1. `text_byte_buffer`: 1.85 GB per 1M x 1400-byte buffers (`rt_rc_count` = -1).
   - Its `rt_byte_array_new` is a Foreign-origin call (an `extern fn` in
     `text_bytes.spl`), so `rcs_birth_of` (Runtime names only) misses it.
   - The `[u8]?` goes through `rt_is_none` + `rt_is_some` + an unwrap two
     blocks away.
   - The array then escapes as the payload of `Ok(..)` (`rt_enum_new`) and is
     returned. `rt_enum_new` interns boxes by payload and holds its payload
     permanently. A caller-side "drop the payload when the Result dies" rule
     is unsound while a callee may return a stored enum.
   - Freeing this needs enum boxes as rc roots in all three runtimes. That is
     the same work as source (3) (`rt_enum_new` / `rt_tuple_new` wrappers).

### 2026-12-14 (later): enum boxes are rc roots at stage 3; `text_byte_buffer` freed

Open item 1 above (`text_byte_buffer`, 1.85 GB / 1M x 1400-byte buffers) is
fixed at `SIMPLE_NATIVE_TEXT_RC=3`. Levels 0-2 are unchanged.

**Runtimes.**
- `runtime_native.c`: `rt_rc_share_fresh_value` now also admits an enum box.
  It refuses a box another holder may be handed
  (`core_rc_enum_box_private`): a unit-payload singleton, the interned box for
  its key, or a raw-f64 Some. Interning is not changed, so enum equality is
  unchanged. The first <=4096 interned boxes stay immortal and pin their
  payloads, which is a bounded cost. Release needed no change: the cascade
  already walks the enum payload as an rc-root child.
- `rt_enum_release_fresh` and `rt_enum_box_free` refuse an rc-rooted box, in
  C and in the Rust twin (`release_owned_enum_box`). Without that, a rooted box
  could be freed under its count.
- Rust twin (`rc_graph.rs`): `rt_rc_share_fresh_value` admits Enum and Tuple
  and refuses raw-f64 boxes. Rust never interns, so every box it builds is
  fresh.
- `runtime.c`: has no `rt_rc_*` lane (its weak `rt_enum_new` is a bare
  malloc), so it needs nothing.
- Selfchecks: `src/runtime/test/rt_rc_selfcheck.c` ("enum box roots") and
  `rc_graph_tests.rs::enum_box_root_releases_payload`.

**Pass (`rc_retain_v1.spl`, level 3 only).**
- `rt_enum_new`, `rt_enum_new_none` and `rt_tuple_new` are fresh births. Their
  word dest is a holder.
- Box readers borrow (`RCS_BOX_BORROWING_FNS_V3`). Payload or slot reads
  (`rt_enum_payload`, `rt_unwrap_*`, `rt_tuple_get`) are holders.
- `rt_tuple_set` stores its value.
- Explicit box frees mark their local freed.
- A user call's `Result` / enum result adopts the callee's Ret count.
- The payload argument is retained by the escape rule. That count is the
  box's, and the box's release cascade drops it.
- A local that is moved out of is never counted, because a release would read
  it after the move.
- `Nop` and the `ResultMatchSemantic` ghost witness are modelled. Before this,
  every function containing a `match` on a Result fell back to stage 1.
- The flat-option birth adoption now also covers the foreign
  `rt_byte_array_new` (`[u8]?`). The probes may be `rt_is_none`, `rt_is_some`
  or `rt_is_present`, through single-def copies, in blocks that run at most
  once per birth (`rcs_once_tree`). All of them must run before the single
  unwrap.
- `rt_array_data_ptr` borrows.

Peak RSS at flag 3, MallocScribble + MallocGuardEdges, output unchanged:

| probe | before | after |
|---|---|---|
| `text_byte_buffer(1400)` + match, 1M / 2M | 1806 / 3617 MB | 88 / 167 MB |
| `make(i) -> Result<[i64], text>` + match, 1M | (leaked the box and payload) | 2.5 MB |
| fixture `native_rc_level3_enum_box` (20k iterations) | 63 MB | 21 MB |

The remaining ~80 B per `text_byte_buffer` call is the `Capacity(..)`
struct argument and other struct temporaries. That is source (3) of the idle
table and is still open.

**Still open.**
- **Tuples built by value:** fixed 2026-12-15, see below.
- **Runtime-built tuples** (`terminal_get_size`, `rt_tuple_new` inside C) are
  not compiled births and stay unrooted.

Spec: `test/01_unit/compiler/mir/native_rc_level3_enum_box_spec.spl`.
Fixture: `test/fixtures/native_rc_level3_enum_box/main.spl`, which covers:
- more than 4096 boxes;
- a box stored in an array and in a struct field;
- a match binding that outlives its box;
- the Err path;
- the same payload boxed twice;
- `Some(3) == Some(3)`;
- a tuple destructure.

Review fixes (Fable review):
- A moved-out holder still retains at def. It leaks rather than dangles.
- `rt_array_data_ptr` is borrowed only when its result is used purely for
  comparison (`rcs_compare_only`).
- The flat-option adoption is skipped when the generic birth path already
  shared the birth.

All eight `native_rc_*` fixtures print their spec outputs under
MallocScribble + MallocGuardEdges.

### 2026-12-15: by-value tuples dropped at stage 3

Fixed at `SIMPLE_NATIVE_TEXT_RC=3`. Levels 0-2 are unchanged.

A by-value tuple is an `Aggregate` lowered to an `rt_alloc` block of words.
The builder retains each stored slot, so each text slot holds one count that
nothing released, and the block itself was never freed. The rsf scalar-tuple
arm did not catch the `val (w, h) = sz(i)` destructure either: 80 B per call.

- `returned_struct_free_v1.spl`: `compute_fresh_rc_tuple_returns_v1` (level 3
  only) records the same-module functions whose every result is a tuple
  literal (`fresh_rc_tuple_returns`, link name -> arity).
- `rc_retain_v1.spl` (`rcs_tuple_drops`): the pass drops a fresh tuple block
  when it is
  - a local tuple `Aggregate`, or the result of such a callee;
  - single-def, and read only by `GetField` and single-def copies, all later
    in its birth block (never returned, stored, passed or moved elsewhere);
  - and every `GetField` of a counted slot lands in a counted holder.
  After the last read it releases each text/array slot and calls `rt_free`.
  Anything else keeps the old leak rather than risk a dangling slot.
- The pass stands down (`tuples_ok`) where the rsf pass does: transient-scope
  control, async, suspension, try/catch, and lifted lambdas.

Peak RSS at flag 3, MallocScribble + MallocGuardEdges, output unchanged:

| probe | before | after |
|---|---|---|
| `val (x, y) = pair(i)` (text, text), 1M / 2M | 237.6 MB / - | 1.7 / 1.7 MB |
| `val (w, h) = sz(i)` (i64, i64), 1M | 80.9 MB | 1.5 MB |
| fixture `native_rc_level3_tuple` (20k iterations) | 27.8 MB (flag 0) | 20.5 MB |

Spec: `test/01_unit/compiler/mir/native_rc_level3_tuple_spec.spl`. Fixture:
`test/fixtures/native_rc_level3_tuple/main.spl` covers `(i64, text)`, a slot
read twice and a slot never read, a local tuple literal, an `id(t)`
passthrough, a tuple returned through two calls, tuples stored in an array, a
reassigned `var` tuple, and an early return inside the loop.

**Still open.**
- Struct temporaries (`Capacity(..)` in `text_byte_buffer`, ~80 B/call).
- Runtime-built tuples (`terminal_get_size`).
- ~~Cross-module tuple callees~~: fixed 2026-12-17, see below.

### 2026-12-15 (later): runtime-built terminal-size tuple no longer allocated per call (C runtime)

Closes the `terminal_get_size` half of the `rt_tuple_new` row of the 2026-12-14
idle table (one tuple per 50 ms poll) for the C runtime. The other caller named
in that row, `terminal_read_stdin_timeout`, is not touched here. The fix does not
depend on `SIMPLE_NATIVE_TEXT_RC` by construction; it was measured only with the
flag unset, on rc.76. The fresh-text class was already closed at flag 3 (to_string 1M:
54.9 -> 1.6 MB, 2026-12-13); compiled by-value tuples at flag 3 (above).

- **Cause.** `rt_terminal_get_size` (`runtime_terminal.c`) built a new
  registered tuple on every call. Its caller is a Foreign-origin `extern fn`,
  so the stage-3 pass never sees it as a birth (`rcr_callee_name` answers
  `""` for a non-Runtime origin) and nothing freed it. A free in
  `terminal.spl` is not possible: the interpreter's `rt_array_free_fn` sends a
  `Value::Tuple` to `as_int()?` and would fail every interpreted TUI entry.
- **Fix.** `rt_terminal_size_tuple` keeps the thread's last tuple and returns
  it again while cols/rows are unchanged. The tuple is never mutated after
  birth, and a resize births a new one without touching the old. A tuple born
  under a transient-scope or session owner
  (`rt_allocation_owner_identity_v1() != 0`) is returned but never cached,
  because that owner reclaims it.
- **Liveness guard (review follow-up).** Before reuse, the cached handle must
  - still be a registered 2-tuple (`rt_tuple_len`, which answers -1 for a freed
    handle);
  - not be an rc root (`rt_rc_count` < 0), because after an rc share a later
    release would free it under the next caller;
  - still hold this size.

  Otherwise a fresh tuple is born. The selfcheck covers share-then-call and
  share + release-then-call. With the first two conditions removed it exits 1:
  the rooted handle is handed out again.
- `test/05_perf/io/io_runtime_selfcheck_and_bench.c` links
  `runtime_terminal.c` against hand stubs. It gains stubs for the 4 new
  undefined symbols (`rt_allocation_owner_identity_v1`, `rt_tuple_len`,
  `rt_tuple_get`, `rt_rc_count`), the full `llvm-nm -u` delta against
  `release/1.0.0` apart from the Windows-only `_tls_index`.
- **Selfcheck:** `src/runtime/test/rt_terminal_size_selfcheck.c`. Windows
  build: llvm-mingw clang 23 (`C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64`),
  with the 47 runtime sources native-build links plus
  `-DSIMPLE_RUNTIME_MEMORY_OWNER=1 -DSIMPLE_CORE_C_STANDALONE=1
  -DSIMPLE_RUNTIME_DYNLOAD_OWNER=1`.
  - Before the fix: exit 1. 10,000 calls grew the heap registry 1 -> 10001,
    and every call returned a new handle.
  - After the fix: exit 0, `SELFCHECK PASSED (0 failures)`, registry 1 -> 1.
  - Mutation (cache even a scope-owned tuple): exit 1. The first call after
    the scope gets a reclaimed handle (`rejected invalid array handle`).
- **End to end** (Windows x86_64; compiler
  `bin/release/bootstrap-rc-1.0.0-rc.76/simple.exe`, sha256 prefix
  `63bce82fe6d8de8f`). `native-build --backend llvm` compiles the runtime from the
  worktree's `src/runtime`, so no compiler redeploy is needed. Probe: 1M
  `val size = rt_terminal_get_size()` reads in a `while` loop, peak job
  memory measured by a Job Object:

  | build | peak |
  |---|---|
  | before | 117 / 118 MB |
  | after | `peak_job_mb=0` (Job Object peak, whole MB, rounded down) |

**New finding, not fixed here.** In the same probe the native reads return the
tuple's HEADER words, not its slots: `size[0]=258 size[1]=2`, and the
destructure `val (c, r)` gives the same. With stdout piped the expected values
are 80x24. `rt_terminal_get_size` is still on the unrouted list of
`runtime_tuple_result_facade`, so MIR reads it with raw `GetField`. This was measured on rc.76 with a probe that declares the extern in its own
file. The deployed `cs` and the current compiler are unverified, but they
would see a 258x2 terminal if they lower the same way. See
`native_tuple_returning_externs_without_facade_2026-11-15.md`. The fix there
is a facade entry plus a raw-block C owner, and it needs a compiler redeploy.

**Twins (2026-12-15, later still; by construction, unexecuted).** Both twins
built a permanent tuple per call (no scope/session owner = never freed), so the
same cache was applied. No twin was built into a binary or measured.
- Rust seed runtime, `rt_term_get_size` (`env_process.rs`; `rt_terminal_get_size`
  delegates to it): a `thread_local!` `Cell` holds the last permanent tuple and
  reuses it under the same guard as C (`rt_tuple_len == 2`, which is -1 for an
  unregistered handle; `rt_rc_count < 0`; both slots equal this size). Only a
  birth with `rt_allocation_owner_identity_v1() == 0` is cached. Evidence:
  `cargo check -p simple-runtime` only.
- Pure-Simple core, `rt_terminal_get_size` (`core_terminal.spl`): a module
  `var` holds the last permanent tuple; reuse needs `rt_array_len == 2` (0 for
  an unregistered handle) and both slots equal. Differences from C, stated:
  the `var` is process-global, not thread-local, so a cross-thread read CAN
  pass and share the handle between threads (safe only because the cached
  tuple is permanent and never mutated), and there is no rc-root
  check, because `simple_core` defines no rc-share (`rt_rc_count` exists only
  in `runtime_native.c`). If a hosted lane can rc-share a simple_core tuple,
  that check must be added. Evidence: none (not compiled).
- The interpreter's `rt_terminal_get_size` (`interpreter_extern`) returns an
  owned `Value::Tuple`, managed by the interpreter: no leak, unchanged.

**Still open.**
- Executed evidence for both twins (selfcheck or RSS probe).
- The selfcheck is not yet wired into
  `build-core-c-bootstrap-runtime-capsule.shs`.
- Struct temporaries and cross-module tuple callees (above).

### 2026-12-16: shard reopened for the native AOT lane (lane BF, Fable ruling D1)

`db/caret_cs_jit_lane_never_frees_rss_growth_2026-11-14.sdn` said `closed`
(batch migration of 2026-12-11), which disagreed with this record's
REOPENED status of 2026-12-12. The shard is now `open`, rescoped to the native
AOT LLVM lane; its `bug_closure` row is removed. The seed hybrid-JIT half
stays fixed. Re-verified on Linux x86_64 with Rust seed `bin/local/simple`
(sha256 `8fa24ec3f70f7103…`): `jit_caret_string_rss_repro_spec` 2/2,
`jit_caret_string_reclaim_prevention_spec` 2/2. Live `cs` RSS was not measured
in this lane. Not claimed: another session works the native lane.

### 2026-12-17: indexed `[u8]` reads borrow the array at stage 3 (`char_from_code`)

Fixed at `SIMPLE_NATIVE_TEXT_RC=3`. Levels 0-2 are unchanged.

`char_from_code` (`std.common.char_from_code_pure`) still leaked ~113 B per
call after the `[u8]` scratch fix above. The leaking value was the scratch
`[u8]` itself, not the `Result`, the issue value or the produced text. `b[i]`
on a `[u8]` lowers to `rt_bytes_u8_at`, which was in no stage-3 set, so the
read counted as an escape: the array took one extra retain per read site and
was never freed. `validate_utf8_bytes_located_v1` reads `data[i]`, so every
call leaked its buffer. The earlier fixture only pushed bytes and never read
one, which is why it missed this.

- `rc_retain_v1.spl`: `rt_bytes_u8_at` joins `RCS_ARRAY_RECEIVER_FNS`. Both
  bodies only read a byte and return an integer (`runtime_native.c`, Rust
  `collections.rs`; `runtime.c` has no definition). It stays out of
  `RCS_ARRAY_ELEMENT_OUT_FNS`: the result is not a holder.

Peak RSS at flag 3, 200k / 2M iterations, macOS arm64:

| probe | before | after |
|---|---|---|
| `char_from_code(65 + i % 26)` loop | 29.1 / 232.4 MB | 1.85 / 1.85 MB |
| `validated_utf8_bytes_to_text_linear` | 29.3 / 210.7 MB | 1.88 / 1.88 MB |
| `validate_utf8_bytes_located_v1` only | 28.5 / 174.8 MB | 1.72 / 1.74 MB |
| push then `buf[0].to_i64()` | 29.3 / 185.3 MB | 1.67 / 1.69 MB |

Spec: `test/01_unit/compiler/mir/native_rc_level3_bytes_read_spec.spl`.
Fixture: `test/fixtures/native_rc_level3_bytes_read/main.spl` (prints
`before=2 after=4` on the old compiler and `before=2 after=2` on the new
one). It covers reads in the caller, through a parameter and in a loop, an
array read then returned or stored, 1- to 4-byte code points, and a malformed
input on the `Err` path. All seven `native_rc_level3*` fixtures match their
spec output under MallocScribble + MallocGuardEdges on a Stage 2 compiler
built from this change.

Still slow: the 2M `char_from_code` loop takes 6.7 s at flag 3 against 1.5 s
at flag 0 (filed separately).


### 2026-12-17: cross-module tuple callees dropped at stage 3

The fresh-tuple set was computed per module (`compute_fresh_struct_returns_v1`
resets it), and the entry module lowers before the modules it imports, so a
destructured `xpair(i)` from another module leaked its block and slots.

- `prescan_fresh_rc_tuple_returns_v1` (`returned_struct_free_v1.spl`, called
  from `prescan_module_struct_names`) runs the same analysis for every module
  of the closure before any module lowers. It swaps in that module's own
  symbol table and module id, and honours its stand-downs (aop, mock,
  verification capture, `free_returned_structs`). The facts live in
  `xmod_fresh_rc_tuple_returns`, which is never reset per module.
- `compute_fresh_rc_tuple_returns_v1` merges them. A link name whose analysis
  failed in any module (`xmod_rc_tuple_bad`) or locally is never admitted.
- The opt-in prelower object cache (`SIMPLE_NATIVE_PRELOWER_CACHE=1`) keys
  most dependencies on their interface only, but the caller's object now
  depends on a callee's body. It is refused at flag 3
  (`driver_native_prelower_build_admissible_v1`). The default post-MIR cache
  keys on the caller's lowered MIR, so it already sees the change.
- Covers the whole-closure MIR lanes. The PM3 unit lane resolves imports
  through surfaces with no HIR, so it still leaks there.

Peak RSS at flag 3, `val (x, y) = xpair(i)` with `xpair` in another module:

| iterations | before | after |
|---|---|---|
| 200k | 57.9 MB | 1.80 MB |
| 2M | 352.0 MB | 1.79 MB |

Spec: `test/01_unit/compiler/mir/native_rc_level3_tuple_xmod_spec.spl`.
Fixture: `test/fixtures/native_rc_level3_tuple_xmod/` (`main.spl` +
`provider.spl`). Besides the fresh callees it keeps a passthrough `xid`, a
callee with one non-literal branch, a callee returning a module-level tuple,
and a same-named non-fresh local `twin` alive. Its output is identical at
flags 0 and 3. All eight `native_rc_level3*` fixtures pass under
MallocScribble + MallocGuardEdges on a Stage 2 compiler built from this
change.


### 2026-12-17: unbound value-struct literal arguments freed at stage 3

Fixed at `SIMPLE_NATIVE_TEXT_RC=3`. Levels 0-2 are unchanged.

An unbound value-struct literal passed directly as a positional argument (`use_cap(Cap(value: i))` or `copy_cap(Cap(value: 1), 2)`) allocates an `rt_alloc` `Aggregate` block (~80 B/call) that neither `scan_literal_struct_let_v1` (named `Let` locals only) nor `release_struct_arg_temps_v1` (call-returned struct temps only) freed.

- `mir_lowering_types.spl` / `function_lowering.spl`: added `lit_arg_temp_enabled` (saved/restored across nested bodies).
- `returned_struct_free_v1.spl`: `compute_struct_return_releases_v1` enables `lit_arg_temp_enabled` only when `SIMPLE_NATIVE_TEXT_RC=3` and the function passes `fn_temp_ok` (no suspension, async, GPU kernel, try/catch, or transient scope control). `release_literal_arg_temps_v1` frees the outer `rt_alloc` block (`emit_guarded_struct_free_v1`) right after a plain direct positional call when the callee position is in `literal_lend_params` with matching layout and the literal's own `Aggregate` register appears once in the call operands.
- `switch_operators_calls.spl`: records direct positional struct-literal arguments via `rsf_fresh_ctor_layout_key_v1` and `last_literal_object_local == arg_local.id`, then calls `release_literal_arg_temps_v1` after the call.

Peak RSS on macOS arm64 (`test/fixtures/native_rc_level3_struct_temp/main.spl`, 200k warmup + 1.8M measured iterations, `MallocScribble=1 MallocGuardEdges=1`, Stage 2 compiler built from `cfd654d652e` vs baseline Stage 2 compiler built from `89d92a474735`):

| build | output | max RSS |
|---|---|---|
| baseline (`SIMPLE_NATIVE_TEXT_RC=3`) | `s1=20001100000 s2=1620009900000 bad=0 ksum=5550 first=5 flat=0` | 318.2 MiB (`333,627,392` B) |
| fixed (`SIMPLE_NATIVE_TEXT_RC=3`) | `s1=20001100000 s2=1620009900000 bad=0 ksum=5550 first=5 flat=1` | 1.70 MiB (`1,785,856` B) |
| fixed (`SIMPLE_NATIVE_TEXT_RC=0`) | `s1=20001100000 s2=1620009900000 bad=0 ksum=5550 first=5 flat=0` | 318.6 MiB (`334,069,760` B) |

Spec: `test/01_unit/compiler/mir/native_rc_level3_struct_temp_spec.spl` (1/1 PASS against the Stage 2 compiler). The 10 existing `native_rc_level3*` / `native_rc_*` fixtures also match their expected output with `bad=0` under `MallocScribble=1 MallocGuardEdges=1` on the fixed Stage 2 compiler.

Honest boundaries (remain open):
- `std.common.types.Capacity` used by `text_byte_buffer(Capacity(...))` is `unit Capacity: i64` (a plain integer, not a struct), so any remaining growth in `text_byte_buffer` is a separate non-struct site and stays open.
- Nested inner struct literal fields (`Outer(inner: Cap(..))`), `Aggregate`-retained `text`/array fields, named-argument/generic calls, and cross-module callees stay conservative and are not freed by this pass.


### 2026-12-17 (follow-up): nested struct literals, RC fields, leaf-borrow lends, and cross-module callees dropped at stage 3

Follow-up on PR `#18043`, closing four remaining gaps under `SIMPLE_NATIVE_TEXT_RC=3` (levels 0–2 remain unchanged):

- **RC-counted fields of freed struct blocks (`returned_struct_free_v1.spl`, `function_lowering.spl`):** Added `rsf_effective_struct_layout_v1`, `rsf_rc3_counted_field_indices_v1` (admitting only `Str`, `Array`, `Slice`, `Optional`, `Result`, and `Named` enums — never scalars, inner structs, classes, tuples, or type params), and `emit_guarded_literal_struct_free_rc3_v1` so both unbound literal temporaries and entry-copy struct parameter frees (`emit_param_copy_frees_v1`, plus `literal_struct_release_syms` in `emit_object_release_body_v1`) emit `GetField` + `rt_rc_release_value` on RC-counted fields before `rt_free`.
- **Entry-copy struct params lending bare to leaf borrows (`returned_struct_free_v1.spl`):** Added `rsf_compute_leaf_borrow_params_v1`; exempts bare positional lends to `leaf_borrows` (including `xmod_literal_lend_params`) in `compute_entry_copy_params_v1` / `rsf_param_mentions_private_v1` and validates them in `rsf_param_copy_exit_plan_v1` / `confirm_param_copy_lends_v1` (e.g. `copy_cap(Cap(value: 1), 2)` calling `use_cap(c)`).
- **Nested inline struct literal fields (`returned_struct_free_v1.spl`, `switch_operators_calls.spl`):** Collected `lit_temp_inners` via `rsf_leaf_inner_indices_v1` and freed nested literal value-struct blocks recursively with `emit_guarded_literal_struct_free_rc3_v1` (intersected with `rsf_entry_copy_inner_tree_v1`).
- **Cross-module `literal_lend_params` closure (`mir_lowering_types.spl`, `returned_struct_free_v1.spl`, `driver_pipeline_lowering.spl`):** Added `prescan_literal_lend_closure_v1` (called after `prescan_module_struct_names`) populating `xmod_literal_lend_params` and `xmod_literal_lend_bad` before any module lowers, merged into `compute_literal_lend_params_v1`. Also updated `transient_owner.spl` to promote `current_module_path`, `current_module_path_owner`, `lit_arg_temp_enabled`, `xmod_literal_lend_params`, and `xmod_literal_lend_bad`.

Peak RSS on macOS arm64 (`test/fixtures/native_rc_level3_struct_temp/main.spl` + `provider.spl`, 200k warmup + 1.8M measured iterations covering `use_cap`, `name_len`, `copy_cap`, `outer_k`, `xuse_cap`, `xcopy_cap`, `xname_len`, and `xkeep_cap`, `MallocScribble=1 MallocGuardEdges=1`, Stage 2 compiler built from `stage2-sttmp-v2` vs pinned `#18043`-era Stage 2 compiler built from `cfd654d652e4`):

| build | output | max RSS |
|---|---|---|
| baseline (`cfd654d652e4`, `SIMPLE_NATIVE_TEXT_RC=3`) | `s1=40005400000 s2=3240048600000 bad=0 ksum=5550 first=5 flat=0` | 1,212.4 MiB (`1,271,316,480` B) |
| fixed (`stage2-sttmp-v2`, `SIMPLE_NATIVE_TEXT_RC=3`) | `s1=40005400000 s2=3240048600000 bad=0 ksum=5550 first=5 flat=1` | 1.64 MiB (`1,720,320` B) |
| fixed (`stage2-sttmp-v2`, `SIMPLE_NATIVE_TEXT_RC=0`) | `s1=40005400000 s2=3240048600000 bad=0 ksum=5550 first=5 flat=0` | 1,273.1 MiB (`1,334,984,704` B) |

Spec: `test/01_unit/compiler/mir/native_rc_level3_struct_temp_spec.spl` (1/1 PASS via `simple test --no-db`). All 11 sibling `native_rc_*` fixtures also pass with exact expected output (`build=0`, `run=0`) under `MallocScribble=1 MallocGuardEdges=1` on `stage2-sttmp-v2`.

Honest boundaries (remain open):
- Named-argument calls (`use_cap(c: Cap(value: i))`) and generic calls (`id(Cap(...))`) still stay conservative and keep their temporary struct blocks alive.
- `std.common.types.Capacity` remains `unit Capacity: i64` (non-struct integer unit).

### 2026-12-18: Linux aarch64 `$STAGE2` verification, `cs` render probe, and named-argument struct literal temps (lane L5)

- **Baseline Linux aarch64 `$STAGE2` (`ae468adb008329f4`) native RC specs:**
  - `test/01_unit/compiler/mir/native_rc_level3_spec.spl`: `1/1 PASS`
  - `test/01_unit/compiler/mir/native_rc_level3_tuple_spec.spl`: `1/1 PASS`
  - `test/01_unit/compiler/mir/native_rc_level3_tuple_xmod_spec.spl`: `1/1 PASS`
  - `test/01_unit/compiler/mir/native_rc_level3_struct_temp_spec.spl`: `1/1 PASS` (`59.1s` sequential; timed out at 360s when 4 `native-build` processes ran in parallel)
  - `test/01_unit/compiler/mir/native_rc_level3_gaps_spec.spl`: `1/1 PASS`
- **Representative `cs_main` render+text+frame probe (`cs_sim`, 2k warmup + 20k measured frames, native AOT LLVM via `$STAGE2`):**
  - `SIMPLE_NATIVE_TEXT_RC=3`: `rc=0`, `dt=66.11s`, `peak_kib=132,012`, `r1_kib=13,748`, `r2_kib=132,640`, **`delta_kib=118,892`** (~`6.09 KB/frame`), `a1=4512454 a2=45120454 rows=24`
  - `SIMPLE_NATIVE_TEXT_RC=0`: `rc=0`, `dt=31.66s`, `peak_kib=4,715,248`, `r1_kib=448,032`, `r2_kib=4,715,856`, **`delta_kib=4,267,824`** (~`218.5 KB/frame`), `a1=4512454 a2=45120454 rows=24`
  - Stage-3 RC reduces render-loop RSS growth by **35.9x**, but ~`6.09 KB/frame` growth remains (alongside `terminal_read_stdin_timeout` `[u8]` allocations in `cs_main.spl`), so `cs` is not flat RSS yet.
- **Named-argument value-struct literal temp reclamation (`SIMPLE_NATIVE_TEXT_RC=3`):**
  - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`: when `is_direct` and `named_slots.len() == args.len()` (with `call_type_args.len() == 0` and `self.lit_arg_temp_enabled`), record literal struct temporaries at `current_arg_index` (resolved callee parameter slot from `named_slots`) instead of source position.
  - `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`: in `release_literal_arg_temps_v1`, lift the `named_probe.has_name` early exit and validate `flags.len() == operands.len() and operands.len() >= args.len()` so reordered and omitted-default named calls match `literal_lend_params` per callee slot while still requiring exact `Aggregate` register identity and `uses == 1` across the lowered `Call` operands.
  - Regression spec `test/01_unit/compiler/50.mir/named_literal_arg_temp_free_spec.spl`: `2/2 PASS` (covers `use_cap(c: Cap(...))`, out-of-order `two_caps(b: ..., a: ...)`, omitted-default `with_default(c: ...)`, nested `outer_k(o: Outer(...))`, RC-fielded `name_len(x: Named(...))`, plus `mut` / escaping / generic negatives and `RC=0` off); `test/01_unit/compiler/50.mir/returned_struct_arg_temp_free_spec.spl`: `16/16 PASS`.
  - Status stays `open` (`verification_pending` for native binary execution of the `.spl` compiler fix until a fresh Stage-2 rebuild, and non-flat `cs_sim` / `terminal_read_stdin_timeout` `[u8]` / generic `id(Cap(...))` boundaries remain open).

### 2026-12-20: Stage-3 fresh stdin/bytes/join/char births and read-only text borrowing

- **Changes (`src/compiler/50.mir/array_move/rc_retain_v1.spl`, Neon-reviewed):**
  - Added `RCS_FOREIGN_FRESH_FNS_V3 = ["rt_stdin_read_timeout_v1"]` matched via `rcs_extern_name(func_op)` in `rcs_birth_of` so foreign `extern fn rt_stdin_read_timeout_v1` (`runtime_core_io_exports.c` always returns `rt_array_new(0)` or `core_io_bytes_to_array`) is shared and adopted at `SIMPLE_NATIVE_TEXT_RC=3` without altering `rt_byte_array_new`'s `[u8]?` foreign option path.
  - Added `"rt_string_bytes"`, `"rt_array_join_any"`, and `"rt_char_from_code"` to `RCS_FRESH_FNS_V3` (each audited against `runtime_native.c` / Rust `collections.rs` to unconditionally return a fresh array/string or process-shared empty string).
  - Added 20 audited read-only text calls to `RCS_BORROWING_FNS`: `rt_term_write`, `rt_string_bytes`, `rt_string_chars`, `rt_string_split`, `rt_string_starts_with`, `rt_string_ends_with`, `rt_string_contains`, `rt_string_find`, `rt_string_index_of`, `rt_text_find`, `rt_string_count`, `rt_string_byte_at`, `rt_string_char_code_at`, `rt_string_trim`, `rt_string_trim_start`, `rt_string_trim_end`, `rt_string_to_lower`, `rt_string_to_upper`, `rt_text_to_lower_ascii`, `rt_text_to_upper_ascii`.
  - **Neon review exclusions (kept conservatively escaping and non-fresh):** `rt_string_split_limit` (`runtime_native.c:8394-8398` stores `value` directly when `limit == 1`), `rt_string_replace` (`runtime_native.c:10258,10265` may return `value` directly), `rt_string_trim_start_matches` / `rt_string_trim_end_matches` (`runtime_native.c:9165,9170,9178,9183` may return `value` directly), plus `rt_slice` and `rt_slice_text_bytes`.
- **Regression spec:** `test/01_unit/compiler/50.mir/rc_stage3_fresh_and_borrowing_text_spec.spl`.
- **Observed Windows `x86_64` verification (honest boundary):**
  - `stage4-current` (Dec-16 binary) parsed, resolved, and HIR-lowered all `413/413` modules with `0` errors (`succeeded=413 failed=0`, including `rc_retain_v1.spl` and `rc_stage3_fresh_and_borrowing_text_spec.spl`), then crashed post-HIR with `-1073741819` (`0xC0000005`, `elapsed_ms=609000`).
  - Scratch `rc.76 native-build` probe refused immediately by `SCV-E-ADMISSION` (`entry and --source dirs must live under the git checkout root C:/dev/simple`, `PROBE_BUILD_RC=1`).
- **Status:** Remains `open` pending rebuilt Stage-2/3/4 native execution of `rc_stage3_fresh_and_borrowing_text_spec.spl` and `cs_sim`/`cs_main` RSS re-measurement.

### 2026-12-22: user-call array consumed by `rt_array_free` no longer double-counted (goal-cjit, Linux aarch64)

- **Probe method.** A full `cs_main` native build did not finish within 30 min on this host (HIR 111/1378 modules), so leak classes were isolated with standalone micro probes built by a Stage 2 copy (s2w6, includes the 12-18 and 12-20 changes) at `SIMPLE_NATIVE_TEXT_RC=3`, each printing its own `VmHWM`. Bytes/call = (HWM at 100k - HWM at 20k) / 80k.
- **Fixed class: `val a = user_fn(); ...; rt_array_free(a)`** (634 B/call for a 40-element `[i64]`). The callee returns the array with one Ret count, the Copy into the named holder retained it again (rc 2), and `rt_array_free` only decrements a count above 1 and refuses, so the whole array leaked. `rc_text_release_v1` (`src/compiler/50.mir/array_move/rc_retain_v1.spl`) now lets the single-use pass-through chain of a stage-3 user-call array birth that an explicit `rt_array_free` consumes adopt the callee count. It applies only at level 3 and only to non-`rt_*` callees, so it can never free more than RC=0 already does.
  - Native evidence (hand-patched IR: that one retain removed, same objects relinked): 500k calls, `VmHWM` 68,740 kB -> 1,392 kB (20k 3,904 -> 1,376; 100k 15,904 -> 1,388).
  - Spec: `test/01_unit/compiler/50.mir/rc_stage3_user_array_explicit_free_spec.spl`, 4/4 on the seed. Its positive case fails without the fix.
- **Still open (micro-probe bytes/call):**
  - **Returned accumulator `var` (not fixed).** When the old value is `rt_string_free`-d on overwrite, the final value is never made an rc root, so the caller's release is a no-op: `var r = ""; r = "{r}ab"; r` 54; `_cs_fit_impl`-shaped `cs_fit` 332; `styled` / `style_to_ansi` 260. Sharing at `Ret` is unsafe without proving that the value is not also held unrooted elsewhere.
  - **Other classes.** `text_codepoints(line).len()` unbound leaks 152, a different class that has not been classified. `make_style` + `styled` leaks 472.
- **Status:** stays `open`. Native execution of the compiler fix is pending a Stage 2 rebuild that includes it, followed by `cs` re-measurement.

### 2026-12-22 (lane L1): `text_codepoints(line).len()` per-byte retain leak and `make_style`/`styled` struct temporary leaks fixed at stage 3

- **Classified and fixed two `SIMPLE_NATIVE_TEXT_RC=3` leak classes (levels 0–2 unchanged):**
  1. **Unbound `text_codepoints(line).len()` (152 B/call) & untyped `.len()` (`src/compiler/50.mir/array_move/rc_retain_v1.spl`):**
     - Root cause: pure-Simple MIR lowers `s.byte_at(i)` (inside `utf8.text_codepoints`'s hot byte loop) and `s.char_code_at(i)` / `s.ord()` to `MirCallOrigin.Runtime` calls `__simple_rt_string_byte_at` and `__simple_rt_string_char_code_at` (not `rt_string_byte_at` / `rt_string_char_code_at`), and lowers unresolved/untyped `.len()` to `rt_len`. Because none of those three C symbols were recognized as read-only borrows in `rcs_escaping_values`, every `s.byte_at(i)` in `text_codepoints(line)` emitted an unbalanced `rt_rc_retain_value(s)` (pinning `line`'s `RtCoreString` + `RtCoreRcNode` forever at ~152 B/call), and `rt_len` on an unbound array temp emitted an extra `rt_rc_retain_value` (`rc` 1 -> 2, leaving `rc` 1 after exit release).
     - Fix: added `rcs_borrowing_v3` admitting `__simple_rt_string_byte_at`, `__simple_rt_string_char_code_at`, and `rt_len` as read-only borrows at `level >= 3` (all three audited across `runtime_native.c`, Rust `collections.rs`, and `simple_core/core_string.spl`), and allowed `rt_len` in `rcs_clean_use` so local clean arrays keep their clean-slot ownership across `rt_len`.
  2. **Cross-module & `val`-lent `make_style` + `styled` value-struct temporaries (212 B/call delta = 472 - 260, `Style` + 2 `RgbColor` blocks; `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`):**
     - Root cause: `compute_fresh_struct_returns_v1` and `compute_fresh_inner_fields_v1` were per-module only, so cross-module callers importing `make_style` and `styled` from `std.nogc_sync_mut.tui.style` never saw `make_style` in `fresh_struct_returns` / `fresh_inner_fields`; `release_struct_arg_temps_v1` checked `entry_copy_params` rather than `literal_lend_params` (missing cross-module `xmod_literal_lend_params` and read-only leaf borrows, and omitting `rt_rc_release_value` on RC-counted struct fields); and `compute_struct_return_releases_v1` required `bare == 0` on `val s = make_style(...)` instead of admitting confirmed lends (`bare == lends` in `literal_lend_params`, the `cs_dashboard.spl` `val header_style = make_style(...); styled(..., header_style)` pattern).
     - Fix (strictly gated on `SIMPLE_NATIVE_TEXT_RC=3`): extended `prescan_literal_lend_closure_v1` pass 2 to record cross-module `fresh_struct_returns` + `fresh_inner_fields` (excluding duplicate or AOP/mock-poisoned links) and merged them in `compute_fresh_struct_returns_v1`; enabled `release_struct_arg_temps_v1` against `literal_lend_params` with `emit_guarded_literal_struct_free_rc3_v1` (releasing RC-counted fields + inner blocks + outer block); and allowed `val s = make_style(...)` in `compute_struct_return_releases_v1` to lend to `literal_lend_params` with lowering-time confirmation via `param_copy_lends_confirmed_v1`. Returned, aliased, `mut`, stashed, generic, and lambda-captured values remain conservatively unfreed.
- **Verification (MIR unit specs):**
  - `test/01_unit/compiler/50.mir/rc_stage3_codepoints_and_style_temp_free_spec.spl`: `5/5 PASS`
  - `test/01_unit/compiler/50.mir/returned_struct_arg_temp_free_spec.spl`, `rc_stage3_user_array_explicit_free_spec.spl`, `rc_stage3_fresh_and_borrowing_text_spec.spl`, `named_literal_arg_temp_free_spec.spl`: all PASS.
- **Status:** Remains `open` honestly: merged in PR `#19464` (`f44a9429e0d`, head `2b8911c1b6d`, Neon `APPROVE_FOR_LAND`); returned-accumulator `var` strings (`style_to_ansi` `var result`, `_cs_fit_impl`) are intentionally untouched without a full alias proof, and native `cs_main` RSS re-measurement requires a Stage-2 compiler rebuild containing these `.spl` MIR fixes.

### 2026-12-22: Stage-3 returned `var` string accumulator `Ret` sharing (`SIMPLE_NATIVE_TEXT_RC=3`)

- **Change (`src/compiler/50.mir/array_move/rc_retain_v1.spl`, levels 0–2 unchanged):**
  - Added private `rcs_fresh_only_ret_strings` and `rcs_freed_after_last_def_in_block` helpers (no public API change).
  - At `Ret(r)` (`level >= 3`), when `r` is explicitly freed on overwrite (`freed.contains(r)`), not moved/counted/arg, non-array, whose entire definition and alias closure originates only from `Const(Str/Zero)` or proven-fresh string births (`RCS_FRESH_FNS`, `rt_strcat_tagged`, `rt_string_new`, `rt_array_join_any`, `rt_char_from_code`, `rt_interp_cstr`) with zero escaping uses and no post-def free in the returning block, emit `rt_rc_share_fresh_value(r)` instead of the no-op `rt_rc_retain_value(r)`.
- **Verification (Rust seed interpreter):**
  - New `test/01_unit/compiler/50.mir/rc_stage3_returned_var_accum_spec.spl`: **8/8 PASS** (simple overwrite, `_cs_fit_impl`-shaped loop, multi-branch const/concat, plus param-fed, user-call-fed, `StoreGlobal`-escaping, freed-after-last-def, and `level == 2` negatives).
  - Sibling specs: `rc_stage3_codepoints_and_style_temp_free_spec.spl` **5/5**, `rc_stage3_user_array_explicit_free_spec.spl` **4/4**, `rc_stage3_fresh_and_borrowing_text_spec.spl` **5/5**, `named_literal_arg_temp_free_spec.spl` **2/2**, `returned_struct_arg_temp_free_spec.spl` **16/16 PASS**.
- Status stays **`open`** honestly pending a rebuilt Stage-2/3/4 binary and `cs_main` RSS re-measurement.

### 2026-12-22: Stage-3 text accumulators counted from birth (`SIMPLE_NATIVE_TEXT_RC=3`, follow-up to the `Ret` sharing above)

- `src/compiler/50.mir/array_move/rc_retain_v1.spl`, level 3 only: the `rt_string_free(r)` that `text_accum_release_v1` puts before a copy-back `r = tmp` is dropped and `r` is counted like any other local. Its last value is shared at birth and then returned, released at exit, or owned by the struct that holds it. The frees stay when `r` is moved out of, when another explicit free reaches `r` or an alias, and in the retain-only fallback. The `Ret` sharing above stays in place for accumulators this does not cover.
- A user-call array written straight into its named `var` and consumed by `rt_array_free` also adopts the callee's count.
- Review numbers, release vs. this change: 210 accumulator cases leak 275 -> 190 texts; a fuzzer over 12,000 runs leaks 8,137 -> 3,452 objects, with 0 use-after-free or double-release errors. All of it is MIR-model evidence on the Rust seed; there was **no native run**.
- Specs: `rc_stage3_accum_and_borrow_spec.spl` 14/14 (5 fail without the change); accumulator cases added to `rc_stage3_struct_field_release_spec.spl`.
- Status stays **`open`**: accumulator cases still leak, and native execution plus a `cs_main` RSS re-measurement need a rebuilt Stage-2 compiler.

### 2026-12-23 (rel100 lane B): growth of small loops, rc.78 native

Measured with rc.78 (sha256 737153014fed, linux aarch64, LLVM). The loop makes one local value per iteration and drops
it. Peak RSS in KiB at 200,000 and 2,000,000 iterations:

| Local value | default | `SIMPLE_NATIVE_TEXT_RC=3` |
|---|---|---|
| `[i64]` with three elements | about 23,600 and 221,000 | 1,068 and 1,228 |
| `i64?` above 2^60, returned by a function | about 14,500 and 127,000 | 23,524 and 179,920 |
| `f64?`, returned by a function | about 14,700 and 127,000 | 23,600 and 181,320 |
| `[i64]?`, returned by a function | about 37,600 and 347,000 | 54,320 and 446,164 |

Level 3 frees the plain array. It does not free an Option that a function returns, and with it these loops need more
memory than without it. Options were not in the list of classes above. The seed has its own row for Options:
`seed_array_option_local_memory_growth_2026-12-11`.

### 2026-12-27 (`T2-L9`): Local struct temporaries, cross-module/multi-block tuple callees, and Safeguard `[S5]` (`SIMPLE_NATIVE_TEXT_RC=3`)

Fixed strictly in `src/compiler/50.mir/array_move/rc_retain_v1.spl`:

1. **Local `Aggregate(Struct)` & 1-level nested `Aggregate` temporaries (`rcs_tuple_drops`):**
   - Drops non-escaping local `AggregateKind.Struct(_)` temporaries (disjoint from `returned_struct_free_v1`'s `Bitcast`-probed/freed bindings) and 1-level nested local `Aggregate` (`Struct` or `Tuple`) temporaries stored solely into an admitted outer local `Aggregate` (never one passed to a `Call`).
   - Releases RC-retained slots unless a slot is projected into an uncounted local (`Optional`/`Result`/`Enum`), preventing UAF while still freeing the raw `rt_alloc` block via `rt_free`.
2. **Cross-module & multi-block tuple callees (`rcs_normalize_fresh_tuples`, `rcs_fresh_tuple_call_arity`, `rcs_find_drop_pos`):**
   - Normalizes `fresh_tuples` across `::` vs `.` and `-` vs `_` link spellings (`symbol_to_operand` rewrites).
   - Recognizes `MirCallOrigin.Unknown` cross-module direct calls to verified `fresh_tuples` callees without emitting leaked escaping argument retains, and excludes erased `i64` fresh-tuple destinations from scalar `erased_word` `text_local` marking.
   - Extends `rcs_tuple_drops` from birth-block-only `rb == bi` to CFG post-dominator placement (`"after:b:i"` and `"entry:b"`), dropping multi-block `if/else` diamond destructures once per birth.
3. **Carbon Robustness & Perf Review Safeguard `[S5]`:**
   - Elides `rt_rc_retain_value` on `Move(dest, src)` (ownership transfer + source zeroing in `rc_text_release_v1`; excluded from `rcr_def_holder` in `rc_retain_v1`).
   - Elides entry `rt_rc_retain_value` (and paired exit `rt_rc_release_value`) on synchronous read-only borrowed parameters (`rcs_sync_readonly_borrowed_args`).
   - Adds integer-argument fresh constructors (`rt_raw_i64_to_string`, `rt_raw_u64_to_string`, `rt_i64_to_hex`, `rt_array_new`, `rt_byte_array_new`, `rt_char_from_code`) to `RCS_BORROWING_FNS` and counts non-freed `moved` locals so every stage-3 retain has a paired release.
4. **Native AOT LLVM + C-runtime RSS measurement (`linux_aarch64`, `clang-18`, `test/01_unit/compiler/50.mir/rc_stage3_struct_temp_and_xmod_tuple_spec.spl` 3/3 PASS):**
   - Two-module native probe (`app.tuple_lib` + `app.tuple_app`, caller lowered before callee; 15,000 warmup iterations + 120,000 measured iterations = 105,000 post-warmup iterations of 2 cross-module tuple destructures including multi-block `if/else` diamond + inline `PairBox` + nested `OuterBox(inner: PairBox(...))` + branch `PairBox` temporaries):

| `SIMPLE_NATIVE_TEXT_RC` | `rss_warm` (KiB) | `rss_end` (KiB) | Post-warmup `delta` (KiB) | Output (`warm` / `full`) |
|---|---|---|---|---|
| `3` | `2,088` | `2,152` | **`+64` KiB** (~0.6 B/iter, flat) | `226461115` / `14412091115` |
| `0` | `13,820` | `127,204` | **`+113,384` KiB** (~1,106 B/iter, linear) | `226461115` / `14412091115` |

5. **Honest remaining boundary & required runtime follow-up (`[S5]`):**
   - Final live `cs_main.spl` dashboard loop RSS re-measurement still awaits a rebuilt qualified Stage-2 pure-Simple compiler binary containing this `rc_retain_v1.spl` change, so the bug row remains `blocked` until Stage-2 redeploy + live `cs_main` re-measurement.
   - Required runtime follow-up before enabling default `class`/`text` RC roots broadly: move `rt_core_rc_table` off the global spinlock `rt_core_heap_lifecycle_lock` (`src/runtime/runtime_native.c:12668`) to an inline non-atomic `uint32_t` refcount header word (with `UINT32_MAX` sentinel for immortal `.rodata` string literals).
