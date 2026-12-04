# Interpreter speed: admit more programs to the JIT (2026-12-03)

Owner row: "Raw interpreter speed" in
`doc/09_report/release_1_0_0_perf_benchmark_2026-11-30.md`
(`run_int_loop` 1020 ms and `run_fib` 1630 ms vs CPython 180 / 40 ms).

## Which interpreter a user hits

| question | answer | evidence |
|---|---|---|
| What is `bin/simple` on this host? | The Rust seed (`bin/local/simple`, sha256 `ea197a54...63c9e1`, seed-rev `0ddecf0d828`). | `--version` banner; `readlink -f` |
| Is a full-CLI pure-Simple binary deployed? | No. No `bin/release/`, and every `build/bootstrap/` holds only `native_cache`. Stage binaries have no `run` command. | `.claude/rules/commands.md`; directory listing |
| Can one be built here now? | Not attempted. Stage 2 needs 70 GB RAM and 70 GB disk available. During this work the host had 53-69 GB RAM available; disk was 5-13 GB free at the start and 480 GB at the end. | `free -g`, `df -h /` |
| What does `simple run file.spl` execute by default? | Cranelift JIT, with a whole-module drop to the AST tree-walker on any admission failure. | `driver/src/exec_core.rs` `run_file_jit_inner` |
| What produced the report row? | A forced mode: `SIMPLE_EXECUTION_MODE=interpret SIMPLE_NO_JIT=1`. | `scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs:546` |

So the row measures a mode no user is in by default. The same two programs,
written with `fn main`, already run on the JIT.

## Where users do hit the tree-walker

The JIT entry path calls `main` and nothing else. Every admission failure
hands the whole module to the tree-walker:

| class | trigger | measured (seed `ea197a54`, load 20-26) |
|---|---|---|
| A. mainless script | no `fn main`; statements at module level | single runs: int loop 2.91 s vs 0.19 s with `fn main`; fib(28) 4.85 s vs 0.09 s. Controlled A/B below: 7x and 16x |
| B. `main` plus statements | `fn main` and any other top-level statement | fib(28) 5.75 s |
| C. spec file | module-level `describe`; `SIMPLE_JIT_SPEC_ENTRY` is opt-in | not measured here |
| D. comprehension | any list/dict comprehension in the module | not measured here |
| E. JIT compile error | HIR/MIR/codegen error | varies |

Class A is the most natural way to write a short program, and it is 7x to
16x slower than the same code on the JIT (controlled A/B below).

## Structural cause of the tree-walker gap

From `doc/01_research/compiler/performance/seed_interpreter_hot_loop_profile_2026-12-03.md`
(22.0 M expression dispatches for the int loop at ~45 ns each; CPython runs
about the same number of bytecodes at ~6-9 ns each):

1. Variables are looked up by name. Each read hashes a `String` and walks a
   cascade of guards (`MOVED_VARS`, strict-mem, owner-qualified, lazy import);
   each write probes several thread-local tables. CPython resolves locals to
   slot indexes at compile time.
2. Values are a boxed enum cloned on every read; integer arithmetic goes
   through unit and newtype checks before the fast path.
3. A call clones an environment, binds arguments by name and scans the body
   for scope shadows (~2 us per call; CPython ~50 ns).
4. There is no tiering: a module is either fully JIT-compiled or fully
   tree-walked. A hot loop inside a demoted module never reaches the JIT.

The profile is flat. No single fix inside the tree-walker closes a 5-40x gap.

## Options

| # | option | expected gain | cost and risk |
|---|---|---|---|
| 1 | Admit mainless scripts (class A) to the JIT by synthesizing `main` from the module-level statements | 7-16x measured on class A | Small: reuses the spec-entry synthesis. Risk is JIT/interpreter parity on newly admitted programs, so it lands opt-in |
| 2 | Admit class B: prepend the top-level statements to `main` | similar to class A (not measured) | Small, but `main` called twice or recursively would re-run the statements; needs a call-site check |
| 3 | Make spec entry (class C) default | Large for `simple test` | Blocked: 4 of 6 sampled specs differ on the compiled `rt_bdd` lane (2026-11-04) |
| 4 | Function-level tiering: keep the module interpreted, JIT a hot function after N calls | Covers D and E | Medium to large: needs a JIT-to-interpreter value bridge per function and deopt rules |
| 5 | Slot-resolved locals in the tree-walker (resolve names to frame indexes once per function) | 2-4x on the forced-interpret row | Large: touches every environment consumer in a bootstrap-only component |
| 6 | Pure-Simple side: route `run` through the flat-MIR interpreter and tier into the K1 JIT lane | Unknown | Not measurable until a full-CLI pure-Simple binary is deployed |

## Recommendation

Do 1, then 2, then 4. Options 1 and 2 move real programs from the tree-walker
to code that already beats CPython, for a few dozen lines each. Option 5
spends the most effort on the component the project intends to retire, and
only moves a forced mode. Option 6 is the long-term owner and should be
measured as soon as a full-CLI pure-Simple binary exists; that needs a
Stage 2 bootstrap this host could not run today.

The report row should say that it is a forced mode and quote the default
`simple run` numbers beside it.

## Step 1 (this change)

`synthesize_script_main` in `src/compiler_rust/driver/src/exec_core.rs`:

- fires only for a module with no `main` and no module-level BDD examples;
- global bindings stay at module level (the JIT already runs their
  initializers in source order before `main`); every other statement moves
  into the synthesized `main` in source order;
- refuses, and so keeps the old interpreter path, when a global binding
  follows an executable statement, because moving the statement after that
  binding's initializer would reorder side effects;
- a JIT compile error after synthesis falls back to the interpreter exactly
  as before (the fallback reloads the module from disk).

It is **opt-in**: `SIMPLE_JIT_SCRIPT_ENTRY=1`. Synthesis itself showed no
divergence, but the JIT's error paths differ from the interpreter's (table
below). Every `fn main` program already has that behaviour; default-on would
extend it to scripts that fail loudly today. The fallback message now names the
option, so a user who sees the demotion can opt in.

### Measured

Both binaries built from `1286c4c5909` with `cargo build --release --bin
simple`, `CC=clang` (23.1.0), default features; neither is deployed. base `5b6a5279...baa8459`, new
`a64e4a74...713a587e`. aarch64, 20 cores, load 38-48. Five runs per arm,
order alternated (base first on odd rounds, new first on even), each under
`systemd-run --user --scope -p MemoryMax=16G`.

| mainless script | base (interpreter) | new, default | new, opted in |
|---|---|---|---|
| Park-Miller loop, 2 M iterations | 1.59-2.21 s, median 1.70 | 1.46-2.86 s, median 2.01 | 0.05-0.41 s, median 0.24 |
| fib(28) | 1.92-4.46 s, median 3.07 | 2.00-3.84 s, median 2.42 | 0.19-0.43 s, median 0.19 |
| peak RSS, loop | 21.7-31.7 MB | 24.9-35.5 MB | 27.9-40.0 MB |
| peak RSS, fib | 20.9-23.9 MB | 25.8-27.2 MB | 26.6-27.7 MB |

Opted in: about 7x on the loop and 16x on fib at this load. The default arm
runs the same code as base; its spread is the load.

RSS caveat: two byte-identical copies of the base binary (same sha256)
differed by 5 MB of peak RSS on `print "hello"` (18-22 MB vs 25 MB), so
differences under about 6 MB between files are not attributable to code. The
opted-in arm sits 4-8 MB above the interpreter, the same as any `fn main`
program on the JIT.

### Parity corpus

15 mainless scripts (loops, recursion, globals mutated from functions,
structs, dicts, classes, closures, floats, text, `exit(3)`, a stdlib import,
block-local bindings, an out-of-bounds index), stdout and exit code compared.

- new, default vs base: 15 of 15 identical, including the demotion marker.
- new, opted in vs base: 14 of 15 identical. 11 ran on the JIT, 3 were
  refused by the ordering rule, 1 hit a JIT compile error and fell back. The
  one difference is the out-of-bounds index.

Six more error-path scripts, opted in vs base:

| script | interpreter | JIT (opted in) |
|---|---|---|
| `xs[7]` on 3 elements | error, exit 1 | prints `0`, exit 0 (`jit_array_oob_read_leaks_raw_rt_nil_sentinel_2026-08-07`) |
| `a / z` with `z == 0` | `E2001 division by zero`, exit 1 | prints `0`, exit 0 |
| `m!` on `None` | `force unwrap failed`, exit 1 | continues, exit 0 |
| `assert x == 4` (false) | exit 101 | abort, exit 134 |
| `panic("boom")` | error, exit 1 | abort, exit 134 |
| missing dict key read | prints `nil`, exit 0 | same |

(The sixth, an i64 overflow, was refused by the ordering rule and matched.)
Filed as `doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md`
(with `fn main` repros; division by zero on locals is a SIGILL there).
These are the known blockers for default-on; 11 admitted scripts are not
enough to call the list complete.

**Update 2026-12-03 (later the same day):** the first five rows now match the
interpreter (error text on stderr, exit 1) on branch
`work/jit-error-paths-parity-20261203`; see the "Fix" section of the bug
record and `src/compiler_rust/driver/tests/jit_error_paths_parity.rs` (22
cases, mainless division by zero included). The filed blocker for default-on
is therefore cleared once that change lands. The default was NOT changed:
flipping `SIMPLE_JIT_SCRIPT_ENTRY` is the owner's decision, and two things
bear on it: the parity corpus is still 15 + 22 programs, and a tight `[i64]`
index loop measured -7% to +14% (mean +5%) against the unmodified seed.

Ratchet: `test/05_perf/compiler/script_entry_jit_admission_spec.spl`, tagged
`@tag:in-development` until the seed carrying this change is deployed (4
examples; 3 fail on the base binary, 4 pass on the new one). Unit tests:
`exec_core::tests::*script_main*`.

## Next

1. Land the fix for `jit_error_paths_diverge_from_interpreter_2026-12-03`
   (implemented, on hold for review), widen the parity
   corpus, then decide on default-on for `SIMPLE_JIT_SCRIPT_ENTRY` (owner).
2. Relax the ordering rule: a late binding whose initializer is a literal
   or reads no earlier-mutated global is safe to keep in place.
3. Class B (`main` plus statements), then option 4.

## Not done

- Classes B to E.
- The forced-interpret row itself (option 5).
- Any pure-Simple measurement (option 6).

## Default-on (2026-12-04, owner decision)

`SIMPLE_JIT_SCRIPT_ENTRY` is now on by default. Unset or `1` = on; `0`,
`false`, `off` = interpreter (`script_entry_enabled`, `exec_core.rs`). The
fallback is unchanged: a module the JIT refuses (comprehension, late global
binding, compile error) still runs whole on the interpreter. Blockers cleared:
the error-path bug (#13970, #14018, #14043, #14055, #14102, #14127) and the
mainless failed-assert double run (fixed 2026-12-03; with the JIT entry an
`assert` failure exits 1 with the interpreter's text, covered by
`jit_error_paths_parity`).

Admission evidence (seed built from this branch, sha256 `50f3a977e6aa...de936d5`,
aarch64, shared box): 331 mainless `.spl` under `examples/` and `scripts/`
(filtered: no `fn main`, no network/process/file-mutation/GUI/sleep tokens),
run with `SIMPLE_JIT_SCRIPT_ENTRY=0` vs default, comparing stdout, first
non-marker stderr line and exit code. 330 identical (67 ran on the JIT, 263
were refused or demoted and ran on the interpreter both ways). One difference,
`examples/10_tooling/trace32_tools/cmm_lsp/test_dbg2.spl`: it hit the 30 s
timeout and truncated at a different point; three repeat runs with the
interpreter alone gave three different outputs. It was demoted to the
interpreter, so it is nondeterminism, not a JIT divergence. 24 random
`test/01_unit` specs through `simple test`: outcome and exit code identical
(spec files have module-level examples, so they take the spec-entry rule, not
this one). Tests: `driver/tests/jit_script_entry_default.rs`,
`exec_core::tests::script_entry_is_default_on_and_opt_out`, and the ratchet
spec above (flipped to the new default).

User-CPU median of 5 (same binary, `SIMPLE_JIT_SCRIPT_ENTRY=0` -> default):
Park-Miller loop 2 M iterations 1.23 s -> 0.02 s; fib(28) 1.69 s -> 0.01 s.
