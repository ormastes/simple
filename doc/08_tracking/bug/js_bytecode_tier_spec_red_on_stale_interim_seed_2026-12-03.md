# js_bytecode_tier_spec red on stale interim seeds (no source defect)

- **Status:** fixed operationally 2026-12-03 — fresh seed `~/.cache/simple-interim-seed/920f2c1f1c3/simple` (no source change)
- **Found:** 2026-12-03, release/1.0.0 @ `5f2c3575639`, host Linux aarch64
- **Spec:** `test/01_unit/lib/nogc_sync_mut/js/engine/js_bytecode_tier_spec.spl`

## Symptom

5 of 26 examples fail ("runs arithmetic, comparison and recursion",
"runs locals, while loops and if/else", "keeps JavaScript coercion for mixed
operands", "stops runaway compiled code with the watchdog", "throws RangeError
for unbounded recursion in compiled code"). These are the cases whose hot
functions reach the JIR v1 tier (`js_jir_try_call` ->
`WebSharedJitCoordinator` -> `SandboxedJitModule.compile_jir`).

## Root cause

`src/lib` is read as source every run, so the stdlib calls externs that only
newer seeds register. The source is consistent: `interpreter_extern/mod.rs`
on release/1.0.0 registers every extern the lib declares. The binaries are
behind it:

| binary | `rt_jit_sandbox_*` (`d1307b8fec0`, 12-01) | `rt_jit_compile_ir` (`521f9cd4605`, 12-01) | result |
|---|---|---|---|
| `~/.cache/simple-interim-seed/f43f68c218e/simple` (11-27) | missing | missing | 21/26, `unknown extern function: rt_jit_sandbox_create` |
| `~/.cache/simple-interim-seed/{d1307b8fec0,f84ac50670e,21c946a29b0}/simple` | present | missing | 21/26, `unknown extern function: rt_jit_compile_ir` (sandboxed_jit.spl:100) |
| `bin/local/simple` built 2026-12-03 09:04 (sha256 `ea197a5440096eb5…`) | present | present | **26/26, outcome=OK** |

Presence measured with `strings <bin> | grep -c <symbol>`. No interim seed
under `~/.cache/simple-interim-seed/` carries `rt_jit_compile_ir`.

## Not a capability-detection gap

The failure is an interpreter `semantic: unknown extern function` error, not
a nil return, and the old seeds expose no extern-registry probe, so the lib
cannot detect the absence on those binaries. Steering the spec off the JIT
(`allow_jit = false`, higher thresholds) would be a silent skip and would gut
the watchdog / RangeError cases, so it was not done.

## Fix

Refresh the interim seed from release/1.0.0 at or after `521f9cd4605`
(`cargo build --release --bin simple` in `src/compiler_rust`) and point
lanes that run JS-tier specs at it. Repro:

```bash
systemd-run --user --scope -p MemoryMax=8G <seed> test \
  test/01_unit/lib/nogc_sync_mut/js/engine/js_bytecode_tier_spec.spl
```

## Side observation on the tip binary (not caused by this record)

Same worktree, load ~23, `bin/local/simple` copy vs the `f43f68c218e` seed:

| spec | f43f68c218e | tip binary |
|---|---|---|
| `es5_conformance_spec` | 50 pass / 4 fail | 51 pass / 3 fail |
| `es2015_conformance_spec` | 38 / 0 | 38 / 0 |
| `js_builtins_sanity_spec` | 44 / 0 in 588 s | **timeout at the 900 s child budget** (twice); the first run stalled after example 19, on "reports a null prototype for Object.create(null) and setPrototypeOf(o, null)" |

The builtins timeout appears only on the binary that has the JIR tier live, so
the JIT path is the first suspect. The tip binary's build provenance (exact
commit) was not recorded, so check that before bisecting.

## Follow-up 2026-12-03: fresh seed built; the builtins "stall" is not a hang

Fresh interim seed built from release/1.0.0 `920f2c1f1c3`:
`~/.cache/simple-interim-seed/920f2c1f1c3/simple`, sha256
`a36b824e0df0269cda964e0c4f3db618d96fb887c16b39eb234106a7e24e9836`,
default features (no `vulkan,cuda`), `PROVENANCE.txt` beside it. `strings`
shows both `rt_jit_sandbox_create` and `rt_jit_compile_ir`.

| spec | `f43f68c218e` | `920f2c1f1c3` |
|---|---|---|
| `js_bytecode_tier_spec` | 21 / 5 | **26 / 0** (24 s) |
| `es5_conformance_spec` | 53 / 1 | 54 / 0 |
| `es2015_conformance_spec` | 38 / 0 | 38 / 0 |
| `js_builtins_sanity_spec` (back to back, load ~8-12) | 44 / 0 in 580 s | 44 / 0 in 657 s |

The earlier 900 s timeouts were a budget overrun under host load (15-minute
load average 46 on 20 cores), not a hang on the null-prototype case:

- All 44 page scripts were replayed one by one through
  `run_script_in_page` under `SIMPLE_EXECUTION_MODE=interpret` (the mode spec
  children pin). Every one finishes, with identical results on both seeds.
  `Object.create(null)` / `setPrototypeOf(o, null)` takes 13 s.
- Per example: about 14 s on the new seed and 12 s on `f43f68c218e`. The new
  seed's interpreter is ~15% slower overall.
- The JIR tier is not the cause. With `allow_jit: false` in
  `hotspot_service.spl` (diagnosis only, reverted), the new seed still takes
  ~14 s per example and returns identical output.
- 44 x 14 s plus runner startup leaves ~240 s of the 900 s child budget on a
  quiet host, so a busy host tips it over. This is not a JS-engine defect. If
  the margin keeps biting, split the spec or find the seed-side interpreter
  slowdown between `f43f68c218e` and `920f2c1f1c3`.
