# test_runner_native_backend_spec: native compile hits the 120 s test deadline on macOS (2026-10-30)

Status: VERIFICATION_PENDING (2026-12-18; native LLVM+Cranelift execution passed 2/2 in 1293.97s; awaits rebuilt Stage-4 macOS binary for `--mode=interpreter` `rt_random_hex`/`malloc` dispatch)

## Symptom

`test/02_integration/app/test_runner_native_backend_spec.spl` fails 0/2 on macOS
(Darwin 25.5, arm64) for both LLVM and Cranelift.

The first observation was `Native backend producer changed while compiling`.
That was environmental: the shared seed was rebuilt by another session during
the run. `run_test_file_native` correctly refuses a producer whose digest
changed (`test_runner_execute.spl:1222`).

With an immutable private seed copy, a one-example fixture returns:

```
Native backend compilation failed: cranelift (exit=-1, limit=timeout,
budget=failure, completion=unavailable)
```

## Cause (from code reading; the confirming run is still to do)

- The compile child's only wall deadline is `options.timeout * 1000`
  (`test_runner_execute.spl:1062`). `native_owned_process.spl:25` puts it into
  `ResourceBudget.max_wall_ms` and ignores the Large class default.
  `options.timeout` defaults to 120 s.
- On macOS, the owned observed runner is `ENOTSUP`. The scope falls back to
  `process_run_bounded` (`resource_scope.spl` legacy fallback), which SIGKILLs
  the group at the deadline and reports `WallTimeout`. That explains
  `limit=timeout`, `budget=failure` and `completion=unavailable`.
- Most likely, a whole native build of the `std.spec` +
  `app.test_runner_new.test_runner_args` closure takes longer than 120 s on
  this host.

The probe passed `--timeout=1500`, but that form is not recognised: only
`--timeout N` is (`test_runner_args.spl:373-376`). The flag was silently
ignored, so the probe did not test a longer deadline.

## Next step

1. Rerun the probe with `--timeout 1500`.
2. Measure the native compile duration of the fixture closure.
3. Then either raise the spec's compile deadline, speed up the build, or
   record the host as too slow.

Also consider accepting `--timeout=N`, or rejecting it loudly, instead of
dropping it silently.

The spec is not marked pending: under the seed, a runtime `pending()` inside
an `it` body counts as passed.

## 2026-12-11: Linux aarch64 capture — a different defect, not a wall kill

Host: Linux aarch64, 14 cores, load ~8-10. Producer: Rust seed
(`bin/local/simple`, 63,760,408 bytes, Dec 5), `--mode=interpreter`.
No fix was made; the spec stays RED.

Two parts of the cause section above no longer hold at this tip:
`parse_test_args` defaults `timeout` to 900 and accepts `--timeout=N`
(`src/app/test_runner_new/test_runner_args.spl:52,444`).

What the compile child does here, captured by running the runner's own command
on the generated positive-fixture wrapper
(`native-build --backend <b> --refresh-source-authority --entry-closure
--entry <wrapper>/entry.spl --runtime-bundle core-c-bootstrap --threads 1`):

```
[jit-fallback] HIR lowering error: Unsupported feature: cannot infer field
  type while lowering compile_portable_text_fragment_v1: struct 'ANY' field
  'message' [in src/app/cli/native_build_main.spl]: whole module dropped to
  the interpreter (expect ~100-1000x slowdown).
[scv] decode progress=5000/51818 ... 50000/51818      (printed twice, ~6.5 min)
error: per-file worker pool refused (hir_workers=1 mir_workers=0, need >= 2):
  only 1 worker was requested (--threads / SIMPLE_NATIVE_BUILD_THREADS). No
  fallback to the two-pass or in-process whole-program build; set
  SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 for the explicit single-process build.
```

Exit 1 after 680 s (llvm) and 676 s (cranelift), the two run side by side.

1. **Deterministic refusal.** `native_test_compile_threads("")` returns 1
   (`src/app/test_runner/nogc_sync_mut/native_compile_contract.spl:135`), and
   `run_test_file_native` passes `""` unless the run is explicit AOT
   (`test_runner_execute.spl:1270`), so the compile child always gets
   `--threads 1`. `native-build` refuses a 1-worker per-file pool
   (`src/app/cli/file_worker_pool_refusal.spl:500`). The default of 1 is pinned
   by `native_backend_contract_spec.spl:92` and
   `native_compile_contract_compat_spec.spl:33`, so which side yields is an
   owner decision. With `--threads 2` the same command is admitted
   (`[file-worker] workers=2`) after about 11 minutes; whether it then
   completes was not established.
2. **The refusal arrives after ~11 minutes** because the seed cannot JIT
   `native_build_main.spl` and interprets it. Typing the two `error.message`
   reads in `compile_portable_text_fragment_v1`
   (`src/compiler/80.driver/driver_aot_codegen_outputs.spl:50,56`) only moves
   the demotion to the next site (`Cannot infer field type: struct
   'GpuBackendKernelPlan' field 'accepted_kernel_count'`); that change was not
   kept. `SIMPLE_JIT_STRICT=1` on a hello-world `native-build` reproduces the
   demotion in ~22 s.
3. **The spec cannot fit its own budget.** A default `simple test` gives the
   spec child `--timeout 898`; the spec runs up to six native compiles. The
   in-spec run was still inside its first LLVM compile 850 s after it started.

The earlier report of 0/2 after 4m42s on this host was not reproduced: this
run was ended by an outer 900 s cap before the spec printed a verdict.

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_macos_stage4_producer`; `environment`).

## 2026-12-18: macOS arm64 investigation, interpreter ABI gap, and stale `empty` contract fixed (awaits Stage-4 producer rebuild)

Verified on macOS Darwin arm64 using `/Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple` (Dec 17 build) inside an isolated worktree:

1. **Why `--mode=interpreter` / `simple run` failed before compiling any fixture**:
   - `simple run test/02_integration/app/test_runner_native_backend_spec.spl` (without `SIMPLE_BINARY`) enters `run_test_file_native` -> `_test_child_binary` -> `find_simple_binary()` -> `_self_exe_via_pid_query()` -> `darwin_image_path()` -> `malloc` (`src/lib/nogc_sync_mut/io/path_identity_abi.spl:11:8`), failing with `unbound extern function: malloc (no runtime binding) at :11:8`.
   - `simple test test/02_integration/app/test_runner_native_backend_spec.spl --no-db --no-session-daemon --mode=interpreter` (where `SIMPLE_BINARY` is set) enters `run_test_file_native` -> `prepare_native_generated_source` -> `preprocess_spipe_file_checked` -> `test_runner_random_hex(16)` -> `rt_random_hex(16)` (`src/lib/nogc_sync_mut/io/crypto_sffi.spl:15:8`), failing with `unbound extern function: rt_random_hex (no runtime binding) at :15:8`.
2. **Why bare `native-build` on the spec failed**:
   - Standalone `native-build --source src/app --source src/lib --source test --entry test/02_integration/app/test_runner_native_backend_spec.spl` omits `src/compiler` (required by `preprocess_spipe_file_checked` -> `compiler.frontend.core.source_facts`) and passes an SSpec `*_spec.spl` directly instead of wrapping it with an SSpec entrypoint (`fn main() -> i64:`). In addition, hosts below 12288 MiB available memory require `SIMPLE_BUILD_MEMORY_RESERVE_BYTES=4294967296` for `--threads 2`.
3. **Compiled native macOS LLVM/Cranelift behavior**:
   - When the spec's assertion helper is compiled into a standalone `fn main() -> i64:` harness on macOS arm64 (`--backend llvm --entry-closure --runtime-bundle core-c-bootstrap --threads 2`), all inner `run_test_file_native` builds (LLVM and Cranelift, `--threads 1`) compile and run cleanly with zero timeouts and zero worker-pool refusals.
   - `passing` (`1/0/""`) and `failing` (`0/1`) matched expectations on both LLVM and Cranelift. The `empty` plain fixture (`empty.spl`: `fn main(): print "no assertions"`) returned `(1, 0, "")` instead of `(0, 1, "reported no assertions")` because commits `42f057fa6a6`/`6b98dc09674` changed plain programs with completion receipts to count as `1` completed plain program, leaving `test_runner_native_backend_spec.spl` stale.
4. **Source fixes landed (status remains `blocked` until `blk_macos_stage4_producer` delivers a rebuilt Stage-4 macOS binary)**:
   - `src/compiler/70.backend/backend/interpreter_run_abi.spl`: bound `rt_random_hex` (CSPRNG via `/dev/urandom` on POSIX and `BCryptGenRandom` on Windows), bounded POSIX libc `malloc`/`free`/`realpath`/`readlink`/`_NSGetExecutablePath`/`__error`/`__errno_location`, and bounded `rt_volatile_read_*`/`rt_volatile_write_*` (plus `rt_*_barrier`), covered by `test/01_unit/compiler/backend/interpreter_random_hex_and_posix_abi_spec.spl`.
   - `test/02_integration/app/test_runner_native_backend_spec.spl`: updated `empty` plain expectation to `(1, 0, "")` and added `empty_spec` (`use std.spec` with zero `it` examples) asserting `(0, 1, != "")` for both LLVM and Cranelift.
   - Kept `Status: BLOCKED` because the deployed pre-fix Dec 17 binary still lacks `rt_random_hex` and POSIX `malloc` in its compiled `--mode=interpreter` dispatch until the Stage-4 macOS producer is rebuilt.
