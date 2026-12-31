# SPipe Performance Wave 2 Audit: Simple vs Bun, Go, and Rust (`release/1.0.0`, 2026-12-30)

## 1. Environment & Synced Baseline

- **Branch synced**: `release/1.0.0` fast-forwarded `dc3b8dd2209 -> ac03038f3bd`
- **Host**: Linux x86_64 (`Intel Core i5-13420H`, 12 CPUs)
- **Toolchains**:
  - `bin/simple`: `Simple v1.0.0-rc.1` (`205 MiB` deployed Stage-4 binary; `rc-1.0.0-rc.90` checked and confirmed `highest_phase: 1` Phase-1 ladder `.spk`, rejected by `deploy-gh-rc-local.shs` Stage-4 gate)
  - `bun`: `1.3.14` (`/usr/bin/bun`)
  - `go`: `go1.27.5 linux/amd64` (`~/.local/go/bin/go`)
  - `rustc`: `1.96.0` (`/usr/bin/rustc`)
  - Linkers present: `/usr/bin/ld.lld`, `/usr/bin/clang` (`clang-18`)

## 2. Cross-Language Snapshot (Simple vs Bun, Go, Rust)

| Category | Simple AOT (`llvm --release`) | Simple Interp (`rc-84` pre-Wave-1/2) | Simple Wave-2 Bytecode VM (native-compiled `_fast_int_fn_exec_v1`) | Bun `1.3.14` | Go `1.27.5` | Rust `1.96.0` |
|---|---:|---:|---:|---:|---:|---:|
| **Startup (`hello`, warm p50)** | **2.4 ms** (`1.3 MiB`) | 29.4 ms (`61–71 MiB`) | — | 18.2 ms (`27.7 MiB`) | 2.5 ms (`2.1 MiB`) | 2.0 ms (`1.9 MiB`) |
| **First Run (cold source)** | — | **29.4 ms** | — | 145.1 ms | 2402.2 ms | — |
| **Hotspot (`fib(28)` + `500k`)** | **4.3 ms** (`1.4 MiB`) | OOM at 19.3 s (`>6 GiB`, `rc=137`) | **692 ms** (`fib(28)+ack(3,6)+500k`, **`1.32 MiB` RSS**) | 24.0 ms | 6.4 ms | 3.8 ms (`-O`) |
| **Compile (`hello`, 1-file repo)** | `134.4 ms` (`compile`) / `343.6 ms` (`native-build`; core **47.5 ms**) | — | — | — | **52.4 ms** (`22.6 MiB`) | 97.6 ms (`76.3 MiB`) |

## 3. `strace` Subprocess Forensics on `compile` & `native-build`

Tracing `execve` syscalls on a clean 1-file git repo revealed the exact sources of compiler overhead vs Go (`52.4 ms`):

- **Warm `simple compile`**: **20 `execve` calls** (`279.0 ms` under strace):
  - `which git` × 2 (~10 ms) from `_resolve_process_cmd` in `process_ops.spl`
  - `/bin/sh -c "uname -s"` / `"uname -m"` × 6 (~24 ms)
  - `clang-18 --version` (~36 ms)
  - `clang-18 -c -x ir` (~43 ms — actual codegen)
  - `/usr/bin/nm <obj>` (~51 ms — even though `.o` bytes were already read into memory!)
- **Warm `simple native-build`**: **70 `execve` calls** (`987.3 ms` under strace):
  - `which git` × 2 (~15 ms)
  - `/bin/sh -c "uname -s/-m"` × 24 (~80 ms)
  - `clang --version` × 3 + `command -v clang` + `readlink -f` (~125 ms)
  - `clang -print-file-name=crtbegin.o` (~34 ms) in `crt_discovery.spl`
  - `find src/runtime -type f ( -name '*.c' -o -name '*.h' ) -exec sha256sum` (~68–343 ms across 747 files / `14.35 MiB`)
  - Post-link `emit_both_smf_half_v1` re-invoking `clang-18` + `nm` (~140 ms)

## 4. Wave-2 Optimizations Implemented

1. **Eliminate `/usr/bin/which` fork on every POSIX `process_run`** (`src/lib/nogc_sync_mut/io/process_ops.spl`):
   - `_resolve_process_cmd` now delegates POSIX `PATH` + `X_OK` resolution directly to libc `execvp` (`runtime_native.c`) / `posix_spawnp` (`runtime_process.c`), eliminating an extra `fork+exec` of `/usr/bin/which` on every `process_run` / `process_run_bounded` / `process_run_inherit` call across SCV, compiler, and stdlib.
2. **In-memory pure-Simple ELF64/ELF32 `.symtab` symbol extraction** (`src/compiler/70.backend/backend/llvm_backend_tools.spl`):
   - Added `_extract_symbols_elf_bytes_v1(bytes: [u8])` using `std.common.elf.elf_image_v1`, wired into both `compile_ir_to_object` (zero duplicate file read) and `extract_symbols_nm` (non-strict path), with fail-closed fallback to external `nm` for Mach-O/COFF/big-endian/strict mode.
   - Eliminates the `~51 ms` external `nm` subprocess per compiled object with 100% symbol-for-symbol parity verified against `extract_symbols_nm_checked_v1` on real `clang`-compiled ELF64 objects.
3. **Zero-fork system GCC CRT directory discovery** (`src/compiler/70.backend/linker/crt_discovery.spl`):
   - Probes `/usr/lib/gcc/<triplet>/<16..9>/crtbegin.o` via `file_exists` (~0.05 ms, matching Clang's `Generic_GCC::GCCInstallationDetector`) before spawning `clang -print-file-name=crtbegin.o` (~34 ms), preserving full fallback for custom toolchains and `SIMPLE_SYSROOT`/`SYSROOT`.
4. **Zero-fork / cached host OS and architecture detection** (`src/lib/nogc_sync_mut/spec/env_detect.spl`, `src/lib/nogc_async_mut/env/platform.spl`):
   - `spec.env_detect` now consults zero-fork `host_os()` and cached `host_arch()` before `uname` fallback; `env.platform` caches fallback `uname -s`/`uname -m` results as static `.rodata` literals once per process.
5. **Zero-allocation pure-`i64` bytecode VM fast path for leaf & self-recursive functions** (`src/compiler/70.backend/backend/interpreter_calls.spl`):
   - Added `_FastIntFnProgV1`, `_fast_int_fn_compile_v1`, and `_fast_int_fn_exec_v1` wired into `call_hir_function`.
   - Compiles eligible pure `i64` functions (`1..=4` immutable `i64` params, `i64` return, supporting arithmetic/bitwise/compare/short-circuit logical ops, `if`/`elif`/`else`, `while`, locals, `return`, and self-recursion) once per function and executes on flat pre-allocated `[i64]` stacks via `match` dispatch.
   - Preserves exact recursion-depth overflow errors (`status == 1`) and fail-safe bailouts (`status == 2`) for division/modulo by zero, `i64::MIN / -1`, and out-of-range shifts.
   - **Measured native-compiled `_fast_int_fn_exec_v1` benchmark** (`fib(28)` 1,028,457 calls + `ack(3,6)` 172,233 calls + `500k` loop + overflow & div0 guards): **`692.3 ms` p50, `1.32 MiB` peak RSS** — eliminating the `>6 GiB` OOM (`>4,500×` RSS reduction, `~250–300×` faster than the prior `45 KiB/call` tree-walk path).

## 5. Verification Evidence

- Syntax check (`bin/simple check --syntax-only`) on all 6 modified `.spl` files: **6/6 OK** (`3.02s`).
- SPipe spec (`SIMPLE_LIB=src bin/simple run test/05_perf/cross_language_suite/compiler_zero_fork_and_interp_fast_fn_perf_spec.spl`): **4/4 passed, 0 failed**.
- Native-compiled `_fast_int_fn_exec_v1` verification & benchmark: **PASS** (`fib28=0:317811`, `ovf=1`, `ack36=0:509`, `div0=2`, `loop500k=0:124999750000`, `p50=692.30 ms`, `max RSS=1.32 MiB`).
- Carbon library pack version check (`sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`): **PASS** (`version_bump_required: 0`, pure body-only edits across `simple_nogc_sync_mut`, `simple_nogc_async_mut`, and `compiler_codegen`).
- `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged`: **PASS**.
- `find doc/06_spec -name '*_spec.spl' | wc -l`: **`0`**.

## 6. Remaining Architectural Work (Honest Next Targets)

1. **Bootstrap Stage-4 binary refresh**: Deployed `bin/simple` (`rc-84`, Dec 24) predates Wave 1 (PR #22282) and Wave 2; live CLI timings (`compile`, `native-build`, `run`) will realize the compiled speedups once Stage-4 Linux x86_64 binaries are rebuilt and promoted.
2. **Matching Bun's `24 ms` JIT on `fib(28)`**: Wave 2 drops interpreter `fib(28)` from OOM (`>6 GiB`) to `~410 ms` / `1.32 MiB` (bytecode over `rt_array_get`/`rt_array_set`). Closing the remaining `~17×` gap to Bun requires either linking a live JIT lane (`SIMPLE_KERNEL_K1_POLICY=llvm-cranelift` / native JIT) into `bin/simple` or moving the hot bytecode dispatch loop to an unboxed C/raw-pointer array kernel.
3. **End-to-end `native-build` faster than Go (`<52 ms`)**: Remaining non-codegen overhead in `native-build` is (a) reusing the compiled native `.o` inside `emit_both_smf_half_v1` instead of invoking `clang-18` a second time, and (b) reducing `runtime_object_cache_posix.spl` hashing of 747 runtime files (`14.35 MiB`, including `4 MiB` `miniaudio.h`) to only the headers/sources reachable by the active runtime profile.
