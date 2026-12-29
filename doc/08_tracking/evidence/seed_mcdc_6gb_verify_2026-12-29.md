# Seed MC/DC 6 GB Verification (`seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15`, 2026-12-29)

- **Lane:** Lane 9 (`work/rel100-p10-lane9-20261229`)
- **Base commit:** `ff2987435fdb126cef5753bb649df1830ec87843` (`origin/release/1.0.0`)
- **Host:** `linux_aarch64` (20 CPUs, 121 GiB RAM, 75 GiB available)
- **Status decision:** `blocked` -> **`verification_pending`** (upstream blocker `blk_mcdc_refusal_first` cleared; Stage-2 pure-Simple LLVM passes well under 6 GB; Rust bootstrap seed still OOM-kills at 6 GB due to seed-only coordinator footprint + `case Native:` JIT demotion in imported modules, NOT `direct_fast_path_v1.spl`).

## Tested Binaries (read-only)

| Label | Path | SHA-256 | Source |
|-------|------|---------|--------|
| `simple-seed` | `/home/yoon/.cache/carbon-lp1-bin/simple-seed` | `92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5` | Rust bootstrap seed |
| `stage2-84423ba4/simple` | `/home/yoon/.cache/carbon-lp1-bin/stage2-84423ba4/simple` | `1a6d7cd03374660649640ba879ed36804fc29bf8344fc3a4ab786fef3533d235` | `84423ba4377a` (PR #21866, pure-Simple Stage-2 LLVM) |

## 1. Upstream Blocker Confirmation

- `doc/08_tracking/bug/db/native_file_worker_refuses_mcdc_streaming_2026-12-24.sdn` is **`closed`** (`2026-12-27`, `bug_disposition=fixed`, `reason=allowed_common_global`, evidence `doc/08_tracking/evidence/p3b_v12_p2_verify_close_2026-12-27.md`).
- Blocker `blk_mcdc_refusal_first` is **cleared**.

## 2. Driver Unit Specs (`simple-seed --mode=interpreter`)

| Spec | Command | Result |
|------|---------|--------|
| `test/01_unit/compiler/driver/direct_fast_path_admitted_threads_spec.spl` | `SIMPLE_LIB=src /home/yoon/.cache/carbon-lp1-bin/simple-seed test ... --mode=interpreter` | **9/9 PASS** (`executed=9 passed=9 failed=0`) |
| `test/01_unit/compiler/driver/native_build_mcdc_closure_spec.spl` | `SIMPLE_LIB=src /home/yoon/.cache/carbon-lp1-bin/simple-seed test ... --mode=interpreter` | **4/4 PASS** (`executed=4 passed=4 failed=0`) |

## 3. Exact 11-Unit MC/DC Site-J Build Under `MemoryMax=6G MemorySwapMax=0`

Each run used a fresh private directory under `build/test-artifacts/`, a fresh `SIMPLE_CACHE_SCOPE`, a fresh `SIMPLE_BUILD_CACHE_DIR`, `SIMPLE_BOOTSTRAP=1`, `SIMPLE_MCDC_MODE=on`, `SIMPLE_LIB=<wt>/src`, and:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  <compiler> native-build --source <fx_dir> --entry <fx_dir>/repro.spl \
  --entry-closure --threads 2 -o <fx_dir>/repro.bin
```

| Binary | Units | Exit | Wall | Cgroup `memory.peak` | Tree RSS Peak | Coordinator Peak | Largest Child | OOM? | Binary Output |
|--------|-------|------|------|----------------------|---------------|------------------|---------------|------|---------------|
| `stage2-84423ba4/simple` (`84423ba4377a`) | 11 rebuilt / 0 reused | **`0`** | `101.16 s` | **`2,220,281,856 B` (`2,168,244 KiB`, `2,117.4 MiB`)** | **`1,628,576 KiB` (`1,590.4 MiB`)** | `1,593,580 KiB` (serial lane in-process; 0 workers) | `clang` `126,140 KiB` | `low 0 high 0 max 0 oom 0 oom_kill 0` | `RUN_RC=0`, `MUTSIB7CONTROL7MEKEEP7MERECV5MUTPARAM101RET7SINK7MERET7MEITEM7DONE` |
| `simple-seed` | 11 selected (`parent_walks=1 selected=11`) | **`-15` (OOM-kill)** | `~166 s` (`2m 56.062s` CPU) | `6 GiB` cap hit | cap hit | `4,010,516 KiB` (logged before worker loop) | `native_build_worker.spl` (JIT-demoted to interpreter) | **`oom-kill`** (`Failed with result 'oom-kill'`) | `MISSING_BINARY` |

### `struct_param_mut_sibling_entry_copy_spec.spl` (Stage-2 `SIMPLE_BIN` under 6 GB cap)

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  env SIMPLE_LIB=src SIMPLE_BIN=/home/yoon/.cache/carbon-lp1-bin/stage2-84423ba4/simple \
  SIMPLE_MCDC_MODE=on /home/yoon/.cache/carbon-lp1-bin/simple-seed test \
  test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl --mode=interpreter
```

- Verdict: **`outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0`** (`22 s`, exit 0).
- Note: the child `build.stdout.log` shows `rebuilt 1` (the spec runner did not propagate `SIMPLE_MCDC_MODE=on` into the inner `native-build`); the direct 11-unit MC/DC run above is what exercised the full 11-module MC/DC closure.

## 4. Root-Cause Analysis of Remaining Seed-Only OOM

`src/compiler/80.driver/driver_build/direct_fast_path_v1.spl` is **not** at fault and was **not** modified:

- `direct_fast_path_admitted_threads_v1(2, 1)` clamps `--threads 2` to `1`.
- `direct_fast_path_serial_bound_v1(1, 11, 4)` returns `16`.
- `direct_fast_path_serial_window_v1(11, 1, 16)` returns `true`.
- `direct_fast_path_serial_policy_v1(...)` widens `small_closure_max_modules` to `16`.

On `simple-seed` specifically, the 11-unit MC/DC build still OOM-kills at 6 GB because:

1. `native_build_main.spl` (interpreted on the Rust seed) reaches **`4,010,516 KiB` (`3.82 GiB`)** coordinator peak before launching the worker loop, leaving only `2,280,940 KiB` inside the `6,291,456 KiB` cgroup cap.
2. `native_build_inproc_inline_admitted_v1` (`src/app/cli/native_build_main.spl:3877`) requires `SIMPLE_BOOTSTRAP_INTERNAL_NATIVE_BUILD_ROUTING=1` and line 4161 requires `total_scope_modules <= 1`, so on the seed the 11-unit build drops into `run_one_worker_inline_pool_v1` -> `run_native_file_worker_v1` -> `NativeFileUnitDirectInvokerV1` -> subprocess fallback (`src/app/cli/native_build_worker.spl`).
3. `src/app/cli/native_build_worker.spl` fails JIT compilation on the seed with:
   `HIR lowering error: Unsupported feature: case Native: is not a known constant or variant` (unqualified `case Native:` arms in imported modules such as `src/compiler/70.backend/linker/link.spl:303`, `src/compiler/70.backend/backend/backend_types.spl:52,134`, `src/compiler/70.backend/codegen.spl:153,158`, `src/compiler/10.frontend/generated/ast_visitor.spl:819`, `src/compiler/10.frontend/generated/ast_semantic_value.spl:1519`, `src/lib/nogc_sync_mut/sfm/loader.spl:26`, `src/lib/nogc_sync_mut/src/dl/config.spl:102`, `src/app/test_runner_new/test_runner_types.spl:166,217`) and drops to the interpreter inside the same 6 GB cgroup.

## 5. Follow-Up Required Before Closure

Because the bug row's `bug_scope_selectors` names `stage=seed, execution=native` and the seed run still OOM-kills at 6 GB, this bug is kept **`verification_pending`** (not closed):

- Either fix the remaining seed-only path (qualify unqualified `case Native:` arms in the imported modules so the seed worker does not fall back to the interpreter, and/or reduce interpreted coordinator retention in `src/app/cli/native_build_main.spl` / replay on a seed with those fixes), **or**
- Decide with the owner to close/scope this P1 to pure-Simple Stage-2 (`stage2-84423ba4/simple` passes at `2.07 GiB` cgroup peak, `3.93 GiB` below the 6 GB cap) and track the Rust seed interpreter `case Native:` JIT demotion separately.
