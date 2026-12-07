# Native-build worker RSS grows per module with the tip-built builder (rel7 OOM at 800/1672)

- **Date:** 2026-12-07
- **Severity:** high. The P4a Stage-4 build OOMs at 51 GB. The owner rule is that a build over 6 GB RSS is a bug.
- **Status:** open. The regression reproduces in an A/B on a 180-module fixture. The root cause is **not yet at file:line**; what was ruled out is listed below.
- **Area:** in-process MIR lowering and staged codegen in the `native-build` process (`SIMPLE_NATIVE_GO_TO_END=1` lane). Runtime raw-block registries.

## Builders compared

| name | binary sha256 | built by | from source |
|---|---|---|---|
| old | `84d614c3…` (`handlink-rel2-p4a/simple-debug`) | `fa94b08d…` (source `3036d54c9ef` era) | `3218affcdc0` (reltip2) |
| new | `7f567aed…` (`handlink-rel6-p4a/simple-debug`) | old builder `84d614c3` | `35861602ee8` (reltip5) |

`84d614c3` is a **binary hash, not a commit**. The two builders differ on three axes, not one:
1. builder source `3218affcdc0..35861602ee8` (1,238 commits);
2. C runtime objects (objcache `1763c6ff…` vs `b1f49e3e…`; the object set is identical, the content is not);
3. the compiler that generated each builder (`fa94b08d` vs `84d614c3`).

Do not attribute the regression to axis 1 alone.

## Evidence

### 1. Lane logs: the same input, split by phase

Per batch of about 32 modules, from `[NATIVE] codegen: … resident_kib=` (before IR translation) and `[codegen] N/N rss_mib=` (after it):

| run | builder | modules translated | MIR phase growth | IR-translation growth | RSS start→end |
|---|---|---|---|---|---|
| rel6 | old | 1553 (54 batches) | +29.1 GB (including a one-time 16.7 GB load and a +6.8 GB step at batch 21) | **+0.9 GB total** (about +1 MiB per batch) | 16.7 → 30.0 GB |
| rel7 | new | 800 (25 batches), then OOM | +40.4 GB | **+10.0 GB** (+300–1000 MiB per batch) | 14.2 → 50.4 GB |

Both phases grow with the new builder. Both builders also show the batch-21 step.

### 2. A/B reproduction: 180 modules, one host, 8 GB scope

The fixture is `.scv-seed/many.spl` (it imports `std.common.json`, `std.common.crypto.sha256` and `compiler.mir.mir_types`), giving a 180-module closure. It ran in a worktree at `35861602ee8` under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 timeout 900`, with a fresh `SIMPLE_CACHE_SCOPE` and `MALLOC_ARENA_MAX=2`.

| mode | builder | `[mir]` 50→180 RSS | peak RSS |
|---|---|---|---|
| plain `native-build` | old | 3.2 → 6.0 GB | 6.2 GB |
| plain `native-build` | new | 3.9 → 6.4 GB | 6.7 GB |
| P4 lane env + `--profile=dev --debug --no-strip --xray --mode one-binary` | old | 2.7 → **3.5 GB (flat after 100)** | **3.8 GB** |
| same | new | 2.8 → **7.6 GB** | **8.3 GB** (at the cap) |
| P4 lane env, **without** debug/xray flags | new | 2.8 → 7.6 GB | 8.3 GB |

The lane env is the `cli-debug` block of `build-phase3-phase4.shs`: `SIMPLE_BOOTSTRAP=1 SIMPLE_BOOTSTRAP_STAGE4=1 SIMPLE_STAGE4_STREAMING_SURFACES=1 SIMPLE_NATIVE_GO_TO_END=1 SIMPLE_FRONTEND_CACHE=1 SIMPLE_HIR_CACHE=1 SIMPLE_NATIVE_ARENA_DECLS=1 SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_PACKAGE_INDEX_COLD_INIT=1 SIMPLE_FILE_WORKERS=1`, `--runtime-bundle core-c-bootstrap`.

What this shows:
- The regression needs the lane env. In plain mode both builders grow about the same (+2.5–2.8 GB), and that is already a 6 GB-rule violation for both.
- **Debug/xray is not the cause.** Dropping `--debug --xray` leaves the new builder's growth unchanged. The release-mode CLI path has the same profile.

### 3. MIR section profile (`SIMPLE_MIR_SECTION_PROFILE_FILE`), RSS delta summed over 180 modules

| section transition | old | new |
|---|---|---|
| `p7_globals > s1_lowered` (body lowering in the module scope) | 1469 MiB | 2884 MiB |
| `s1_lowered > s2_promote_mir` (promote lowered `MirModule`) | 34 MiB | 873 MiB (105 MiB without debug) |
| `s2_promote_mir > s3_promote_owner` (`promote_transient_owner`) | 4 MiB | **24 MiB** |
| `s4_promote_registries > s4b_scope_end_only` (scope end) | −920 MiB | −920 MiB |
| `s5_scope_end > p0_start` (between modules: residency reload, staged codegen flush) | 309 MiB | 2109 MiB (2859 without debug) |

The growth arrives in steps of roughly a power of two, not as a smooth slope:
- promotion of `xxh3.spl`: +512 MiB;
- promotion of `file_text_session.spl`: +256 MiB;
- gap before `file_bytes.spl`: +1338 MiB, against +259 MiB on the old builder.

### 4. Large allocations under gdb (`break mmap if $x1 >= 128 MiB`)

Both builders show the same set of large allocations:
- persistent raw-registry table resizes to 512 MiB (`rt_persistent_raw_resize_locked` ← `rt_raw_register_alloc` ← `rt_alloc`);
- transient raw-registry growth to 128–256 MiB (`rt_core_transient_raw_grow`) from MIR lowering `rt_alloc` sites;
- seven 148 MiB `rt_array_repeat` allocations in `text_bytes._text_to_bytes_pure` before MIR.

The per-byte struct copy in `lib.common.encoding.host_text_boundary_v1.host_input_byte_v1` (`rt_alloc` per call: `span: HostTextByteSpanV1` passed by value) is present in **both** binaries.

So the regression is **not** a new large table. It is in sub-128 MiB allocations, which this probe does not see.

## Ruled out

- **#15095** (`promote_transient_owner` promotes 43 more fields): it is in the new builder, but the owner promotion section measures 24 MiB over 180 modules. Reverting it would bring back the use-after-free, so it is not a fix.
- **#15158** (enum `to_text`, `native_trait_thunks` registry) and **#15129**: they merged after `35861602ee8`, so they are **not** in this builder.
- **#15121** (canonical-type epoch skip): it changes the `s3` walk only; see the 24 MiB above.
- **Debug/xray/spy instrumentation**: §2.
- **llc pool / IR emission scope** (`llvm_module_ir_to_path_v1`, `backend_helpers.spl`): unchanged in range. In the 180-module run, codegen-phase growth is about 0 for both builders.
- **New module-level caches in MIR/backend/driver**: none added in range, apart from the interpreter-only ones.

## Why the per-worker budget does not stop it (task item 3)

- rel7 runs the default compile mode (`SIMPLE_FILE_WORKERS=1`, `SIMPLE_MIR_SHARDING` unset). MIR lowering and staged codegen therefore run **in the native-build process itself**. `[shard] threads=2 … worker budget=9333333 kB` applies only to HIR shard workers.
- `SIMPLE_MIR_SHARD_WORKER_KB` is priced only for MIR shard workers: `src/app/cli/native_build_main.spl:2123-2134` and `src/app/cli/file_worker_pool_refusal.spl:236-238`.
- `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB` is read in the staged lane only at `src/compiler/80.driver/driver_aot_codegen_pool_v1.spl:207-208`, to size the llc pool (`native_codegen_pool_workers_v1`).
- Nothing compares the process's own RSS against that budget. rel7 printed `budget_kib=25165824 resident_kib=50266756` and kept going until the cgroup OOM-killed it at 51.3 GB.

## Applying a fix to the running rel7

Not possible. The growth is in the builder binary `handlink-rel6-p4a/simple-debug`. A fix needs:
1. land the change;
2. a builder built from a tree with the fix, i.e. a P4a rebuild with the old builder (`84d614c3`, about 6 h; its own peak is about 30 GB);
3. hand-link it as for rel6;
4. relaunch rel7 from its warm cache. The 800 cached objects are keyed by compiler fingerprint, so a new builder recompiles all of them.

A stop-gap that does not raise caps is a smaller closure per process: `--compile-mode shard` (`SIMPLE_MIR_SHARDING=1`), so `SIMPLE_MIR_SHARD_WORKER_KB` governs each MIR worker. That has not been measured on this tree.

## Next steps

1. Bisect axis 2 against axis 1+3. Hand-link the **new** builder's Simple objects against the **old** runtime objcache (`1763c6ff…`) and rerun the §2 lane A/B. Each run takes about 10 min and fits in an 8 GB scope.
2. If the runtime is cleared, bisect the lane env knobs one at a time on the new builder (`SIMPLE_NATIVE_ARENA_DECLS`, `SIMPLE_STAGE4_STREAMING_SURFACES`, `SIMPLE_BOOTSTRAP_STAGE4`, `SIMPLE_FILE_WORKERS`). Only the lane env separates the builders.
3. Catch sub-128 MiB growth: `break rt_persistent_raw_register` with a hit counter per caller, sampled during `phase=native_staged`. Walk the frame-pointer chain; gdb's unwinder stops at the first Simple frame.
4. Separately, from the 6 GB rule: both builders grow about 15–18 MB per module in plain mode, and `process_ops.spl` lowering alone takes +829 MiB on both.

## Repro

```bash
git worktree add --detach <wt> 35861602ee8
mkdir -p <wt>/.scv-seed && cat > <wt>/.scv-seed/many.spl <<'EOF'
use std.common.json.{escape_json}
use std.common.crypto.sha256.{sha256_text}
use compiler.mir.mir_types.{MirType}

fn main() -> i64:
    print "many {escape_json("a")} {sha256_text("x").len()}"
    0
EOF
# lane env from the build-phase3-phase4.shs cli-debug block, plus
# SIMPLE_MIR_SECTION_PROFILE_FILE=<out>/sect.txt; then, per builder:
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 timeout 900 \
  <builder> native-build --runtime-bundle core-c-bootstrap --mode one-binary \
  --threads 8 --cache-dir <out>/cache --runtime-path <s2>/runtime .scv-seed/many.spl -o <out>/many
grep '^\[mir\] ' <log>   # old: 2.7 -> 3.5 GB; new: 2.8 -> 7.6 GB
```

The link step fails with `Stage4 strict profile requires an authorized compiler entry`. That is expected for a non-CLI entry and happens after the measured phases.
