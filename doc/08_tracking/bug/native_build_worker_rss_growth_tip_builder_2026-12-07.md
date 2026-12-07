# Native-build worker RSS grows per module with the tip-built builder (rel7 OOM at 800/1672)

- **Date:** 2026-12-07
- **Severity:** high. The P4a Stage-4 build OOMs at 51 GB. The owner rule is that a build over 6 GB RSS is a bug.
- **Status:** root cause found (2026-12-08, §0). Fix PR open: native-build opens its BuildCache with an empty `.tldr` companion root. **Owner decision pending**: this turns macro RR off for native-build again. The fix is emulated on the real builder; it is not verified on a rebuilt builder (that needs a P4a rebuild).
- **Area:** in-process MIR lowering and staged codegen in the `native-build` process (`SIMPLE_NATIVE_GO_TO_END=1` lane). Runtime raw-block registries.

## 0. Root cause (2026-12-08)

7b98b135dd0 ("wire BuildCache tldr_root from SIMPLE_FRONTEND_CACHE_DIR") made every
`BuildCache.load`/`.empty` bind `tldr_root` from `SIMPLE_FRONTEND_CACHE_DIR`
(`src/compiler/80.driver/driver_build/incremental.spl` `_incremental_default_tldr_root_v1`).
The P4 lane sets that variable. From then on every native `update_entry` runs:

`build_cache_record_entry_with_fp` -> `incremental_macro_input_root_record_v1`
-> `macro_rr_module_state_refresh_v1` (`cache/macro_rr_inventory_v1.spl`)
-> `_module_artifacts_emit_impl_v1` (`cache/module_artifacts_v1.spl`).

That is a second full `parse_full_frontend` of the module, plus macro projection
and section rendering, to write a `.tldr` companion. It runs outside any transient
scope, so none of it is reclaimed.

Evidence, all from the new builder on the §2 fixture with the lane env:

| run | change from lane env | RSS at module 64 / 96 / 120 |
|---|---|---|
| old builder | none | 3.31 / 3.32 / 3.62 GB |
| new builder | none | 3.96 / 4.48 / 6.13 GB |
| new, old runtime objcache hand-linked | runtime objects only | 3.26 (at codegen start) -> OOM at 8 GB (rc 137) |
| k1 | drop STAGE4, STREAMING_SURFACES, GO_TO_END | 4.13 at 64; 4.64 at 96 (bad) |
| k2 | drop frontend/HIR cache, arena decls, stub, cold-init | 3.31 / 3.33 / 3.63 (good) |
| k4 | drop HIR cache only | 3.96 at 64 (bad) |
| k5 | drop `SIMPLE_FRONTEND_CACHE(_DIR)` only | 3.31 / 3.33 (good, no `.tldr` written) |
| k6 | `SIMPLE_FRONTEND_CACHE=0`, dir kept | 3.60 / 4.52 / 5.88 (bad, `.tldr` written) |
| gdb: skip `_module_artifacts_emit_impl_v1` after the first call | none | **3.32 / 3.34 / 3.64** (good) |

The runtime objcache is not the cause, and neither is the frontend artifact cache.
The `.tldr` companion root is the trigger, and the emit is the mechanism.

Live-heap retention, measured with `malloc_info` at entry and return of each call
under gdb, over 71 records: the record path kept **845 MB**, which is 69% of all
in-use growth over that span. That is about 12 MB per module. For 26 records broken
down, the record path kept 375 MB: the emit 330 MB (88%) and `parse_full_frontend`
alone 209 MB (56%). Over 800 modules, 12 MB each is about 10 GB, which matches
rel7's +10 GB IR-phase excess (§1).

**Fix (owner decision):** `driver_aot_native_output.spl` opens its cache with
`build_cache_open_native_v1` = `build_cache_open_with_tldr_v1(path, "")`, which is
what the old builder did. REQ-MACRO-RR-001 is unchanged, because the generic
`build_cache_open` still binds from the env. The cost is no macro RR invalidation
in native-build; `macro ` header edits are still caught by `source_interface_parts`.

**Follow-up (not in this PR):** make the emit reclaimable, then re-enable it. The
only in-repo discard-parse protocol
(`driver_frozen_semantic_prerequisites_v1.spl`) needs an idle driver and ends in
`ast_reset()` plus lexer and interner resets. The emit also reads macro facts from
the global parser pools after the parse. So a transient-scope wrap in the middle of
a build is not safe without a rebuilt builder to verify it. That needs a
higher-model lane.

**rel7c stop-gap (unmeasured, not applied):** relaunch without
`SIMPLE_FRONTEND_CACHE_DIR`.
- It is in `NATIVE_BUILD_MODULE_EXCLUDED_FIELDS_V1`, so the cached `.o` files should survive.
- Zero-work admission and the frontend parse cache are lost (k5 wrote no artifacts).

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

1. Done (2026-12-08): the runtime objcache is cleared (§0, hand-linked hybrid).
2. Done (2026-12-08): knob bisection -> `SIMPLE_FRONTEND_CACHE_DIR` -> `.tldr` emit (§0).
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
