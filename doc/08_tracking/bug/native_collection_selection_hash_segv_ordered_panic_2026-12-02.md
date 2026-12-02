# Native lane: selected `hash` collection segfaults in MIR lowering; `ordered` panics on i64 keys

Date: 2026-12-02
Status: open
Found by: native arena proof (lane L1), `scripts/check/check-native-collection-arena-proof.shs`
Probe: `test/05_perf/compiler/native/collection_arena_probe.spl`

## Setup
- Seed `C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe` (41358336 bytes, sha256 `d2e6d9e93a853e7d3c1bb1a5b25c49b7814c6486f6459fdb59e5a2234cd4c15c`), release tip `e6d4cdd20ee` plus the probe update (`8c03a53ae41`).
- `native-build --backend cranelift --runtime-bundle core-c-bootstrap --entry-closure --threads 3`, warm rebuild in `C:/dev/lanes/arena_out/harness.log`: `build rc=0 secs=63` (`14.0s compile + 19.2s link = 33.2s` in `build.log`, `compiled=2 reused=670`), `overload_rejections=0` (the generic-overload risk of `transient_heap_promote_v1`, node_tree_storage.md:474, does not occur).
- The exe is run once per `PROBE_POLICY` in off, linear, hash, ordered. Note: the initial run saved in `C:/dev/lanes/arena_out/harness.log` piped the probe through `tr`, so `harness.log` recorded `missing or non-zero verdict` for `hash` and `ordered` without capturing probe `rc`. A subsequent `--run-only` verification of the same built `collection_arena_probe.exe` with `prc=$?` captured before `tr` directly observed `rc=139` (`hash`) and `rc=1` (`ordered`).

## Result
| policy | lower_module MIR | arena-scoped MIR | i64 transcript vs Dict | promote (REQ-COLLALT-05) | rc |
|---|---|---|---|---|---|
| off (Dict) | 2247 bytes | 2247 bytes | reference | n/a | 0 |
| linear | identical to off | identical to off | identical | outside=false, in-scope promote=true, keys readable after scope end | 0 |
| hash | **segfault (rc 139)** after `STEP hir`, before `STEP mir`, i.e. inside `lower_module` with the selected table | not reached | not reached | not reached | 139 |
| ordered | identical to off | identical to off | **panic: `OrderedMap key Eq and Ord disagree`** at the first i64 `put` | not reached | 1 |

The panic is raised by `ordered_map_checked_relation`, `src/lib/nogc_sync_mut/src/collections/ordered_map.spl:33-34`. The same operations pass on the interpreter lane (collection_site_alt_v1_spec.spl, REQ-COLLALT-01..06), so this is native-codegen divergence.

## Acceptance quoted
- node_tree_storage.md:489-490: selection "is for experiments until a native lane measures it" -- measured below, but two of three algorithms do not run natively.
- REQ-COLLALT-05 (collection_site_alt_v1_spec.spl:374): proven natively for `linear` only.
- mir_extern_fn_symbols_site_spec.spl:92 (arena-reclaiming entry): identical MIR for `ordered`, `linear`; not reachable for `hash`.

## Native cost (ns per point operation, 40 read rounds, loaded host, 2 runs)
| policy | i64 n=8 | i64 n=300 | text n=8 | text n=300 |
|---|---|---|---|---|
| off (Dict) | 14-27 | 17-18 | 27-28 | 27-35 |
| linear | 527-775 | 3853-3907 | 1201-1253 | 14748-14961 |
| hash, ordered | no result | no result | no result | no result |

Run 1 (`C:/dev/lanes/arena_out/harness.log`): `off` 14 / 17 / 27 / 27, `linear` 527 / 3853 / 1253 / 14748. Run 2 (`--run-only` verification): `off` 27 / 18 / 28 / 35, `linear` 775 / 3907 / 1201 / 14961. Linear is ~29x-46x slower than the Dict at 8 entries and ~217x-546x at 300 (interpreter figures in node_tree_storage.md:489 were 20x-300x).

## Next
Bisect the `hash` segfault (AdaptiveMap hash pin on the cranelift lane) and the `ordered` Eq/Ord disagreement for i64 keys (likely native comparison/`Ord` lowering). Even on `linear`, the measured native point-op cost is ~29x-546x slower than the builtin `Dict` (14-35 ns/op vs 527-14961 ns/op), so selection stays experiments-only until both correctness bugs are fixed and native selection performance is competitive with `Dict`.

## Harness gap
The probe link needs `SIMPLE_NO_STUB_FALLBACK=0`: `function_lowering.spl:250,2630,2660` call `sffi_env_get` (alias re-export `system.spl:9`), which the seed lowers to an unresolved global in this closure and leaves undefined at link (the 1712-module stage2 closure did not hit it). The stub is only reached by the debug env probes `SIMPLE_MIR_TAG_PROBE` / `SIMPLE_MIR_FIELD_TRACE`. Harness defaults `NO_STUB_FALLBACK=0`.
