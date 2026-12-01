# Native lane: selected `hash` collection segfaults in MIR lowering; `ordered` panics on i64 keys

Date: 2026-12-02
Status: open
Found by: native arena proof (lane L1), `scripts/check/check-native-collection-arena-proof.shs`
Probe: `test/05_perf/compiler/native/collection_arena_probe.spl`

## Setup
- Seed `C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe` (41358336 bytes, sha256 `d2e6d9e93a85...4c15c`), release tip `cd33e1ebde5` plus the probe commit.
- `native-build --backend cranelift --runtime-bundle core-c-bootstrap --entry-closure --threads 3`, cold build 1489 s, warm rebuild 63-137 s, 0 "selects none of the overloads" rejections (the generic-overload risk of `transient_heap_promote_v1`, node_tree_storage.md:474, does not occur).
- The exe is run once per `PROBE_POLICY` in off, linear, hash, ordered.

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

## Native cost (ns per point operation, 40 read rounds, loaded host, single run)
| policy | i64 n=8 | i64 n=300 | text n=8 | text n=300 |
|---|---|---|---|---|
| off (Dict) | 25 | 27 | 34 | 38 |
| linear | 527-972 | 3593-3853 | 977-1253 | 14605-14748 |
| hash, ordered | no result | no result | no result | no result |

Linear is about 20x slower than the Dict at 8 entries and 130-390x at 300 (interpreter figures in node_tree_storage.md:489 were 20x-300x).

## Next
Bisect the `hash` segfault (AdaptiveMap hash pin on the cranelift lane) and the `ordered` Eq/Ord disagreement for i64 keys (likely native comparison/`Ord` lowering). Selection stays experiments-only.

## Harness gap
The probe link needs `SIMPLE_NO_STUB_FALLBACK=0`: `function_lowering.spl:250,2630,2660` call `sffi_env_get` (alias re-export `system.spl:9`), which the seed lowers to an unresolved global in this closure and leaves undefined at link (the 1712-module stage2 closure did not hit it). The stub is only reached by the debug env probes `SIMPLE_MIR_TAG_PROBE` / `SIMPLE_MIR_FIELD_TRACE`. Harness: `NO_STUB_FALLBACK=0`.
