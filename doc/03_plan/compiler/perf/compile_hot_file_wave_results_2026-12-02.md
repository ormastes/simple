# Top-20 compile hotspot investigation: component results and deferred qualification

**Branch:** release/1.0.0
**Evidence:** historical Phase 2 run 46301005723-r2, 659 successful module receipts grouped into 158 shared MIR-to-object intervals. These are worker spans, not individual-file or exclusive CPU durations. The original ranking and acceptance requirements are in [the hotspot plan](compile_hot_file_optimization_2026-12-02.md).

Every ranked group was assigned to an isolated owner and investigated. Where the actual source allowed a narrow semantics-preserving improvement, independent Astra review, actual focused native component controls, modern SSpec coverage and the existing managed push gates were used. Where measurement or safety did not justify a change, production was left unchanged and a bounded replay plan retained. This is not full compiler or cross-platform qualification; the user deferred the compiler rebuild.

## Wave 1 (ranks 1–10)

| Rank | Owner/candidate | Outcome | Component evidence (not shard timing) |
|---:|---|---|---|
| 1 | HIR codec and snapshot | [Profile recipe](hir_codec_shard_profile_2026-12-02.md); no speculative generated change | 82.9% retained shard object bytes in generated codec, no isolated duration |
| 2 | SCV field reader | [#13671](https://github.com/ormastes/simple/pull/13671) | p95 89.749→2.043 ms; peak image HWM 24,496→2,476 KiB |
| 3 | Generic module-surface projection | [#13658](https://github.com/ormastes/simple/pull/13658) | One instead of two full impl scans; actual changed merge/dispatch fixture, digest test double, no wall-time claim |
| 4 | Unicode / IO / common types | [Profile recipe](unicode_types_shard_profile_2026-12-02.md) | Three tiny retained objects, fourth receipt no object; shared interval cannot isolate member |
| 5 | HIR positional arity | [#13673](https://github.com/ormastes/simple/pull/13673) | p95 555.82→311.58 ms; separate peak RSS 91,056→46,476 KiB; checked positional and diagnostic controls |
| 6 | MIR JSON escaping | [#13675](https://github.com/ormastes/simple/pull/13675) | p95 56.235→44.790 ms; HWM 6,172→4,528 KiB |
| 7 | Declaration intent | [#13676](https://github.com/ormastes/simple/pull/13676) | p95 88.631→29.720 ms; HWM 20,036→7,780 KiB |
| 8 | Module-surface selected export globs | [#13677](https://github.com/ormastes/simple/pull/13677) | p95 43.351→7.453 ms; peak RSS 8,420→2,660 KiB; exact row/key/bucket order |
| 9 | Callable/re-export processing | [Profile recipe](callable_reexports_shard_profile_2026-12-02.md) | No justified optimization without real diagnostic and memo/alias replay |
| 10 | Match coverage | [#13679](https://github.com/ormastes/simple/pull/13679) | p95 241.623→31.960 ms; HWM 2,484→2,488 KiB, ordered/reverse mixed cohort; exact equality plus original checked fallback |

## Wave 2 (ranks 11–20)

| Rank | Owner/candidate | Outcome | Component evidence |
|---:|---|---|---|
| 11 | Loop resource / MIR shape | [Profile recipe](loop_resource_shard_profile_2026-12-02.md) | 692 schema checks each; one build pair 23.315→22.073 s not enough for admission; production unchanged |
| 12 | Flat packed AST string sort | [Rejected candidates](flat_ast_bridge_shard_profile_2026-12-02.md) | 4,097-name p95 247.328→255.368 ms; joint time/memory ratio 2.028 |
| 13 | Nondecimal parser digit conversion | [#13681](https://github.com/ormastes/simple/pull/13681) | p95 52.337→5.047 ms, HWM 2,440→2,424 KiB; exact malformed/Unicode/overflow controls |
| 14 | IO and process owners | [Profile recipe](io_process_shard_profile_2026-12-02.md) | No safe measured source change; preserve authority and status/timeout/argv semantics |
| 15 | MIR optimizer order merge | [Rejected candidates](optimizer_patterns_shard_profile_2026-12-02.md) | Mixed input p95 regression on otherwise fast ascending variant; original behavior retained |
| 16 | SSA common-local intersection | [#13682](https://github.com/ormastes/simple/pull/13682) | p95 164.613→30.154 ms; HWM 2,248→2,236 KiB; validated strict order and original fallback |
| 17 | HIR binding-source type | [#13684](https://github.com/ormastes/simple/pull/13684) | p95 1,078.06→1,023.58 ms; HWM 156,912→149,408 KiB; exact source component fixture lowerer |
| 18 | Span intern / flat bridge | [Rejected candidates](span_bridge_shard_profile_2026-12-02.md) | Latest-file shortcut regressed adverse p95 58.8%; one-probe lookup failed an ID-control |
| 19 | Action-key textual interface headers | [#13683](https://github.com/ormastes/simple/pull/13683) | p95 66.554→26.931 ms, HWM 6,904→6,912 KiB; unchanged SHA/key owner |
| 20 | Tiered JIT hotspot source scan | [#13689](https://github.com/ormastes/simple/pull/13689) | p95 309.503→133.680 ms, peak RSS 55,060→22,392 KiB; exact all scanner facts/counters, not native JIT provider evidence |

## Additional source proxy investigations

- Aspect weaving [#13656](https://github.com/ormastes/simple/pull/13656): 10,000-instruction context-only p95 786.583→3.219 ms, mixed p95 822.494→133.098 ms. Real advice order/diagnostics preserved.
- Macro projection [#13660](https://github.com/ormastes/simple/pull/13660): imported-entry visits 65,792→256 at 256 distinct names, scope root builds 129→1 at 128 missing edges. Source-native exact sealed records and independent SHA oracle passed; structural counts, not wall time.
- AOT import cleanup [#13662](https://github.com/ormastes/simple/pull/13662): 110→104 import declarations, 313→300 named occurrences, TLDR scanner p95 1,651.1→1,507.9 µs. Executable body unchanged; omitted owners remain transitively reachable.
- Large MIR expression file [profiling recipe](expr_dispatch_profile_workload_2026-12-02.md): process-specific discriminant exemplar construction identified. No shared layout/unchecked substitution and no actual SSpec assertion pass on retained RC73; production unchanged.

## Next admitted measurement

The file-level receipt ranker [#13666](https://github.com/ormastes/simple/pull/13666) extends the existing native worker producer only under opt-in phase profiling. Native component 47 assertions passed, including positive attribution, ambiguous and failed siblings, legacy compatibility, duplicate source and top 20. Use an admitted compiler rebuilt from the current release and a single invocation's archived MIR ledger:

```sh
SIMPLE_COMPILER_PHASE_PROFILE=1 SIMPLE_FILE_WORKER_BATCH=1 <admitted-simple> native-build <exact-target-and-source-request>
<admitted-simple> run scripts/perf/rank_native_file_receipts.spl --queue=<single-mir-ledger>
```

Keep normal batching for end-to-end product measurements. Do not mix singleton diagnostic duration, shared historical intervals, per-component elapsed time or compiler CPU work. Do not sum component speedups to predict build speed. Preserve safe Rust-like array checks, remove only redundant work proven equivalent, and keep exact semantics, cache and diagnostics. Integrated modern SSpec and native/cross-target performance qualification remain pending the deferred current-source compiler rebuild. TODO755–758 remain open for that work.
