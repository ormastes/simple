# Identity-aware bounded observer profile fold

Status: source implementation and authored executable specifications; **not executed or qualified**. Baseline `3d65bbd567d` on `release/1.0.0`. The existing native-build cap remains unchanged.

The observer wire and provider code-retention contract remain frozen. `TraceProfileV2` identifies a function by module instance, generation and function ID. It records observed entries separately from completed calls and retains producer ticks with explicit clock domain/frequency metadata. Empty domain or zero frequency means conversion is unknown; no nanosecond conversion is performed.

`trace_profile_start_v2` / `append_v2` / `snapshot_v2` consume chunks without retaining event history. Function, context and per-context depth capacities are explicit. Exhaustion increments `capacity_drops`; it cannot close an older recursive frame. Context sequences are checked where present. Zero sequence remains usable only as explicitly unsequenced evidence. Counters saturate rather than wrap.

Loss, transitions, completion and damaged-span controls terminate affected open stacks. A context-zero boundary affects all contexts. A sequence gap prevents pairing across the unknown region. Backwards context timestamps taint active timing. Abandoned children make the enclosing span's timing incomplete rather than reporting precise exclusive time. Matched completed calls remain distinguishable from valid measured durations. `open_entries`, `incomplete_calls`, invalid spans, discontinuities and capacity drops are retained as distinct facts.

Spy's CLI now uses the V2 fold and prints full identity plus raw ticks and unknown clock conversion. Its decoder calls `trace_profile_interrupt_v2` at rejected records or a truncated tail, so valid edges on opposite sides of undecodable data cannot become a precise span. Decoder and fold share the existing event codec; no new wire parser or fake observer event is introduced.

## Compatibility limits

The public V1 record layouts and helpers remain. Their historical `inclusive_ns` / `exclusive_ns` names still contain raw producer ticks, not verified nanoseconds. They are a deprecated compatibility projection, not sufficient new evidence. IDs colliding across module/generation identities are omitted from that projection; name-only lookup returns `None` rather than conflating them. The existing perf-metrics and Xray container/spy V1 APIs still consume that limited projection and need a separate reviewed migration before identity-aware claims.

The V1 damaged-stream expectations change deliberately: an abandoned child or inconsistent parent clock no longer yields a precise parent duration. Existing well-formed arithmetic is unchanged. Actual source/runtime execution must verify this, particularly array value semantics in incremental snapshots.

## Verification inventory

Authored, unexecuted: `test/01_unit/lib/common/trace/observer_profile_v2_spec.spl` (19 scenarios) and `test/01_unit/app/spy/spy_profile_v2_report_spec.spl` (3 scenarios). They cover identity collisions, interleaved contexts, clock metadata, unsequenced edges, scoped/global loss, sequence gaps, transitions/completion, undecodable boundaries, incremental snapshots, depth refusal and invalid timing. Existing V1 damaged-span assertions were adjusted to refuse guessed timing.

Pending: admitted executable SSpec results and counts; existing V1/perf/Spy system regressions; generated/manual mirrors; compiler/lib/MCP/LSP gates; disabled/enabled overhead and RSS measurements. No PASS, performance improvement, native CPU/OS support or release qualification is asserted.

## Review corrections and scope

Per-context Transition and Completion records participate in sequence tracking before their pairing boundary is applied. Thus Transition sequence 1 followed by Entry 4 and Exit 5 cannot claim complete evidence. A context-zero global control clears stacks without inventing a context sequence or erasing known per-context sequence history.

V2 rejects raw edges with zero module, function, site or context identity, increments `invalid_edges`, and invalidates the affected stack (all stacks for unknown context zero). The wire decoder only establishes record shape, not manifest validity. These checks still do not establish provider issuance or semantic optimization authority.

V1's explicitly selected internal compatibility path preserves existing synthetic XrayContainer events, whose module/context/generation/sequence are zero. It neither changes those retained IDs nor admits them as V2 native evidence. The new legacy-container regression asserts V1 counts while V2 rejects the same records.

Rows aggregate all contexts for an exact module/generation/function identity. Context IDs separate pairing stacks, but per-context aggregates are not retained. Therefore this API cannot establish a context-specific native-region, latency or attribution claim. Such a consumer needs a separately scoped capture or a versioned context-aware result; it must not infer a context filter from this aggregate.

Root's first attempted execution of the original 13 scenarios with retained RC71 reached the describe after HIR, then failed the snippet without assertion receipts. No 13-scenario PASS was obtained; no unchanged rerun is authorized by this note. The six review regressions increase authored inventory only.

V2 fold state belongs to one capture/session. Concatenating independently attached arenas with reused numeric identities is unsupported; restarted sequences can conservatively disclose discontinuities and identity aggregation. This does not establish cross-session profile identity.
