# A12 allocation lifecycle and A16 parallel reduction admission

Status: pending a qualified runtime and an agreed matched representation. Do not substitute related legacy workloads for these IDs.

## A12 — allocate, traverse and release

Use a deterministic fixed-size record corpus with explicit live-set sizes, identical values and traversal order. Record object count and an independently computed digest. Prepare and traverse the same number of records, and prove the release boundary rather than assuming that process exit or clearing a container releases all records.

Existing ownership and registry controls (scripts/check/check-memory-deallocation-ownership.shs and scripts/check/check-allocation-registry-churn.shs) are useful prerequisites. They do not by themselves establish that a cross-language fixture has equivalent object representation, ownership, allocator lifetime or live-set policy. A dense array or a foreign allocator call is a separate diagnostic lane. Match ordinary language allocator modes first; document tracing/collection/purge policy and distinguish allocated, live, committed and resident quantities.

Acceptance: small exact record vectors, empty corpus, varying live-set sizes, checked allocation failure, post-release lifecycle/ownership evidence, independent full digest, and repeated process-level samples with normal allocator policy. No forced collection or explicit purge in the main comparison unless every lane is intentionally matched.

## A16 — parallel reduction

Use the existing concurrency owner and evidence contract in test/05_perf/stress/multicore_green_cross_language_gate_spec.spl rather than relabeling cooperative scheduling as native multicore work. Specify an identical fixed total input, deterministic independent reduction oracle, worker counts 1/2/4 where supported, and real completion/join. Preserve safe array checks and data ownership: workers return private partial results, and the parent reduces them in a deterministic order.

For hosted multicore green, require actual runtime-pool execution evidence (MulticoreGreenHandle.used_runtime_pool()), acquire a supported worker provider with an admitted runtime, and pin Go GOMAXPROCS to the same CPU worker count. Native thread, cooperative-green and multicore-green modes stay separate. Do not time startup/fanout alone as a reduction throughput metric. Missing providers, unavailable cores or failed execution are explicit unavailable/failed rows, never zero or PASS.

Acceptance: exact independent result for no work and nondivisible input sizes, unchanged total work across worker counts, no data race or unsafe bounds shortcut, joined worker cleanup, separate first-task/steady/peak memory observations and per-mode provenance. Actual matched A12/A16 fixture qualification remains pending; no completed benchmark or speed claim is made.
