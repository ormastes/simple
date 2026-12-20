# CLI startup argv capture once — optimization and qualification

Status: source implementation and structural controls; native timing unqualified.
Tracking: existing TODO726–728 (startup/minimal artifacts). This lane improves the
full CLI route; it does not claim to shrink M00–M30 standalone executable images.

The actual native entry `src/app/cli/main.spl` previously obtained a normalized
argument array for the `--version --json` check and discarded it on fallthrough.
`cli_main_with_execution_mode` obtained the same normalized array again. Ordinary
native commands also obtained an additional raw argument array before testing the
internal worker marker. Each snapshot traverses process arguments and can allocate
text/array storage; normalization additionally copies argument references.

REQ-CLI-ARGV-01: Reuse the entry's normalized snapshot in native command dispatch,
including an empty array. Preserve the existing execution-mode wrapper and its
policy-before-argument-read ordering for other callers. The entry's JSON version
check continues to run before dispatch exactly as before.

REQ-CLI-ARGV-02: Obtain the extra raw process arguments only for a non-interpreter
execution route whose internal worker marker equals `1`; retain the existing
allowlist, source admission, payload preservation and failure receipts. The
composition-policy failure branch still obtains raw arguments for its mandatory
failure receipt.

Source acceptance: `test/05_perf/startup/cli_argv_capture_once_spec.spl` checks
snapshot use and the guard/order invariants. Existing
`cli_static_fast_path_order_spec.spl` and
`test/01_unit/app/cli/native_build_worker_routing_spec.spl` retain their coverage.
An independent structural control on the pinned baseline failed 4/4 and on this
candidate passed 4/4. This is source-level evidence, not execution of the SSpec,
allocation counts or product qualification.

TODO (existing startup verification owner): after current host compiler admission,
run those specs and actual native CLI cases: empty, `--help`, `--version`, both JSON
version orders, extra flags and errors, required child instrumentation, composition
mismatch, marked and unmarked worker entries. Run deterministic before/after
interleaved direct startup and allocation/peak-memory diagnostics; retain binary
identities, exact exit/output and data. Compare only matching fixture/profile and
host, report missing measurements as unavailable. No speedup or memory-reduction
claim before this evidence.
