# Trace source gate disposition

Run `bin/simple test test/01_unit/app/test_runner_new/trace_source_gate_spec.spl --mode=interpreter`.

For REQ-TRC-012, REQ-TRC-013 and REQ-TRC-018, capture must use the selected
source snapshots. A shard with no feature or platform declarations needs no
host decision. Worker environment verification remains mandatory.

1. Compare a complete ungated shard with path-only input. Only the former
   can resolve the gate. Admission must still fail.
2. Add a recognized feature to the last member or a platform to the first.
   Each change must retain the unresolved gate and change the configuration
   identifier relative to the same ungated paths and timeout.
3. Leave empty snapshots unresolved and reject edits made after hashing.
