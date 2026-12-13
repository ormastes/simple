# SSpec source and configuration checks before TestDB preparation

Run `bin/simple test test/01_unit/app/test_runner_new/trace_inventory_binding_spec.spl --mode=interpreter`.

The runner supplies the selected paths, source snapshots, runner options, lane
and shard in `TraceSspecInputs`. Matching inputs preserve the canonical planned
request. Replacing a source and its digest together must still fail against the
planned inventory. A changed shard, different lane, missing snapshot or a case
extending past the supplied source must also fail before transport.

The fixtures construct unverified metadata. These checks do not prove execution,
worker environment, or persistence. The runner's trace admission gate stays closed.
