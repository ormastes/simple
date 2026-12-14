# Current-run trace observations

Run `bin/simple test test/01_unit/lib/test_runner/trace_transport_integrity_spec.spl --mode=interpreter`.

REQ-TRC-012 and REQ-TRC-013 require current observations for executed files.
A cached result cannot provide them. A gate reason cannot exempt execution,
a timeout or a worker error. The transport must decode to at least one event.
A started event from an interrupted worker is still an observation. The DB
lane separately reconciles it against the planned cases before qualification.

The companion `trace_transport_spec.spl` covers ordinary skipped and gated
rows, partial runs, cached events and zero result rows.
