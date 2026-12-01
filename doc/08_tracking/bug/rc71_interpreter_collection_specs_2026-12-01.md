# RC71 interpreter collection operations exposed by focused specs

Date: 2026-12-01. Observed on the official RC71 pure-Simple full CLI, SHA-256
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`.

The first candidate loader spec exited 1 before reporting its first example:
`dict key not found: second`. The pre-existing production bucket read was
`by_symbol[owner] ?? []`, present in both the original and indexed partitioner.
A minimal inline interpreter probe with an empty dictionary printed its before
marker, then exited 1 without the after marker when evaluating that expression.
Direct assignment/indexing succeeded. An explicit key-presence guard succeeded
for absent and present buckets (outputs 0 and 8). Astra traced missing indexing
to `interpreter_places.spl`, and coalescing in `interpreter_optional.spl` evaluates
the left expression with error propagation before checking absence.

The loader repair initializes a typed empty bucket, reads the dictionary only
when `contains_key(owner)` is true, then retains the existing push/writeback.
Both backend and frontend interpreter method surfaces support `contains_key`.
This fixes first-bucket insertion without changing ownership or relocation logic.
A separate `.get` probe also failed; no `.get` workaround was adopted. The probe
alone does not establish its complete failure cause.

The JIT spec completed all five examples with wire 1 pass / 4 failures and
16 expectations. Every failed array comparison printed identical ordered fact
strings. `to_equal` delegates to value equality; RC71's interpreter compare
handles primitive/enum values and defaults other values, including arrays, to
false. The revised specs check lengths and each ordered text element, retaining
independent expected literals. This avoids relying on unsupported aggregate
equality rather than weakening the fact-order requirement. Framework/language
aggregate-equality support remains open; this patch does not implement it.

Initial logs/receipts: `rc71-candidate48-*`; minimal probes:
`rc71-dict-{inline,get-inline,has-inline,coalesce-inline}-diagnostic.*`, under
`build/jit-loader-evidence/`. Fresh `rc71-fixed-inline-*` receipts are required
before crediting the revised scenarios. These are interpreter diagnostics, not
native execution or performance qualification.

## Further retained Result-query gap

After the bucket guard, the loader run still failed before reporting an example.
The inline CLI discards the detailed error. A minimal Result-returning function
printed its after-call marker and then failed at `result.is_ok()`. Matching that
same actual `Ok(parts)`/`Err(reason)` value succeeded and returned the expected
dictionary data. A guarded loop probe likewise preserved both buckets. Logs:
`rc71-bucket-stages-inline-diagnostic.*`, `rc71-result-match-inline-diagnostic.*`
and `rc71-bucket-loop-match-inline-diagnostic.*`. No global Result-method repair
is claimed; this is a concrete retained-interpreter compatibility issue.

The focused loader specs use typed pattern matches to inspect the real returned
variants and call SPipe `fail` for unexpected variants. This retains their
original nine examples, exact values/errors, and 23 successful-path expectations.
The pending production-imported run must still supply the actual receipt.
