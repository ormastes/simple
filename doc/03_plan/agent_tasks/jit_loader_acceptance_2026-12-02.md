# Acceptance authoring ownership

Target: `release/1.0.0`; authoring baseline `1e95d2b507077effd9839857aae08a75db62a6f9`.

| Lane | Owner | Exclusive deliverable |
|---|---|---|
| 1 | rc73_static_diagnosis | Execution SSpec and arithmetic/marker fixtures |
| 2 | profile_admission | Profile/admission SSpec |
| 3 | loader_lifetime | Loader, mapping and cache SSpec |
| 4 | runtime_link | Public relocation API SSpec |
| 5 | observer_fold | Observation SSpec and fresh-process preinitialization fixture |
| 6 | target_matrix | Comparison and qualification contract SSpec |
| 7 | native_cache | Eight canonical TODO rows and curated requirement/backlog links |
| 8 | runner_readiness | Canonical docgen evidence and six accurately labelled authored manuals |
| 9 | astra_review | Independent architecture, oracle, native-test safety and manual review |

Root owns integration, the shared `jit_loader_acceptance_run_v1` and
`jit_loader_acceptance_read_sdn_v1` helpers, the test plan, verification report
and final merge. Other model sidecars: N/A. No lane owns another session's
dirty files or promotes an authored scenario to executed/native evidence.

Setup errors must call `fail(reason)` and return before further side effects.
Unexpected release success must abort before any saved-address access.
The shared process record preserves stdout, stderr and signed terminal status;
its SDN parser is not an authenticated evidence issuer. Astra review and
tracked source identities precede the ordinary source PR landing. Native,
performance and binary-release admission remain separate unfinished gates.
