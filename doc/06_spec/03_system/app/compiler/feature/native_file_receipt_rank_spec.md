# Native file-worker wall interval ranking

Executable acceptance: [native_file_receipt_rank_spec.spl](../../../../../../test/03_system/app/compiler/feature/native_file_receipt_rank_spec.spl).

## Evidence source and usage

Use the existing NativeFileWorkerReceiptV1 codec and the MIR ledger emitted by **one** native file-worker invocation. Archive that ledger and the corresponding compiler/build/target/cache identity before another run mutates it. Run the report out of band. In the existing opt-in phase-profile lane only, the worker also records the exact source path after checking one sealed HIR claim and one sealed MIR claim, matching the MIR source-path sidecar and successful complete unit status. It uses the existing timestamps, not an extra clock or normal-build file scan.

```sh
<admitted-simple> run scripts/perf/rank_native_file_receipts.spl --queue=<one-mir-ledger>
```

Do not pass the parent of multiple runs or a HIR ledger. For later measurement campaigns, a fresh isolated native build with file workers, `SIMPLE_COMPILER_PHASE_PROFILE=1` and `SIMPLE_FILE_WORKER_BATCH=1` maximizes individually attributable intervals. Keep experimental MIR forks disabled for this single-unit evidence lane. Use the existing build policy and ledger root rather than writing a second tracing framework. Preserve normal batched builds as the primary product performance baseline.

The default unit-worker receipt stamps the MIR row's start only when there was one HIR claim. Rank `obj_done_ms - hir_start_ms` only when both stamps are observed in the same successful object receipt and the optional `source_path` positive proof is present; it includes the child launch, imported dependency work, and pipeline processing. It is not exclusive CPU time or an independently measured per-phase duration. Historical receipts without the new optional proof remain unknown; their intervals cannot be promoted to a file ranking. The report displays both the canonical module and the actual claimed source path. Never join the separately keyed HIR path and MIR module tables by name. Cache state is unavailable from this receipt schema; bind it externally to the original campaign. Never infer it from a short duration.

Failed, malformed, incomplete, missing-timestamp, contradictory-clock, duplicate module or source path, and indistinguishable shared-interval rows (including intervals shared with failed/objectless siblings) cannot supply a measured rank. Exact coincident boundaries from otherwise independent workers may also be excluded conservatively. Report counts of every category, distinguish true measured zero milliseconds from unknown, and return exit status 2 when no attributable completed intervals exist.

The first ten ranked rows are the primary optimization cohort; rows eleven through twenty are the follow-up cohort. When fewer are available, leave the remainder unknown rather than filling with proxy scores. Source-size/import/macro/aspect proxy lists are distinct from measured timing. A subsequent optimization test must preserve correctness and compare cold and warm separate runs with identical target/artifact/worker policy.

## Scenarios

| Scenario | Evidence |
|---|---|
| Sort by elapsed interval rather than clock origin | Unordered input, tied wall durations with deterministic module tie-break, observed zero and unavailable cache state |
| Keep twenty rows | Twenty-five distinct valid intervals; assert rank 1, 10, 11 and 20 and complete attributable count |
| Reject non-attributable receipts | Real encoded complete, partial, failed, contradictory, missing-object and ambiguous rows; malformed and repeated field input; account for all rows |
| Shared batch boundaries | Distinct canonical names sharing the exact same boundaries are not scored twice |
| Mixed status siblings | Failed/objectless rows contribute to shared-boundary ambiguity before status filtering; historical rows without proof remain unknown |
| Source proof | Reject missing, unrelated, incomplete, or multiple HIR/MIR claims; accept only the exact source sidecar matching the sealed HIR path |
| Duplicate source identity | Two module rows claiming one source path are not independently attributable |
| Empty evidence | No invented measurement |

The scenarios exercise the production ranker and actual codec. Receipt availability and a qualified compiler build remain prerequisites for a measured hotspot list.
