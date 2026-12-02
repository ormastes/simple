# JIT/loader acceptance authoring and tracking delivery

Date: 2026-12-02, Asia/Seoul. Target: `release/1.0.0`.
Authoring baseline: `1e95d2b507077effd9839857aae08a75db62a6f9`.

## Delivered source scope

Nine parallel lanes produced six step-based SSpec files with **66 authored
scenarios**: execution 6, profile admission 9, loader 10, runtime link 20,
observation 9 and qualification 12. These are source-inventory counts, not
executed/pass counts. Test helpers invoke production owners or a separately
selected CLI; no new receipt issuer, benchmark, native provider or test
framework was substituted for the implementation.

The CLI fixture requires `SIMPLE_ACCEPTANCE_CLI`, checks a stable local file's
no-follow ancestry/final identity and rejects the test process's own image.
Its explicit child selection pins `SIMPLE_BINARY` and `SIMPLE_BIN`; old users
of the existing helper retain their default behavior. Signed crash statuses
are preserved. Caller-provided artifact admission remains a prerequisite.
Windows captured-child cases need the qualified native SSpec producer and
provider. Missing prerequisites are errors, never successful user refusals.

The canonical TODO database adds **TODO739 through TODO746**. Its 633 existing
upstream records and lifecycle states are preserved; the result contains 641 records,
no duplicate IDs and eight checked curated-document anchors. Six new rows are
blocked and two are open; none is done. The backlog preserves existing shared
implementation owners and explicitly records missing native, no-provider,
benchmark, target, composition, runtime/manual and concurrency evidence.

## Review and actual execution evidence

Astra reviewed the component calls, independent oracles, native-test safety,
host ISA discrimination, setup aborts and partial-coverage claims. Corrections
removed a label-only native oracle and unconditional historical-report failure
placeholders, and abort before any saved-address access after unexpected
release success. Root additionally identified and repaired AOT test-image
self-launch. Six manual source hashes and all 66 case-title inventories were
checked against staged source blobs; the manuals disclose their authored
status and do not claim observed outputs or performance.

**Functional scenarios executed for this package: zero.**
The six companions are AUTHORED_MANUAL/AUTHORED_UNRUN, not generated evidence.
The canonical docgen smoke used an unchanged existing spec and the official
RC71 pure-Simple CLI. It reached a 2,110-file source closure and parsing 10
files, then exceeded the requested 180-second diagnostic budget. Observed
wall including termination was 196.295 seconds and sampled peak RSS was
2,566,270,976 bytes, below the 4-GiB memory guard. It produced no manual;
generator completion and zero-stub status are UNKNOWN. The
[actual diagnostic receipt](evidence/jit_loader_acceptance_docgen_2026-12-02.sdn)
is retained, with raw logs/caches preserved in the local ignored build tree.

No new native build or bootstrap attempt ran; the prior six-attempt cap was
not extended. No production readiness, branch-coverage percentage, real native
entry, board no-allocation, Bun/HotSpot win or CPU/OS support claim follows from
these authored tests. Runtime execution and canonical generation remain open
under TODO739/740, and the other product gates remain open under TODO741-746.

The ordinary source PR delivers acceptance definitions, reviewed authored
manuals and tracking records. It does not publish or qualify a runtime/release
artifact. Planning effort of 1-3 hours concerns authoring/review/landing when
tooling is usable; implementation and full acceptance execution are separate.
