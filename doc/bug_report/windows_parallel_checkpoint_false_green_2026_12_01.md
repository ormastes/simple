# Parallel checkpoint false-green after completed execution

Author: Codex. Updated: 2026-12-01. Evidence: focused behavioral verification accepted by Astra.

Date: 2026-12-01. Priority: P1. Status: focused source repair verified; native and release qualification remain open.
Source baseline: c60563f04f7e09988fa0560543398866ac622f33.

Astra found that parallel normal completion wrote the global resume checkpoint
before QEMU, then returned through an early parallel return that bypassed
sequential checkpoint cleanup. A subsequent resume trusted completed path
membership, so a spec edited after its old PASS could be skipped. Independent
parallel requests also overwrote each other's progress.

The candidate repair preserves progress before QEMU in exclusively claimed
PID/timestamp-owned files. A terminal request retires only its own files;
interrupted requests retain diagnostic evidence. Parallel resume is explicitly
unsupported until a future identity-bound protocol exists, and fails nonzero
with a fresh-run command. Sequential resume refuses the shipped global
`parallel-normal-complete` reason without deleting it. Authentic sequential
checkpoint behavior is preserved; legacy global APIs are unchanged.

Regression plan and evidence status:
`doc/06_spec/01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.md`.
Disk-backed canonical-owner examples:
`test/01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.spl`.

Executed evidence on the source-bound P1
`simple-local-20261130-lazy5.exe`, SHA-256
`6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`:

- `checkpoint-unit-1`: four declared/executed examples, four passed, zero failed,
  in-development, blocked, or dropped. Root exit 0, no deadline expiry/controller
  error, all owned processes reaped, source fingerprint unchanged. MC/DC absent;
  no native qualification is implied.
- `checkpoint-cli-1`: original passing-spec prerequisite returned parent exit 1
  because parallel `--assert-ran` could not obtain structured BDD evidence.
  Parent verdict executed=0/dropped=1/unrun=1. The preserved child capture shows
  its genuine named example passed and body marker was written, but that does
  not qualify the parent run. Mutation/resume/refusal/compatibility stages did
  not execute. This boundary remains visible; there was no unchanged retry.

Evidence root:
`build/verify/windows-whole-tests-20261130/astra-followup/` in the controller
checkout. Unit and CLI request/owner/terminal/source receipts preserve exact
argv, producer/source identities and outcomes.

Subsequent retained evidence closes the focused repair:

- `checkpoint-cli-2`: a genuine original parallel example passed, with a durable
  observed-exit/count/reap receipt and a physical body marker. Its first resume
  refusal exposed a reporting defect, corrected before landing.
- `checkpoint-cli-3-remaining`: the corrected parallel resume refusal exits 5
  with `NOT_RUN`, zero executed/passed/failed cases and a visible recovery
  instruction. A fresh run of the edited fixture executes its named assertion
  and fails: one executed, zero passed, one failed. Immutable raw receipts were
  reconciled offline after a controller regex/wording error; neither case replayed.
- `checkpoint-cli-4-legacy-only`: legacy parallel progress is refused with zero
  execution and unchanged checkpoint bytes. Genuine sequential resume carries
  37 recorded passes without executing the edited body and consumes its checkpoint.
- The concurrent canonical-owner control runs two actual cases under separate
  source drivers. Completing A retires only A; B remains byte-identical while
  active and retains its evidence after interruption. This uses a bounded
  pre-QEMU control gate and does not qualify a QEMU guest.

The final manual has a current source hash, four active examples, zero stubs,
and zero blockers. Documentation and requirement comments added after the unit
run preserve its executable body, with before/after hashes retained separately.
Astra accepted the source, actual evidence, manual, and dependency review; its
notes are under the evidence root above. Structured parallel `--assert-ran`,
branch/MC/DC coverage, native/P4, whole-suite, and release qualification remain
open. The CLI behavioral controls use the existing text-evidence path with
strict actual child receipts, counts, exits and body markers.

The six bounded runtime verification slots are closed (6/6). Passing criteria
were not replayed; older closed CLI/native budgets were not reopened. Per-bug
provider usage, comparable cohort and ratio are unavailable from session tools,
so none is estimated. Structured closeout:
`doc/08_tracking/bug/windows_parallel_checkpoint_false_green_2026_12_01.sdn`.

CI run `46567447350` rejected three newly added `nil` comparisons; the other
95 structural rows passed. The correction reads once with `?? ""` and retains
the existing owner-prefix checks. Since every owner marker is nonempty, absent,
nil, empty, and foreign values still refuse, while owned values behave exactly
as before. Astra reviewed that equivalence. This syntax correction was not
used to reopen or replay the closed runtime verification budget.
