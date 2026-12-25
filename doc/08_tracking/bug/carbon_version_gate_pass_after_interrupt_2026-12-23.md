# Carbon version gate prints PASS after an interrupt, with zero packs, or after a failed digest

- **ID:** carbon_version_gate_pass_after_interrupt_2026-12-23
- **Status:** CLOSED (fixed 2026-12-23)
- **Severity:** P1
- **Source:** `scripts/build/build-carbon-libs.shs` (`--check-versions`)

## Symptom

A run stopped by `timeout` printed this, with rc 0:

```
awk: fatal: cannot open file '/tmp/carbon-lib-packs.NMu3xM/plan.tsv' ...
PASS —  pack(s) verified (rebuild= relink_only=, 0 cycles, versions valid)
```

The real verdict for that tree was FAIL (`simple_common` needed a bump).

## Causes

1. `trap "rm -rf ..." EXIT INT TERM` deleted the work dir on a signal but did
   not exit, so the script carried on without its plan table. All six traps in
   the script had this form, so `--plan`, `--explain` and `--build` did too.
2. Nothing compared the number of planned packs with the manifest.
3. The status of a pack digest was ignored. An empty digest means "no previous
   build", so an unbumped interface change passed as `cold-build`, with a full
   pack count.

## Fix

`04f9105cda9` fixed cause 1 and the zero-pack case first
(`signal_trap_without_exit_goes_on_2026-12-23.md`): a signal ends the script
with 129, 130 or 143. That exit code is kept, and the run now also prints
`ERROR — interrupted by a signal; nothing was verified`. Cause 3 and a partial
plan were still open after it. Each digest row must be a count plus three sha256 values. The plan
must have as many rows as the manifest, and more than zero.

## Evidence

- `scripts/build/build-carbon-libs.shs --selftest`, fixture (0): four cases (interrupted, empty pack count,
  failed digest, failed base digest). All four printed PASS with rc 0 on the
  old script. They give ERROR now, with rc 2, or 143 for the interrupted run.
- Reproducer: `test/01_unit/scripts/carbon_version_gate_fail_closed_repro_spec.spl`.
- Prevention: `test/01_unit/scripts/carbon_version_gate_fail_closed_prevention_spec.spl`.

A PASS from this gate without a pack count, or with `0 pack(s)`, is void. A
PASS from an older script with a count can still hide cause 3 when its log
shows `cold-build` for a pack that the base already has.
