# push-bug-close-evidence selftest takes ~40 min on Windows and blows the push budget

Status: OPEN (workaround only; no code fix)
Date: 2026-12-15
Area: pre-push gate `push-bug-close-evidence` (`scripts/check/check-bug-close-evidence.shs`)

## Symptom
On the Windows dev host, three pushes in a row (budgets 900 s, 1800 s, 3000 s) were
killed with "verdict unknown (exit 2)" and no verdict from this gate, blocking every
landing.

## Measured (2026-12-15, Windows 11, Git Bash)
- `sh scripts/check/check-bug-close-evidence.shs --selftest` (19 fixtures): passes,
  real 39m42s (user 17 s, sys 4m05s). Time is process-spawn and git-fixture cost, not CPU.
- Full implicit run `... origin/release/1.0.0..HEAD`: PASS, real 35m50s.
- Input-key computation (27 per-file `sha256sum` spawns, `implicit_selftest_key`):
  roughly 1-4 s per file; not the dominant cost.
- After that one full run, the next push's `push-bug-close-evidence` row took 354 s
  (parallel batch) and the push succeeded.

## Cause
The implicit run executes the whole 19-fixture selftest unless a green marker for the
exact input key exists. The marker is written only after a completed selftest, which
does not fit in the push budget here, so it is never written and every push pays the
full cost again (and is killed).

## Workaround
Run the gate once to completion (`sh scripts/check/check-bug-close-evidence.shs
origin/release/1.0.0..HEAD`, ~40 min) so the marker is recorded. The marker is keyed on
the gate script, `bug-db-shard.shs`, `sdn-seal-lib.shs`, `scripts/lib/host.shs`,
`config/check/sdn_seal_policy.sdn`, the marker library and 21 toolchain binaries, so
changing any of them (or upgrading git/sh/awk) invalidates it.

## Not fixed / not verified
- The selftest cost itself (fixture count, per-fixture git spawns) is unchanged.
- Which of the 19 fixtures dominates was not profiled.
- Whether the marker survives a different checkout or user profile was not checked.

## Fix direction
Profile per fixture and cut spawns, or build the fixture repos once and share them; keep
every fixture (no weakened check). Any change to the gate inputs must be re-primed.
