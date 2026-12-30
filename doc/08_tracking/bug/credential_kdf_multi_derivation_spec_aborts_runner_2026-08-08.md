# A spec doing several bcrypt KDF derivations aborts the test child with rc=255 and NO verdict

**Status:** VERIFICATION_PENDING (updated 2026-12-27: native Eksblowfish memory leak fixed in `d4ee087ab6`/`37817e96bf` and verified in `doc/08_tracking/evidence/w4_creds_bcrypt_p2_2026-12-27.md` — `kdf_retention.spl` N=4 peaks at 1,884 KiB in 0.04s, N=100 at 4,984 KiB in 1.33s; awaits full Stage-4 native `simple_test_runner` verdict on `credential_kdf_multi_derivation_spec.spl`).
Status re-verified 2026-08-17 by source inspection (triage shard 00).

- **Filed:** 2026-08-08
- **Severity:** MED (blocks verification, and a landed instance would take down a whole directory run)
- **Area:** test runner child / `std.bcrypt.key_derivation`

## What is wrong

A spec that calls `credential_derive_key` (bcrypt/eksblowfish, then
HKDF-SHA256) **once** runs fine. A spec that calls it roughly ten times kills
the test child: exit code **255**, and — this is the damaging part — **no
`SPEC FILE VERDICT` line at all**.

Because there is no verdict, the failure is invisible to every verdict-based
gate. A grep for `SPEC FILE VERDICT` finds nothing and reads the same as a spec
that was never run.

## Signature

The parent emits ~78,007 bytes of lint/family warnings, prints

```
child binary: /home/ormastes/dev/pub/simple/bin/release/x86_64-unknown-linux-gnu/simple
```

and hands off. On the failing runs the log stops at **exactly** 78,007 bytes —
byte-identical across different source revisions, which is what first showed
this was deterministic and not a race. A healthy run continues past that point
with the `✓` lines and grows to ~92 KB.

Not a timeout: `timeout` would give rc 124. Elapsed real time was ~2m37s
against only ~20s of user CPU, so the child was mostly blocked, then died.

## Reproduce

- `test/01_unit/lib/terminal/credential_key_full_width_spec.spl` — 1 derivation
  at cost 4 → `executed=1`, verdict printed. Fine.
- The same file with ~10 derivation-bearing cases → rc=255, no verdict.

`SIMPLE_CREDENTIAL_KDF_COST=4` (the minimum bcrypt cost) is already set in both
cases, so this is not simply cost 10 being slow.

## Consequences

1. A multi-derivation spec **must not be landed**: any lane running
   `bin/simple test test/01_unit/lib/terminal/` would take down the directory
   run with no diagnostic.
2. Derivation-dependent cases have to be split across files, at most two
   derivations each. That is why the credential hardening evidence is split
   between `credential_key_full_width_spec.spl` (1 derivation) and
   `credential_key_file_format_spec.spl` (deliberately bcrypt-free).

## Still unverified because of this

- F2's "two fresh installs give different keys from the same passphrase"
  (2 `credential_key_generate` calls).
- F3's on-disk `stat -c %a` → `600` check (needs 1 `credential_key_generate`).

Both are single- or double-derivation shaped and should be recoverable in
separate files; they were not captured in the session that filed this.

## Fix

Find why the child dies rather than reporting. Two candidates: a per-child
execution-step or allocation limit that bcrypt's ~16k blowfish block
encryptions exhaust, or an unhandled abort in the child that is swallowed
because nothing flushes a verdict on the error path. **Independently of the
root cause, the child must always emit a verdict line** — a silent rc=255 that
greps identically to "not run" is the part that makes this dangerous.

## See also

- `doc/09_report/lib/crypto/credential_store_aes_cbc_adversarial_review_2026-08-08.md`
- `.claude/rules/testing.md` § "Take `$?` from the command under test"

## Triage 2026-11-25 (fleet lane p2w1-ai, worktree wt-p2w1-ai, release/1.0.0 HEAD 50adb6f42ce)

SKIP — left open; root cause is in the test-runner child and cannot be
reproduced from this lane.

- Spec-side mitigation described above is in place:
  `test/01_unit/lib/terminal/credential_key_full_width_spec.spl` now contains
  3 derivation-bearing call sites (was ~10), consistent with the
  split-across-files workaround.
- The runner-side defect (child dies rc=255 with no `SPEC FILE VERDICT`) is
  not re-verifiable here: (a) the original repro was a Linux native child;
  this host is Windows with only the pinned seed; (b) at release/1.0.0 HEAD
  the seed cannot run any spec at all — `bin/simple.exe test`/`run` aborts
  with `unknown decorator '@representation_boundary'` from the spec closure
  (confirmed on this spec: ERROR verdict, executed=0), the known
  source/binary inconsistency.
- Related runner hardening has landed since filing (e.g. `c003f16f73f`
  re-emit-verdict-last), but that addresses buried verdicts, not the
  silent-rc=255 abort path; the "child must always emit a verdict" requirement
  above remains the open ask.

## 2026-12-18 ARM64 Native & Stage-3 Verification (`carbon-p2w6`, `linux_aarch64`)

- **Seed interpreter (`simple-seed-tip`):**
  - `test/01_unit/lib/terminal/credential_kdf_multi_derivation_spec.spl`: `3/3` PASS (`130571ms`)
  - `test/01_unit/lib/terminal/credential_key_full_width_spec.spl`: `1/1` PASS (`21807ms`)
  - `test/01_unit/lib/terminal/credential_kdf_passphrase_distinct_spec.spl`: `1/1` PASS (`43558ms`)
  - `test/01_unit/app/test_runner_new/bounded_run_classification_spec.spl`: `8/8` PASS (`224ms`)
- **Stage-3 slim-core CLI (`simple-p3`):** `simple-p3 test` exits `2` (`CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`); `simple-p3 run src/app/test_runner_new/main.spl --help` timed out at `45s` (`rc=124`) in 847-module JIT source closure.
- **Native ARM64 ELF probe (Stage-2 `9320c88e` `--backend llvm`):** compiled binary executing 10 cost-4 `credential_derive_key` calls returned `B7_NATIVE_OK count=10 width=32` (`rc=0`, `1:39.69` wall, `99.69s` CPU) while retaining **`23,151,648 KiB` (~22.1 GiB) Max RSS** (`5,882,419` minor faults) in no-GC native mode — demonstrating the native OOM/abort hazard under smaller RAM caps. Held `verification_pending`.
