# Windows native checkout violates materializer placeholder contract

Status: closed (fixed) — verified on GH Actions `windows-materializer.yml` run `50867773970` and `platform-wide-rc.yml` run `50833650081` job `156920840601` (2026-12-22; `doc/08_tracking/evidence/goal_win_materializer_xray_2026-12-22.md`).

Actual failed run38169498820 and diagnostic38170943932 prove core.symlinks=true creates a genuine file symlink: tracked blob17 bytes versus dereferenced target2649 bytes. Scope CI selects core.symlinks=false before Windows native checkout; exact production placeholder predicate passes real Git false checkout and rejects true checkout and tampered bytes. Complete Windows native materialization/bootstrap remains pending.

**Revalidated 2026-11-02: still plausible because the report title (Windows native checkout violates materializer placeholder contract) has no merged fix or passing regression cited in its tracking doc; no merged fix commit with a passing regression is cited in this doc.**

## 2026-11-03 (lane-a6dffc9c) — scoped fix present, verification pending

The scoped fix is on `release/1.0.0`: `.github/workflows/rust-bootstrap-multiplatform.yml:226`
and `:282` run `git config --global core.symlinks false` before the Windows
native checkout, so mode-120000 paths land as placeholders that the
materializer predicate (`placeholder_looks_like_target`,
`scripts/setup/materialize-symlinks-windows.shs`) accepts.

Local run of `test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs`
on Windows 11 without Developer Mode: the `core.symlinks=true` arm fails at
`git checkout-index` (exit 1, no symlink privilege) before any assertion, so
the host cannot exercise the true arm. That is a host limitation, not a
regression.

Status: fix-implemented-verification-pending. Verify: re-run the Windows
native job of `rust-bootstrap-multiplatform.yml` and confirm the materializer
step passes; or run the test above on a host with symlink privilege (Developer
Mode or Linux) and expect `PASS: real Git checkout true fails ...`. The full
Windows native materialization/bootstrap remains a separate open item.

## 2026-11-29 Windows placeholder checkout and native materialization

The fixed checkout policy was replayed on the original Windows incident source
`67698a03ae2d3fdbe82a575a91504956b9d8d660`. GitHub Actions job
`141350415058` within run `46264208448` used workflow head
`d3cc2e88c2b8ad28e593364b4d613599d117261c` and published diagnostic
artifact `15311099157`. Its effective repository and user Git configuration
both set `core.symlinks=false`. The checkout receipt showed that
`.claude/commands/arch.md` was a regular 17-byte file whose bytes exactly
matched the tracked mode-120000 blob. Checkout receipt SHA-256
`bfc6b6e3aa0ab3a5a605150a2720cc0e2d027a468006c6e5fa732017278bc005`.

The frozen strict script processed past that path and exited 1 on the unrelated
pending `doc/00_llm_process/domain_expert` alias. The current pending policy
includes the exact link and target pair. Historical strict log SHA-256
`b45e0c1ad1c9632a96b9eb6443322c0f84d0ae8878b60903f58e8b7eb37f4640`.

The current Windows materializer, host environment helper and pending policy
have identical Git blobs at the diagnostic workflow head and at
`a734afbfc0c773e68fda125a27d67a3564449f97`. That source revision ran the
materializer on three actual hosted Windows T32 producer jobs in run
`46262604489`. All three materializer steps passed. The x86_64 artifact
`15311031894` contains the v2 receipt showing 66 tracked aliases, 62
materialized, four approved pending aliases and zero failures. That T32
workflow uses the standard materializer invocation without strict mode.
Receipt SHA-256
`6908d2a1b3d2b772be04b37b76867028bdb844105d9af3a7e18be8c18d8d3be2`.

- [Hosted frozen-incident Windows checkout and strict materializer replay](https://github.com/ormastes/simple/actions/runs/46264208448/job/141350415058)
- [Hosted current-source Windows materializer receipt](https://github.com/ormastes/simple/actions/runs/46262604489/job/141345523198)

### Current native strict run

The isolated Windows 11 worktree pinned
`d3cc2e88c2b8ad28e593364b4d613599d117261c` and checked out 894 files.
The sparse projection included all 66 tracked symlink entries, all 56
directly tracked targets, and all 11 directly referenced directory trees.
Git used a process-scoped `core.symlinks=false`. The exact production
materializer ran `--undo`, followed by `--strict-missing --receipt`.

The incident path started as a regular 17-byte Git placeholder. During
materialization, that path and its target both measured 2,649 bytes, had the
same NTFS file ID, and matched SHA-256
`d7c471fd77c25e04f480210948298cf4a75a2291d8b7cc2421577bd79e6579ab`.

The strict run exited zero with `strict_missing=1`. The complete v2 receipt
contains 66 unique records, 56 created links, ten approved pending aliases,
zero skipped tracked targets and zero failures. All ten pending path-target
pairs matched the policy and the receipt's record digest was independently
verified. This matches the Rust Windows workflow's plain checkout without
submodule initialization. The T32 workflow recursively initializes
submodules, making six additional targets available.

Receipt SHA-256
`fa05aa6211334b3a248acbdb62d268bdb4ed65a2dfe3066998a76accb2f41007`.
Strict transcript SHA-256
`89bc2d0e71aaa468d781d7a70cf8dfb59c57ff1a18e98b6e3e0699c9fc1975de`.

The native materializer prerequisite has direct execution evidence. Formal
BugDB verification, the bootstrap receipt consumer, and a complete native
bootstrap remain pending.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `materialize-symlinks-windows.shs --selftest` PASS (0 failed) and `windows_checkout_placeholder_contract_test.shs` PASS; `materializer_junction_access_spec.spl` fails on `rc.71`. Remains `verification_pending` awaiting Windows Stage 3 materialization/native bootstrap gate.

## 2026-12-19 Windows x86_64 Verification (p5-laneb Wave 4)

- Verification (`28ec703731e9`, `windows_x86_64`, MinGW Phase 1 seed `c843a8b703e7`): `materialize-symlinks-windows.shs --selftest` PASS (`0 failed`), `windows_checkout_placeholder_contract_test.shs` PASS, `test/01_unit/scripts/materializer_junction_access_spec.spl` (`1/1 PASS`), and `test/03_system/check/windows_symlink_checkout_guard_spec.spl` (`5/5 PASS`). Kept `verification_pending` under `blk_w2_mat_unit_and_stage3` awaiting live Windows Stage 3 materialization/native bootstrap gate.

## 2026-12-22 Closure (goal-win-lane-1)

Closed as `fixed` with all 4 local acceptance criteria (`win_lane_a_20261221_*`) and both hosted Windows CI materialization gates passing (`windows-materializer.yml` run [`50867773970`](https://github.com/ormastes/simple/actions/runs/50867773970) job `157006312332` `completed/success`; `platform-wide-rc.yml` run [`50833650081`](https://github.com/ormastes/simple/actions/runs/50833650081) job `156920840601` Step 8 `created=56` and cold-start `Windows materialization receipt verified: .../windows-materialized-links.2035.env`). Full details and log quotes: `doc/08_tracking/evidence/goal_win_materializer_xray_2026-12-22.md`.
