# Private Windows gitlink checkout representation

**Status:** CLOSED (2026-12-19, `rel100-w2`) — fix landed in a7e75607f405 (`--private-windows-gitlink` pin mode, producer-controller wiring, owner fixture), verified on native Windows NTFS (`private-windows-gitlink-owner.py -v` OK in 68.638s at `e144ee68c263`) with `close_evidence` specs (`msvc_private_pin_gitlink_reproducer_spec.spl` 1/1 PASS, `msvc_private_pin_gitlink_prevention_spec.spl` 2/2 PASS). Note: hosted GH Actions `producer_only` artifact inspection remains tracked under `todo:1350`.

Central ID: `msvc_private_pin_gitlink_native_reparse_2026_11_30`.

Run 46311727902 / Windows MSVC job 141499408484 / source `34d5e266970084f751e277195fb0d9b4c8e80d27` aborted before stage 2 with `path.unreceipted-reparse`. The source pin correctly fetched the recorded SPipe commit `d83f03160925c76a6a6617f7e52c1ebb3c557fd0` through HTTPS. The exception did not report its offending path; that original CI path remains unknown. The four outer pending-link records alone do not establish the cause.

An independent real NTFS fixture used the unchanged materializer and consumer. The exact SPipe commit with ordinary child placeholders was accepted. Replacing only `.codex/commands/dev.md` or `sp_dev.md` with its Git-clean native file symlink caused `path.unreceipted-reparse`. Untracked/wrong-target/changed-HEAD controls remained rejected. The materializer normalizes outer aliases, but child aliases are a distinct private-checkout representation boundary. These results prove that boundary without claiming which path failed in CI.

The opt-in `--private-windows-gitlink` pin mode prepares only a new shared clone before publication. Child-local `core.symlinks=false`, `core.autocrlf=false`, `core.longpaths=true` and `core.hooksPath=NUL` precede the first checkout of the exact recorded gitlink. Parent and child HEAD/index, child cleanliness and private Git-directory containment are checked. The default pin mode remains separate; private mode refuses existing pins and worktree form. Exclusive staging and Windows no-replace rename preserve both a competing destination and owned failed staging. No published pin, user worktree, global Git configuration, recorded gitlink, ignored-map or consumer admission policy is rewritten.

First actual owner fixture: FAIL after 120.491 seconds, during child checkout on long filenames inside the deep owned prefix. The consumer was not reached. This exposed the need for child-local long-path support before checkout. Source review separately identified destructive generic publication and an early reuse race; both were removed from the private path before the changed fixture attempt. The original failed log/native receipt is preserved at `C:/dev/phase4-checker-evidence/msvc-private-gitlink-20261130/owner-fixture-run/`.

Changed fixture PASS once: 612.987 seconds under the existing bounded Windows Job owner with an unchanged 900-second ceiling; receipt reports complete/child-exit/native0/cleanup-not-needed. It uses local recorded SPipe objects, actual Git and the unchanged canonical consumer; no network fetch, compiler or product build occurs. Private preparation, canonical submodule update, existing/worktree refusal, ambient URL handling and competing-destination preservation passed. The unchanged consumer accepted the ordinary child and rejected both native aliases, untracked content, wrong target and changed HEAD with their expected diagnostics. The race produced actual errno17/winerror183 while preserving destination and failed staging.

The executed fixture was moved byte-identically to the explicit entry `python scripts/check/fixtures/private-windows-gitlink-owner.py -v`, keeping it outside automatic test discovery. It requires actual initialized SPipe objects; do not add it to unrelated CI rows or supply an ambient substitute. Tested/frozen fixture SHA256 is `38638d9895625793f8616cbd52460e4344e3903f08bcca4ff9c5e9703c45f537`; owner SHA256 is `370b52e973ccd9da9c7dae39ddff0fab2a42d7f855a2071e6f2d63ec7aa7b140`. Full output/native receipt, source copies and move-equivalence record remain in `C:/dev/phase4-checker-evidence/msvc-private-gitlink-20261130/owner-fixture-run-2/`. No green execution was replayed after the move. This metadata PASS is not compiler or P3 admission.

Native continuation must combine the known TLDR/planner and document fixes before dispatch. Strict stage 2/3, packaged-copy Hello, no-stub and formal producer phase gates remain unchanged. The private preparation receipt is explicitly `prepared-not-admitted`.

## 2026-12-18 Lane B post-move replay (`1d0c1f41d31e`)

- Replayed `python scripts/check/fixtures/private-windows-gitlink-owner.py -v` on native Windows NTFS against tip `1d0c1f41d31eca8ef0cd72cc795e3802a7eeae01`: `Ran 1 test in 46.910s`, `OK` (`exit 0`, `product_native_build=False`, `network_fetch=False`, `private-owner-ordinary=0`; `native-link-0/1`, `untracked`, `wrong-target`, `wrong-head` all rejected `exit 1`; `reject-published`, `reject-worktree`, `reject-ambient-url`, `reject-publication-race` passed).
- Also verified `sh test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs` (`PASS`) and `sh scripts/setup/materialize-symlinks-windows.shs --selftest` (`PASS`, 0 failed).
- Remains `fix-implemented-verification-pending` until a distinct `_spec.spl` `close_evidence` pair is added/executed per `check-bug-close-evidence.shs`.

## 2026-12-18 Lane W1 Windows Verification (`3f7adfedb100`)

- Re-verified supporting guards on Windows x86_64:
  - `sh test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs`: PASS.
  - `sh scripts/setup/materialize-symlinks-windows.shs --selftest`: PASS (`0 failed`).
- Held at `fix-implemented-verification-pending` under `blk_close_evidence_spec_pair` (fresh initialized `.spipe/spipe` NTFS replay + distinct `_spec.spl` `close_evidence` pair required).

## 2026-12-18 Lane B Re-verification (`7778627fef16`)

- `sh test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs`: `PASS` (`exit 0`).
- `sh scripts/setup/materialize-symlinks-windows.shs --selftest`: `PASS` (`0 failed`, `exit 0`).
- `python scripts/check/fixtures/private-windows-gitlink-owner.py -v` failed `rc=1` in this worktree because local `.git/modules/.spipe/spipe` lacks tree `db75f8499d948d7fcd2e079ee000eb22831c93bc`.
- Held at `fix-implemented-verification-pending` per `blk_close_evidence_spec_pair`.

## 2026-12-19 Lane W2 Windows NTFS Verification & Closure (`e144ee68c263`)

- Fetched SPipe commit `db75f8499d948d7fcd2e079ee000eb22831c93bc` into `.git/modules/.spipe/spipe` and re-ran `python scripts/check/fixtures/private-windows-gitlink-owner.py -v` on native Windows NTFS (`DESKTOP-FDTGVRA`): `Ran 1 test in 68.638s`, `OK` (`private-owner-ordinary=0`; `native-link-0/1`, `untracked`, `wrong-target`, `wrong-head` all rejected `exit 1`).
- Executed `test/01_unit/scripts/msvc_private_pin_gitlink_reproducer_spec.spl` (`1/1 PASS`) and `test/01_unit/scripts/msvc_private_pin_gitlink_prevention_spec.spl` (`2/2 PASS`) on `TIP_SEED_SIMPLE` (`ffa048e102343c43dbb2777f5b6a31983d169a84e443722d08d837b814c20402`).
- Closed `msvc_private_pin_gitlink_native_reparse_2026_11_30` with `close_evidence` pair; hosted GH Actions `producer_only` artifact inspection remains tracked under `todo:1350`.
