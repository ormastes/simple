# qemu_runner_extended_spec deletes the tracked scripts/os/make_os_disk.shs — 2026-12-23

- **Status:** open
- **Found by:** a baseline run on `release/1.0.0` at `c8350b708a6`
- **Severity:** medium: a test run removes a tracked source file

## Symptom

`simple test test/01_unit/os/qemu_runner_extended_spec.spl`, run alone, reports 28 of 29
passed. "materializes representative board bundle outputs through deterministic host-side
shims" fails with `expected false to equal true`, and `git status` then shows
`D scripts/os/make_os_disk.shs`.

## Root cause

`install_board_bundle_tooling_shims` creates `<root>/backup/scripts` and `<root>/backup/bin`,
but moves the script to `<root>/backup/scripts/os/`, which does not exist. The `mv` fails and
the installer returns false. `restore_board_bundle_tooling` then runs `rm -f` on the original,
which has no backup to restore. The same pattern is in `qemu_runner_desktop_spec.spl` and
`qemu_runner_desktop_extended_spec.spl`.

## Unblock condition

Create `<root>/backup/scripts/os` before the move, and remove an installed shim only when its
backup exists. Until then, restore the file with `git checkout HEAD -- scripts/os/make_os_disk.shs`.
