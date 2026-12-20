# SMF v1.3 trailer `platform`/`arch` bytes differ between identical builds (2026-12-09)

Status: OPEN. Found while proving byte identity for the token interner owner
follow-up (PR branch `work/lexer-intern-owner-20261209`); not caused by it.

## Observation

One stage2 binary, one pinned tree, one command, run twice:

- stage2 `07f901c6431300e9` (release/1.0.0 `e29f4077340`, aarch64 Linux),
  `native-build --target aarch64-unknown-linux-gnu --backend llvm
  --runtime-bundle core-c-bootstrap --entry-closure --mode dynload` of
  `src/app/test_runner_new/main.spl`, `SIMPLE_FILE_WORKERS=0`,
  `SIMPLE_MIR_SHARDING=1 SIMPLE_MIR_SHARD_COUNT=8`, fresh cache dir at one
  fixed path, cwd the same pinned worktree.
- Both runs: 233 objects byte-identical, linked `a.out` byte-identical.
- The one SMF (`..._src_app_test_runner_new_main.smf`, 26,829 bytes) differs in
  exactly 2 bytes: trailer offsets 6 and 7 (EOF-96 + 6, + 7), the
  `platform` and `arch` fields of the v1.3 header
  (`src/spec/artifact/smf_v1_2.sdn`: `platform {offset: 6}`, `arch {offset: 7}`).
  Values seen: `f1 71`, `61 e1`; a stage2 with an unrelated frontend change
  wrote `21 a1`. None is a valid `Platform`/`Arch` code.

## Likely cause (not verified)

The trailer is written by `SmfHeader.to_bytes()` -> `leading_bytes()`
(`src/compiler/70.backend/linker/smf_header.spl`), which pushes
`self.platform` / `self.arch` as filled by `set_platform(platform.to_u8())`
/ `set_arch(...)` (`smf_enums.spl`). Values that change per run and are not
enum codes look like uninitialised or pointer-derived bytes in the native
lowering of that path. Not bisected.

## Impact

- Any byte-identity proof over SMF parts must mask these two bytes or it
  reports a difference for identical inputs.
- A reader that dispatches on `platform`/`arch` gets garbage.
