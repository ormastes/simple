# Wave 5b Lane C — TODO #1220 Closure & Windows GNU Stage 2 Symbol Audit (2026-12-23)

- **TODO:** `#1220` (P3, `windows`, `platform_specific`, `runtime.abi_sffi`, `verification`)
- **Linked Bug:** `doc/08_tracking/bug/posix_gated_runtime_symbols_invisible_on_windows_2026-08-31.md` (closed `fixed` 2026-12-18 on `2eb09ba36368`)
- **Worktree / Branch:** `C:/dev/wt/w5b-lane-c-todo1220` (`work/w5b-lane-c-todo1220-20261223`)
- **Base Commit:** `7853f62ac3e` (`origin/release/1.0.0`)
- **Host Tools:** `C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64/bin` (`llvm-nm.exe`, `llvm-readobj.exe`) + `C:/dev/tool/msys2/usr/bin/sh.exe`
- **Build Constraint:** Zero heavy LLVM `native-build` compiles executed.

## 1. Policy Resolution (Option A Approved)

Option A is approved for TODO `#1220`, adopting the in-tree engineering recommendation in `doc/08_tracking/win32_symbol_retention_2026-12-20.md`:

1. **Retain all 11 required `rt_win32_*` functions in `libsimple_native_all.a`.** Zero symbols are deleted; all 11 have live `.spl` callers in `src/os/compositor/hosted_backend_win32.spl` and `src/os/hosted/hosted_win32_mdi_probe.spl`.
2. **Do not force-retain Win32 GUI symbols in the ordinary Windows GNU Stage 2 CLI.** Under lazy archive extraction and section garbage collection (`Runtime retention roots (3): rt_function_not_found, rt_set_args, rt_string_bytes`), the ordinary CLI is not expected to carry the unused optional Win32 backend. Consumer linkability is established by the rooted probe recorded in the linked bug doc.
3. **Preserve the existing verification contract.** Keep `scripts/check/check-windows-gnu-stage2-symbols.shs` (exit 3 = valid digest-bound evidence with missing executable symbols) and `scripts/check/unbacked_extern_baseline.target-windows.txt` / `scripts/check/check-unbacked-extern-ratchet.shs` active. No rebuild is required.

## 2. Digest-Bound CI Artifact Audit (`build-binaries.yml` Run `51179591745`)

- **Workflow Run:** `51179591745` (`Build Binaries (Linux + MinGW)`, `success`, `2026-12-22T21:53:43Z`)
- **Source Revision:** `1a535eedb5c62b50f31ff4db12e679e7f624d004` (PR #19760, merged into `release/1.0.0` at `2026-12-22T22:00:30Z`; verified ancestor of `origin/release/1.0.0` via `git merge-base --is-ancestor`, `rc=0`)
- **Target / Toolchain:** `x86_64-pc-windows-gnullvm` (`nightly-2026-09-15-x86_64-pc-windows-gnullvm`), Stage 2 build `1993 compiled, 0 cached, 0 failed`
- **Artifacts Audited (downloaded read-only from GitHub Actions):**
  - `native-authority-mingw-x86_64-1a535eedb5c62b50f31ff4db12e679e7f624d004`
  - `binary-windows-mingw-x86_64-1a535eedb5c62b50f31ff4db12e679e7f624d004`
  - `windows-stage2-link-inputs-1a535eedb5c62b50f31ff4db12e679e7f624d004`

| Artifact | Size (bytes) | SHA-256 (verified byte-for-byte) |
|---|---:|---|
| `libsimple_native_all.a` | 132,486,518 | `3c94ad9da41273e1b1bd379f7bb21ea305d4e666cdde33b88dee4b8423915f19` |
| `simple_stage2.exe` | 161,714,176 | `a07371d5a7e3e4c614c90a6678257a6d6039aff8fd370c28b93ed3795120ea2d` |
| `authority.env` | 233 | `28fec3e8490155e71d1ebb649e155f7cce093d5ed529c1562cf3b8c6d928e236` |
| `windows-stage2.log` | 6,413 | `3edfcc7a2984de9fc69a8bf2b5481e5e17873dd42b43c7b8ddd9820b89823530` |
| `windows-stage2-symbol-census.sdn` (CI) | 868 | `2e504b538ccd7e934735362fd8542f5039f6dbff1261ee830a3c2f3c3f4a3e89` |

`authority.env` matches `source_revision`, `target=x86_64-pc-windows-gnullvm`, and `native_all_sha256`. `windows-stage2.log` records:
- `Runtime retention source: /home/runner/work/simple/simple/windows-native-authority/libsimple_native_all.a defined=112728`
- `Runtime retention roots (3): rt_function_not_found, rt_set_args, rt_string_bytes`

### Symbol Counts (`llvm-nm --defined-only --extern-only --format=posix`)

| Subject | Format / Symbols | Total `defined-extern` lines | Distinct hex-addr `T` | `rt_win32_*` `T` total | Required 11 `rt_win32_*` |
|---|---|---:|---:|---:|---:|
| `libsimple_native_all.a` (`3c94ad9d...`) | COFF archive | 117,621 | 67,551 | 18 | **11/11 PRESENT** |
| `simple_stage2.exe` (`a07371d5...`) | `COFF-x86-64`, `IMAGE_FILE_EXECUTABLE_IMAGE`, unstripped `SymbolCount: 501148`, empty COFF export table | 126,940 | 102,686 | 0 | **0/11 (expected under lazy archive GC)** |
| `bootstrap-rc-1.0.0-rc.76/simple.exe` (historical reference) | `COFF-x86-64` | — | — | 14 | 11/11 PRESENT |

All 11 required `rt_win32_*` external text symbols verified present in `libsimple_native_all.a` (`3c94ad9d...`):
`rt_win32_dib_create`, `rt_win32_dib_fill_rect`, `rt_win32_dib_free`, `rt_win32_dib_present`, `rt_win32_dib_present_rect`, `rt_win32_dib_read_pixel`, `rt_win32_dib_resize`, `rt_win32_message_pump`, `rt_win32_window_close`, `rt_win32_window_new`, `rt_win32_window_resize`.

The 7 additional `rt_win32_*` `T` symbols present in `libsimple_native_all.a` are:
`rt_win32_dib_blend_rect`, `rt_win32_dib_blur`, `rt_win32_dib_gradient_v`, `rt_win32_event_lparam`, `rt_win32_event_poll`, `rt_win32_event_wparam`, `rt_win32_window_raw_hwnd`.

Control symbols confirmed present in `simple_stage2.exe` (`a07371d5...`): `rt_file_exists`, `rt_print`, `rt_set_args` (and 0 mentions of `rt_win32` anywhere in the executable symbol output).

## 3. Local Verification Runs

- `sh scripts/check/check-windows-gnu-stage2-symbols.shs --selftest`:
  - `PASS — Windows GNU Stage 2 symbol census fixtures` (`exit 0`)
- `sh scripts/check/check-unbacked-extern-ratchet.shs --selftest`:
  - `selftest: 6/6 fixtures OK`
  - `PASS — 6 selftest fixture(s) checked, 0 failures` (`exit 0`)
- `sh scripts/check/check-windows-gnu-stage2-symbols.shs` run locally against downloaded CI `51179591745` `libsimple_native_all.a` + `simple_stage2.exe` (with only the Linux runner archive path in a scratch copy of `windows-stage2.log` substituted for the local MSYS2 path, yielding `link_log_sha256: "e505b43d229e2fc43aca8b0532e74304b5a04b72312969e80565ab202e450b5d"`):
  - `INCOMPLETE — Stage 2 executable lacks 11 of 11 Win32 functions` (`exit 3`), diff vs CI `windows-stage2-symbol-census.sdn` (`2e504b53...`) is byte-for-byte identical except for `link_log_sha256`.

## 4. Local / RC Release Survey Note

- `C:/dev/simple/bin/` holds only `bootstrap-rc-1.0.0-rc.76/simple.exe` and `bin/release/x86_64-pc-windows-msvc/*` (no local `x86_64-pc-windows-gnullvm` Stage 2 pair).
- GitHub Releases `rc-1.0.0-rc.81` and `rc-1.0.0-rc.82` publish Linux/FreeBSD `.spk` and noarch libraries only (no Windows GNU assets).
- CI `build-binaries.yml` run `51179591745` is the most recent completed Windows MinGW Stage 2 build on `release/1.0.0` (all 14 subsequent runs were `cancelled` or `queued`).

## 5. Tracking Closure Summary

- `todos` row `1220`: `status` set to `closed` with Option A policy decision and CI `51179591745` evidence reference.
- `todo_scope_selectors`: retained `1220, primary, {host_os=windows, abi=gnu, stage=stage2}` and added `1220, linux_aarch64_guard, host_os, linux` so `crit_todo1220_selftest` matches its existing `linux_aarch64_gb10` receipt.
- `todo_acceptance_receipts`: appended `rcpt_w5b_1220_ci51179591745_20261223` (`pass`, `executed_count=11`, `windows_x86_64_gnullvm`, `native`, `llvm`, `stage2`, `source_sha=1a535eedb5c62b50f31ff4db12e679e7f624d004`, archive + exe SHA-256 digests).
- `todo_effort`: aligned all remaining effort rows for `1220` (`est_init_active`, `est_todo1220_remaining`, `est_diff_eval_20261219`) to `not_applicable` (`high`, blank minutes, clearing `owner_decision_required`).
- `todo_disposition`: added `completed` row referencing all 4 passing receipts for `1220`.
