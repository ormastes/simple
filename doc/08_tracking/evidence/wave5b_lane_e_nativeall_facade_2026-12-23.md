# Wave 5B Lane E — `nativeall_text_byte_facade_exports_missing_2026_11_07` (2026-12-23)

- **Worktree:** `C:/dev/wt/w5b-lane-e-nativeall`
- **Branch:** `work/w5b-lane-e-nativeall-20261223` (from `origin/release/1.0.0` @ `52dcf608d55a0efa372dcaac53ea5cdb54831391`)
- **Host / Environment:** `windows_x86_64` (Visual Studio 2022 Community MSVC `14.44.35207`, Windows SDK `10.0.26100.0`)
- **Verdict:** **PASS — CLOSED (`fixed`)**

## Artifacts & Digests

| Artifact | Path | Size (bytes) | SHA-256 |
| --- | --- | ---: | --- |
| `simple_native_all.lib` (p4-runtime) | `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost/p4-runtime/simple_native_all.lib` | 120,223,744 | `28f5d8d04a77a2d456255739086f1dd0ef52ae6d4c111c676e979526c27e4ab7` |
| `simple_native_all.lib` (pinned-src copy) | `C:/dev/wt-goal-w2-bootstrap/build/bootstrap/pinned-src/pinned-e645221d6c30/build/c/fcc4a72f8612/x86_64-pc-windows-msvc/bootstrap/simple_native_all.lib` | 120,223,744 | `28f5d8d04a77a2d456255739086f1dd0ef52ae6d4c111c676e979526c27e4ab7` |
| `LLVM-C.lib` (copied to short scratch path) | `pinned-e645221d6c30/.../LLVM-C.lib` | 299,868 | `f8b52031f1e5b547bb94c7ef7d6a0b00893bcde5ea72cc7bc124ab934d2acad6` |
| `facade9.dll` (standalone link output) | scratch `linktest/facade9.dll` | — | `36cc2abde3fb9b607e9b47a259fbf101299adf2da3b6f1b72ace94f4fafe7efd` |
| `SEED` (`simple.exe`) | `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe` | — | `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` |
| `P3A` (`simple.exe`) | `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost/phase3-a/simple.exe` | 124,051,456 | `66a954badd2d256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd` |

Source equivalence check:
- `pinned-e645221d6c30/src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs` lines 3061–3075 match `HEAD` (`52dcf608d55a0efa372dcaac53ea5cdb54831391`) lines 3097–3111 verbatim for both `rt_string_to_byte_array` and `rt_string_from_byte_array`.

## 1. `crit_archive_supplies_facade` — PASS

Tool note: MSYS2 mingw64 `lld-link`, `llvm-nm`, and `llvm-ar` exited `-1073741515` (`0xC0000135`, missing runtime DLL), so VS 2022 MSVC `14.44.35207` `dumpbin.exe` and `link.exe` were used directly.

### Archive Symbol Check (`dumpbin /LINKERMEMBER:2`)

```
       9A rt_string_from_byte_array
       9A rt_string_to_byte_array
rc=0
```

Member `9A` (archive offset `66111D4`):
`simple_native_all-926988498091aa03.simple_runtime.simple_runtime.c4bad28c4e5d5df3-cgu.08.rcgu.o.rcgu.o`

### Standalone MSVC Archive Link (`/MAP`)

Command (run inside `vcvars64.bat`, no C runtime object files, no `runtime_core_io_exports.c`, only `simple_native_all.lib` + `LLVM-C.lib` + standard Windows SDK/MSVC import libraries):

```
link.exe /NOLOGO /DLL /MACHINE:X64 \
  /INCLUDE:rt_string_to_byte_array /INCLUDE:rt_string_from_byte_array \
  /MAP:facade9.map /OUT:facade9.dll \
  simple_native_all.lib LLVM-C.lib \
  advapi32.lib bcrypt.lib kernel32.lib ntdll.lib userenv.lib ws2_32.lib \
  dbghelp.lib synchronization.lib ole32.lib oleaut32.lib winhttp.lib \
  mswsock.lib shell32.lib user32.lib gdi32.lib secur32.lib crypt32.lib \
  ncrypt.lib iphlpapi.lib pdh.lib psapi.lib winmm.lib shlwapi.lib \
  version.lib msvcrt.lib vcruntime.lib ucrt.lib legacy_stdio_definitions.lib
```

Result:
- `LINK9_RC=0` (zero errors; only `warning LNK4001: no object files specified; libraries used`)
- `facade9.map` size: `6,641,981` bytes
- Note on `/NOENTRY`: `simple_native_all.lib` embeds `/DEFAULTLIB:msvcrt.lib`, whose `utility.obj` (pulled by `atexit`) requires the standard DLL CRT entry `_DllMainCRTStartup` helpers. Linking with `/DLL` (without `/NOENTRY`) resolved all CRT references cleanly with zero extra objects or stubs.
- Exact map lines proving both facade symbols come from `simple_runtime` inside `simple_native_all.lib`:

```
 0001:000112ba       rt_string_from_byte_array  00000001800122ba f   simple_native_all:simple_native_all-926988498091aa03.simple_runtime.simple_runtime.c4bad28c4e5d5df3-cgu.08.rcgu.o.rcgu.o
 0001:000112da       rt_string_to_byte_array    00000001800122da f   simple_native_all:simple_native_all-926988498091aa03.simple_runtime.simple_runtime.c4bad28c4e5d5df3-cgu.08.rcgu.o.rcgu.o
```

## 2. Spec Runs

- `test/01_unit/scripts/text_byte_facade_exports_prevention_spec.spl` (Windows `SEED`, `--mode=interpreter`):
  ```
  byte array conversions of the runtime
    ✓ are exported when a library declares them

  1 example, 0 failures
  SPEC FILE VERDICT: test/01_unit/scripts/text_byte_facade_exports_prevention_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0
  PREV_RC=0
  ```
- `test/01_unit/scripts/text_byte_facade_native_spec.spl` (not deciding per `vpclean_l4_batch3_2026-12-23.md` and `blk_vpl4_archive_owner`, because hosted links compile `runtime_core_io_exports.c`):
  - Attempted with `SEED`: cancelled after child `simple.exe` reached `3,635.8 MB` RSS.
  - Attempted with `P3A`: failed outside checkout (`SCV-E-ADMISSION: source-inventory-scope-unsupported`); inside checkout via `sh`, entered a fresh-worktree cold SCV scan (`[scv] cold-init scan progress=5000/112027 events=4751` after ~65s) and was cancelled to avoid blocking the lane on a non-deciding hosted link.

## 3. Disposition

- Blocker `blk_vpl4_archive_owner` satisfied and cleared.
- Accepted receipt: `rcpt_w5be_win_nativeall_facade` (`pass`, `executed_count=2`, `environment_id=windows_x86_64`, `backend=msvc`, `stage=bootstrap`, `artifact_digest=28f5d8d04a77a2d456255739086f1dd0ef52ae6d4c111c676e979526c27e4ab7`).
- Status: `closed`, disposition: `fixed`, closure: `fixed` / `closed`.
