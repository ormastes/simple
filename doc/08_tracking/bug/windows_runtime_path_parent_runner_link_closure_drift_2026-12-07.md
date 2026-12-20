# windows_path_parent_separator runner: link-closure drift masked by host-only toolchain gap (2026-12-07)

Status: fixed (this commit).

Related: PR #14759 (release/1.0.0 Windows sweep, lane libio) recorded
`test/01_unit/runtime/windows_path_parent_separator_spec.spl` as host-only
(class c): the pinned LLVM 23.1.1 clang-cl authority at
`C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc` was not installed on
the sweep host, so the spec's Windows branch had never executed there.
`windows_core_http_client_unavailable_2026_10_27.md` (commit e65e0e6b891)
added the WinHTTP provider to `src/runtime/runtime_native.c` and updated the
compiler's own link lanes, but not this standalone runner.

## Symptom

After provisioning the pinned toolchain
(`clang+llvm-23.1.1-x86_64-pc-windows-msvc.tar.xz` from the official
llvm-project `llvmorg-23.1.1` GitHub release, extracted to the pinned path;
`clang-cl.exe --version` reports `clang version 23.1.1`), the spec's runner
`scripts/check/check-windows-runtime-path-parent.ps1` failed at the link step
on a host with MSVC CRT/SDK include+lib paths configured:

1. `undefined symbol: WinHttpSetTimeouts` (and siblings) — the runner's
   `/link` line passed no Windows system libraries, while
   `runtime_native.c`'s WinHTTP provider (`#else /* _WIN32 */` branch,
   unconditional on `_WIN32`) references WinHttp* and other system APIs.
2. After adding the canonical system lib set, five capsule symbols remained
   undefined: `spl_f64_to_bits`, `rt_open_fd`, `rt_process_spawn_session`,
   `rt_process_run_owned_observed_bounded_value`,
   `rt_process_run_bounded_bytes`. All five are external-capsule references
   from `runtime_native.c` (e.g. the `rt_open_fd` definition at
   `runtime_native.c:930` sits inside `#if defined(SIMPLE_CORE_C_STANDALONE)`
   while the `rt_file_read_text_at_checked` reference is live under
   `_WIN32`), i.e. exactly the "link-closure drift" the stub file's header
   comment anticipates.

Both defects were invisible until now because the only lane that executes the
spec's Windows branch lacked the pinned toolchain (the class-c record above).

## Fix

- `scripts/check/check-windows-runtime-path-parent.ps1`: append the
  canonical Windows MSVC system library set already used by the compiler's
  own MSVC link lane (`src/compiler/70.backend/linker/msvc.spl:80`):
  `kernel32.lib user32.lib ws2_32.lib winhttp.lib mswsock.lib bcrypt.lib
  advapi32.lib userenv.lib ntdll.lib shell32.lib ole32.lib msvcrt.lib`.
- `test/01_unit/runtime/windows_path_parent_separator_stubs.c`: add the five
  drifted capsule symbols as `UNREACHED_STUB` entries, matching the file's
  documented pattern (abort if any becomes live in the tested call path).
  None is reachable from the `rt_path_parent_*` cases under test.

No production source, spec assertion, or tested behavior changed; the unit's
oracles are untouched.

## Verification

Host EVO-X5Pro (Windows 11, no Visual Studio installed; MSVC CRT 14.44 +
Windows SDK 10.0.26100 headers/libs provided portably via xwin splat at
`C:\dev\tool\msvc-sdk`, `link.exe` shimmed to the pinned toolchain's
`lld-link.exe`; `INCLUDE`/`LIB` set accordingly):

- `powershell.exe -NoProfile -ExecutionPolicy Bypass -File
  scripts/check/check-windows-runtime-path-parent.ps1` exits 0, stderr
  empty, stdout ends with `windows-path-parent-separator: PASS`;
  `clang_cl_version=clang version 23.1.1
  (https://github.com/llvm/llvm-project
  6dfe1677ab8dffbc6ec13d53a1e0215d75147689)`.
- `simple test test/01_unit/runtime/windows_path_parent_separator_spec.spl`
  with seed `simple-local-20261205-lazyjit-beta.exe` (seed rev 97777aa6234)
  from a clean release/1.0.0 worktree: see PR body for the recorded verdict.

## Follow-up (recorded, not in this change)

The repo documents `x86_64-pc-windows-msvc` as requiring "Visual Studio
Build Tools / Windows SDK" (`doc/07_guide/install/simple_1_0_install.md`);
hosts without it can use a portable CRT/SDK (xwin) plus an `lld-link`-as-
`link.exe` shim, as above. A repo-owned provisioning script for that layout
does not exist yet.
