# Windows: the compiler does not find llvm-mingw in ~/.simple/toolchains

- **Id:** native_windows_llvm_mingw_folder_not_found_2026-12-30
- **Severity:** P2: the link ends with an error, after all modules were compiled
- **Status:** VERIFICATION PENDING (P2) — source fixed 2026-12-30 (0970324f87), `windows_llvm_mingw_default_spec.spl` 6/6 PASS 2026-12-31; proof with a Windows release binary pending.

rc.86 on the GitHub runner windows-2025: `~/.simple/toolchains/llvm-mingw-20260922-ucrt-x86_64/bin/clang.exe` exists, and
the link ends with `[cc-detect] error: only MSVC-flavoured LLVM found (C:/Program Files/LLVM/bin/clang.exe)`.

## Found

- The folder was listed with `cmd.exe /c dir /b /ad "<folder>" 2>nul`, the quoted path inside one argument. The Rust seed
  escapes the inner quotes; `cmd.exe` then answers "The filename, directory name, or volume label syntax is incorrect", and
  the lookup returned no folder without a message. Measured on Windows 11 with the seed, for a path with a space.
- **Not proven for rc.86.** The C runtime of a native binary passes such a payload unchanged since 2026-09-06
  (`windows_command_line_private.h`), so there the listing should have worked.
- The same message also comes when the clang is found but fails its test compile. That was silent.

## Repair

- `windows_home_llvm_mingw_dirs_v1` (`runtime_compiler.spl`) lists the folder with `dir_list_or_empty`, without a process.
- A clang that is found but cannot compile the test file is now named: `[cc-detect] <path> was found but could not compile a
  test file`. If rc.86 failed for this second reason, the next run says so.
- The same pattern, repaired too: `vswhere` in `msvc.spl` is started directly; the temporary link folder in `mold.spl` is
  made and removed with the std functions. The old removal left the folder behind.

## Left as it is

`llvm_version.spl` runs a quoted `.bat` or `.cmd` with `--version`: such a file needs `cmd.exe`. It is right in a native
binary and wrong only on the seed.

## Evidence

`test/01_unit/compiler/backend/windows_llvm_mingw_default_spec.spl`: 6 of 6; 4 of 6 with the old listing and the old
temporary folder code. No llvm-mingw was installed on that PC, so a compile and link with a found one was not run.
