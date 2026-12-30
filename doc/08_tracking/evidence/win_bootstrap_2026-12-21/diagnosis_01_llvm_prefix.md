# Diagnosis 01 — Windows GNU LLVM lane prefix failure (P1 attempt 1)

Date: 2026-12-21 (lane wb-a). Stage: Phase 1 entry (before any compile).

## Exact failure

Command (background task bash-q10ot9gt):

```
sh scripts/bootstrap/bootstrap-windows.sh --full-bootstrap --stop-after-stage2 \
  --defer-stage2-compiler-tests --jobs=half --progress=<evidence>/p2_progress.log
```

Exit 1 after ~159 s (submodule init + pinned-archive materialization + symlink
materialization 62/62 links succeeded; failure is at LLVM admission, before
cargo).

Last log lines (`p2_build.log`):

```
warning: LLVM 23.1.0 admitted by major 23 (reference version 23.1.1)
warning: Windows GNU LLVM version matched, but required MinGW import library is missing: C:/llvm/install/lib/libLLVM-23.dll.a
The Windows GNU LLVM backend lane needs a MinGW LLVM prefix with a shared libLLVM DLL and its .dll.a import library (e.g. MSYS2 CLANG64); a static-only prefix is valid clang for C but is not for this lane. Use --backend=cranelift otherwise.
error: admitted LLVM 23 (any 23.x.y) not found (shared platform detection: scripts/setup/platform-detect.shs, versions: 23)
error: install LLVM or select --backend=cranelift explicitly
VERDICT — ABORTED: stage=starting exit=1 signal=none reason=starting
```

## Root cause

Resolution order in `scripts/setup/platform-detect.shs` (env
`LLVM_SYS_231_PREFIX` -> host-config `llvm_root` -> `llvm-config` on PATH ->
well-known prefixes) bound the ambient LLVM at `C:/llvm/install` (clang
23.1.0). That prefix is a **static-only** LLVM build: it has no
`lib/libLLVM-23.dll` and no `lib/libLLVM-23.dll.a` import library. The Windows
GNU (llvm-mingw UCRT) lane links the Rust seed against shared libLLVM and
hard-requires `<prefix>/lib/libLLVM-$V.dll.a` (`platform-detect.shs:232`), so
admission fails closed. The repo-managed llvm-mingw toolchain
(`llvm-mingw-20260922-ucrt-x86_64`, clang 23.1.2) only provides a partial
static libLLVM and is not a valid provider for this lane.

## Fix applied (toolchain install, recorded)

MSYS2 was already installed at `C:/msys64` (scoop), but its `clang64`
environment had no llvm package. Installed the CLANG64 shared LLVM via pacman:

```
pacman -Sy
pacman -S --noconfirm --needed mingw-w64-clang-x86_64-llvm
# -> clang64/mingw-w64-clang-x86_64-llvm 23.1.8-1 (LLVM 23.1.8, major 23 = admitted)
```

This places `C:/msys64/clang64/bin/llvm-config.exe`,
`C:/msys64/clang64/bin/libLLVM-23.dll` and `C:/msys64/clang64/lib/libLLVM-23.dll.a`,
which is exactly the "MSYS2 CLANG64" provider named in the lane's own error
message. Disk cost ~1 GB on C: (43 GB free before install).

## Retry plan

Re-run the identical bootstrap command; `platform-detect.shs` well-known
prefix `${MSYS2_ROOT:-/c/msys64}/clang64` will now satisfy
`_llvm_try_prefix` for major 23 and export `LLVM_SYS_231_PREFIX`.
