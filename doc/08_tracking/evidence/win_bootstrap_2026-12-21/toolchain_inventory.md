# Windows bootstrap host inventory — 2026-12-21 (lane wb-a)
date: 2026-12-21T18:37:37+09:00
host: MINGW64_NT-10.0-26300 DESKTOP-5A4V03J 3.6.10-710e5275.x86_64 2026-07-28 09:32 UTC x86_64 Msys
cpus: 12  ram_total_gb: 31.7  ram_free_gb_at_start: 20.1

## Toolchain versions
- clang (ambient /c/llvm/install/bin): clang version 23.1.0
- x86_64-w64-mingw32-clang wrapper: clang version 23.1.0
- repo-managed llvm-mingw: /d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
  - clang: clang version 23.1.2 (https://github.com/llvm/llvm-project.git 85ac560262434c9ccfc0c183ec22d4138ed647fb)
  - ld.lld: LLD 23.1.2 (https://github.com/llvm/llvm-project.git 85ac560262434c9ccfc0c183ec22d4138ed647fb) (compatible with GNU linkers)
- llvm-ar (ambient):   LLVM version 23.1.0
- gcc (ambient, not used by gnu lane): gcc.exe (MinGW-W64 x86_64-ucrt-posix-seh, built by Brecht Sanders, r1) 16.2.0
- rustc: rustc 1.100.0-nightly (215a8af4b 2026-09-15)
- cargo: cargo 1.100.0-nightly (7941be6fb 2026-09-11)
- cmake: cmake version 4.4.2
- ninja: 1.13.2
- python: Python 3.14.7 (PYTHONUTF8=1)
- git: git version 2.55.0.windows.5
- gh: gh version 2.100.0 (2026-09-03)

Repo-managed toolchain root: SIMPLE_TOOLCHAINS_ROOT=/d/dev/simple-toolchains (default ~/.simple/toolchains absent)
