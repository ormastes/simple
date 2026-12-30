# TODO #1590 — Windows Native `os_crypto` KAT Closure Evidence (2026-12-30)

- **TODO:** `#1590` (`configuration_specific`, `core_lib.crypto`, `P1`)
- **Linked bug:** `os_crypto_native_failures_2026_10_31` (already `closed`/`fixed` on `linux_x86_64` Stage 3)
- **Worktree source SHA:** `4a59909c10fea1cfe929e775eb00dfd0cd2f6d44` (`origin/release/1.0.0`)
- **Compiler binary:** Stage-2 MSVC `simple.exe` (pinned `cc2c5d385200`, `sha256:77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`)
- **Toolchain:** MSVC LLVM 23.1.1 (`C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin` first on `PATH`)
- **Build mode:** strict `file -> obj`, `--backend llvm --runtime-bundle core-c-bootstrap --entry-closure --threads 1`, `SIMPLE_FILE_WORKERS=1`
- **Host:** `windows_x86_64` (`DESKTOP-VMF96U6`)

## Exact Command

```powershell
& $s2 native-build `
  --target x86_64-pc-windows-msvc `
  --backend llvm `
  --runtime-bundle core-c-bootstrap `
  --entry-closure `
  --threads 1 `
  --source test/fixtures/devhub/native_os_crypto_kat `
  --source src/os `
  --source src/lib `
  --entry test/fixtures/devhub/native_os_crypto_kat/main.spl `
  -o build/os_crypto_kat.exe
& .\build\os_crypto_kat.exe
```

## Result

- **Build exit:** `TODO1590_BUILD_EXIT=0` (0 undefined `rt_tls13_aes256_gcm` symbols, 99 modules compiled/linked)
- **Artifact:** `build/os_crypto_kat.exe` (`5,477,376` bytes, `sha256:49583f0f45722a78751a4412474ab6c754bb858338e595c42401c0386297a16d`)
- **Run exit:** `TODO1590_RUN_EXIT=0`
- **Wall time:** `22m23s` (`16:00:17` -> `16:22:39` JST, including cold SCV init scan)

## Exact Output (20/20 Vectors PASS)

```text
PASS aes128gcm tc1 encrypt
PASS aes128gcm tc2 encrypt
PASS aes128gcm tc2 decrypt
PASS aes128gcm tc2 corrupt tag rejected
PASS aes128gcm tc3 encrypt
PASS aes128gcm tc3 decrypt
PASS aes128gcm tc4 encrypt
PASS aes128gcm tc4 decrypt
PASS aes256gcm tc13 encrypt
PASS aes256gcm tc14 encrypt
PASS aes256gcm tc14 decrypt
PASS aes256gcm tc14 corrupt tag rejected
PASS aes256gcm tc15 encrypt
PASS aes256gcm tc15 decrypt
PASS aes256gcm tc16 encrypt
PASS aes256gcm tc16 decrypt
PASS x25519 tv1
PASS x25519 tv2
PASS x25519 alice public
PASS x25519 ecdh shared
KAT FAILURES 0
```

## Acceptance Satisfaction

- `windows_native_kat`: satisfied on `windows_x86_64` native MSVC LLVM (`rcpt_win_1590_native_kat_20261230`, `executed_count=20`, `exit=0`, `KAT FAILURES 0`).
- Note: Verified using rebuilt Stage-2 MSVC `simple.exe` (`cc2c5d385200`, `file -> obj`); `build/os_crypto_kat.exe` executed natively on Windows x86_64 with zero linker errors.
