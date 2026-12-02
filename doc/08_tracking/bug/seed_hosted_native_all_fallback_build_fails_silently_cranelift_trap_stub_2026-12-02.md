# Seed native-build of bootstrap_main: hosted native-all fallback build fails, stage2 silently links Cranelift trap stubs (Windows)

Date: 2026-12-02. Lane L2 of the native-lane plan. Host: Windows, llvm-mingw UCRT, Rust `x86_64-pc-windows-gnu`.

## Symptom
1. `stage2_smoke.exe native-build --backend cranelift ...` of a 5-line probe exits 1:
   `worker hit runtime NAMED TRAP spl_cranelift_new_aot_module_config_v2; the producer binary does not implement it.`
   Hint printed: "this producer links the core-c-bootstrap Cranelift trap stubs (runtime_cranelift_bridge_stub.c)".
2. The 1712-module seed build log of that stage2 (`nbsmoke/*.t3/nb.log`, also `genscore.t3` and `anyrelay.t3`) prints
   `error: could not compile simple-compiler (lib) due to 1 previous error` and then
   `Build complete: 1712 compiled, 0 failed`.

## Root cause (the two are one defect)
For a `bootstrap_main` entry, `bootstrap_hosted_native_all_runtime`
(`src/compiler_rust/compiler/src/pipeline/native_project/config.rs:299-340`) looks for `libsimple_native_all.a`
in operator/env/exe-dir roots, and as a last resort (`:339`) runs `cargo build --release -p simple-native-all`
into `<temp>/native-objects-XXXX/hosted_native_all` (`build_bootstrap_hosted_native_all_archive`, `:352-386`).
In the logged builds that cargo build died while linking the `simple-compiler` cdylib
(`x86_64-w64-mingw32-gcc` shim -> `ld.lld: error: could not open '\?\C:\dev\lanes\nbsmoke\...\out\*.rcgu.o': No such file or directory`).
In `build_bootstrap_hosted_native_all_archive`, `.status()` (`:375`) followed by `.ok()?` (`:376`) swallows spawn/IO
errors into `None`, and `if !status.success() { return None; }` (`:377-379`) swallows non-zero cargo exit into `None`.
In `selected_runtime_library` (`:718-724`), `if is_bootstrap_main_entry(&self.entry_file)` checks
`if let Some(native_all) = bootstrap_hosted_native_all_runtime(...)` (`:719-723`), so returning `None` falls through
silently past `:724` to the `CoreCBootstrap` core-C lane (`:747-756`, `build_core_c_runtime_library`).
The final link still succeeds, so the log ends in "0 failed" and the produced stage2 has only the Cranelift
bridge trap stubs. The "could not compile" line is therefore a REAL, hidden failure, not a false message.

## Artifacts & hashes (verified on disk)
- Seed binary: `C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe` (41,358,336 bytes), SHA-256 `D2E6D9E93A853E7D3C1BB1A5B25C49B7814C6486F6459FDB59E5A2234CD4C15C` (`Get-FileHash -Algorithm SHA256`).
- Seed source commit: `a044623577f34f0bb3ec9a446b348de76462d5bd` from `C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe.seed-rev` (`C:/dev/keep/seeds/simple-local-20261201-jitstatic.seed-rev` on disk records `8665b58d47e6ea67630e33fbc6d8a2945776aa6e`).
- Stage2 smoke binary: `C:/dev/lanes/nbsmoke/20261201-jitstatic.t3/stage2_smoke.exe` (53,649,920 bytes), SHA-256 `389F3C7C76D9529A0D145EFD5CEC728757CDDB3B0122B8A9ED8A4A26FF5F87AD` (`Get-FileHash -Algorithm SHA256`).

Control experiment: the identical `cargo build --release -p simple-native-all` from the same release tip with
`CARGO_TARGET_DIR=C:/dev/lanes/sna_t` (short path) finished in 5m37s and produced
`libsimple_native_all.a` (122296206 bytes). The long, nested target dir
(`C:\dev\lanes\nbsmoke\<label>.t3\native-objects-XXXX\hosted_native_all\release\build\simple-compiler\<hash>\out\...`)
is the only difference; a path-length / `\?\` verbatim-path handling problem in the llvm-mingw link of the
cdylib is the leading hypothesis and is NOT yet proven (the failing objects were not inspected).

## Workaround (proven)
- Build with `--backend llvm` (works on a trap-stub stage2).

## Candidate workaround (unverified / pending)
- Pre-build `simple-native-all` into a short target dir and pass `SIMPLE_RUNTIME_PATH=<dir>/release` to the seed
  `native-build` (hypothesis under test; end-to-end stage2 `cranelift` proof not yet completed).

## Wanted fix
- Make the fallback failure loud: when the last-resort hosted native-all build fails for a bootstrap_main
  entry and the backend is cranelift, fail or warn that the produced compiler has no Cranelift bridge, instead of
  printing "0 failed".
- Fix the cdylib link in the nested temp dir (or build only the staticlib/rlib needed, or build in a short dir).

## Second finding: stage2 needs `--source src/compiler` for specs
Stage2 `native-build --source scratch_spec --source src/lib` of a `use std.spec.*` spec fails with
`PRECLOSED_ALIAS_IMPORT_MISSING: src/lib/nogc_sync_mut/spec/skip_governance.spl|compiler.common.assurance.policy.strictness_for_profile_name`,
while the seed builds the same command line. Adding `--source src/compiler` is the workaround (verified: spec built and ran, rc 0).
