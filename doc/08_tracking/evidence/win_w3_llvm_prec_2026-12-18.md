# Win W3-2 LLVM Precedence Verification Evidence (2026-12-18)

**Lane:** W3-2 (`Win W3-2 LLVM Precedence`)
**Host:** Windows x86_64
**Base branch / SHA:** `origin/release/1.0.0` at `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a`
**Work branch:** `work/rel100-w3-llvm-prec-20261218`
**Assigned TODO:** `1438` (`windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22`)
**Interpreter binary:** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`)

---

## Summary & Closure Assessment

- **Closable:** `NO` — `1438: NOT_CLOSABLE (external host copies / i686 release compiler acceptance)`.
- **Bug shard status:** Retained `verification_pending` on `doc/08_tracking/bug/db/windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22.sdn` because `blk_w3_llvm_activation_external_hosts` (`Confirm external host-local activation copies and i686-w64-mingw32 compiler acceptance on release build lane`) depends on external host-local activation copies outside the repository and `i686-w64-mingw32` release compiler acceptance.
- **CU-015 SSpec pair completed:**
  - Reproducer: `test/01_unit/scripts/llvm_env_mingw_precedence_spec.spl` (`3 total, 3 passed, 0 failed`)
  - Prevention: `test/01_unit/scripts/llvm_env_mingw_precedence_prevention_spec.spl` (`3 total, 3 passed, 0 failed`)
  - Added using stdlib facades (`std.nogc_sync_mut.io.process_ops`, `std.nogc_sync_mut.io.file_ops`, `std.nogc_sync_mut.io.env_ops`), zero stubs, zero `pass_todo`, zero `expect(true).to_equal(true)`.

---

## Verification Commands & Outputs

1. **Combined SSpec run (`--mode=interpreter`):**
   - Command: `SIMPLE_LIB=C:\dev\wt-w3-llvm-prec\src C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe test test\01_unit\scripts\llvm_env_mingw_precedence_spec.spl test\01_unit\scripts\llvm_env_mingw_precedence_prevention_spec.spl --mode=interpreter`
   - `test\01_unit\scripts\llvm_env_mingw_precedence_spec.spl`: `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`3 total, 3 passed, 0 failed`)
   - `test\01_unit\scripts\llvm_env_mingw_precedence_prevention_spec.spl`: `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`3 total, 3 passed, 0 failed`)
   - Exit code: `0`

2. **Shell precedence selftest:**
   - Command: `C:\dev\tool\Git\bin\bash.exe -lc 'sh scripts/check/check-llvm-env-mingw-precedence.shs --selftest'`
   - Output:
     - `ok   - auto-discovery under HOME -> x86_64-w64-windows-gnu`
     - `ok   - SIMPLE_LLVM_MINGW_ROOT override -> x86_64-w64-windows-gnu`
     - `ok   - LLVM_MINGW_ROOT override -> x86_64-w64-windows-gnu`
     - `ok   - control: no llvm-mingw -> x86_64-pc-windows-msvc`
     - `PASS - 4 fixture(s) checked, 0 failed` (exit `0`)

3. **Prevention spec coverage (`llvm_env_mingw_precedence_prevention_spec.spl`):**
   - Executes `scripts/check/check-llvm-env-mingw-precedence.shs --selftest` via `resolve_shell_argv` + `process_run_bounded`.
   - Verifies isolated Windows activation across `HOME/.simple/toolchains/llvm-mingw-*-ucrt-x86_64` auto-discovery (skipping incomplete newer dir), `SIMPLE_LLVM_MINGW_ROOT` (`D:/LLVM MinGW` with spaces), `LLVM_MINGW_ROOT`, and PATH-only `i686-w64-mingw32-clang` behind MSVC `bin`, plus negative control (`no_mingw`):
     - `clang -dumpmachine` -> `x86_64-w64-windows-gnu`
     - `x86_64-w64-mingw32-clang -dumpmachine` -> `x86_64-w64-windows-gnu`
     - `i686-w64-mingw32-clang -dumpmachine` -> `i686-w64-windows-gnu`
     - `CC` and `CC_x86_64_pc_windows_msvc` -> `<msvc>/bin/clang-cl.exe`
     - Pre-set `CXX=g++` cleared (`CXX` unset per MSVC C-only contract)
     - `LD` and `SIMPLE_LLD` -> `<msvc>/bin/lld-link.exe`
   - Verifies live Windows host toolchain activation (`C:/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc` + `C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64`) selecting GNU `x86_64`/`i686` drivers while keeping `CC` / `CC_x86_64_pc_windows_msvc` on `clang-cl.exe` and `CXX` unset.
