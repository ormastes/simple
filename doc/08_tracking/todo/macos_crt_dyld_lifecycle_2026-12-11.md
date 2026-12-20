# macOS CRT dyld/libSystem lifecycle qualification

- **Status:** OPEN (P3), implementation and CI wiring present, native execution pending
- **Owner:** unassigned macOS CRT follow-up
- **Baseline:** `release/1.0.0` @ `84876d22ff40435ea3aaac322a0f0c37fe1245e7`
- **Target files:** `src/runtime/startup/macos/crt_macos.spl`, macOS `start.spl` twins, `src/compiler/70.backend/linker/macho/{layout,hosted_image,hosted_link,hosted_fixups}.spl`, focused startup/linker tests

## Selected interface

macOS must use its native loader lifecycle rather than the ELF constructor model:

1. dyld runs `__mod_init_func` before the process entry point and owns initialization.
2. Normal process termination goes through libSystem `exit`, allowing dyld to run `__mod_term_func` and other finalizers.
3. `__spl_exit(status: i64)` converts the status to the C `int` ABI and calls libSystem `exit`; it does not issue a raw XNU exit syscall.
4. Do not add `__init_array_start` / `__init_array_end` or `__fini_array_start` / `__fini_array_end` handling to macOS, and do not invoke `__mod_init_func` or `__mod_term_func` manually. Those would risk duplicate initialization or finalization.
5. The existing raw-syscall `crt_macos.spl` is source inventory only, not evidence that this contract is implemented or qualified.

## Implementation scope

- Declare the libSystem `exit` boundary with the target-correct C ABI and call it from both x86-64 and Arm64 `__spl_exit` implementations.
- Preserve the macOS entry twins and dyld-owned section lifecycle. Do not add ELF-only linker symbols or shared Linux/FreeBSD array getters to macOS.
- Add focused source/object checks plus native execution tests for initialization, finalization, and exact exit status.
- Internal Mach-O now admits finalizer sections, allocates them in a separate `kind == 10` layout pass, retains them during dead stripping, emits `__mod_term_func` with section flag `0x0a`, and includes them in symbol section mapping.
- The macOS-15 SPK lane emits a Simple object whose `main` calls production `__spl_exit(42)`, links C constructor/destructor objects through `internal:macho`, inspects both sections and the `exit`/`__spl_exit` symbols, and requires `init` → `main` → `fini` with status 42. No initializer or finalizer is invoked manually.

## Acceptance evidence

Run on real macOS x86-64 and Arm64 hosts and retain the exact source, compiler artifact, link map, commands, and results:

- One constructor call before application `main`, never two.
- One destructor/finalizer call during normal termination, never zero and never two.
- Exact nonzero exit status propagation.
- Mach-O entry, symbols, relocations, and libSystem import inspection show the selected interface.
- No manual `__mod_init_func` / `__mod_term_func` calls and no ELF init/fini array references.
- No new legacy `rt_*` declarations, providers, or fallback paths.

Until these results exist, plan and evidence documents must describe this work as **implementation and native verification pending**, not as a completed platform qualification.

## Evidence 2026-12-12: emit-object relocatable merge used ELF ld.lld on macOS

- Repro (CI recipe, deployed `bin/release/aarch64-apple-darwin-macho/simple`, Dec 7):
  `native-build --backend llvm --runtime-owner c --emit-object --threads 1 test/fixtures/runtime/macos_dyld_lifecycle.spl -o l.o`
  failed with `emit-object relocatable link failed (ld.lld): ... aot-<hash>.o: unknown file type`.
- Root cause: `native_relocatable_link_plan` (`src/compiler/80.driver/native_relocatable_link.spl`)
  detected a target-less Darwin host only via `host_os == "darwin"`, but the caller passes
  `std.nogc_async_mut.io.env_ops.host_os()`, which returns `"macos"`. The Apple `xcrun ld -r -arch`
  route added in `813e5bb4f2b` was therefore unreachable for the default (empty) target.
- Fix: accept `host_os` `macos` or `darwin`, and `apple-macos` triples; spec cases added in
  `test/01_unit/compiler/driver/native_relocatable_link_spec.spl`.
- Still pending: the deployed compiler embeds the old driver; native lifecycle execution
  (init -> main -> fini, exit 42) needs a newly bootstrapped compiler. TODO stays open.

## Evidence 2026-12-18: Explicit `--target aarch64-apple-darwin` `--emit-object` + `clang` Lifecycle Exec (`2eb09ba36368`)

- **`--emit-object` probe on `aarch64-apple-darwin` (`bin/release/aarch64-apple-darwin-macho/simple`, `cc3b1e9086a4`):**
  `native-build --backend llvm --runtime-owner c --emit-object --target aarch64-apple-darwin --threads 1 test/fixtures/runtime/macos_dyld_lifecycle.spl -o wt2_dyld.o`
  exited `0` (`35.70s` cold / `10.15s` cached, `1,020,870,656` B / `638,271,488` B RSS).
- **Object inspection:** `nm wt2_dyld.o` confirmed `___simple_main`, `___spl_exit`, `U _exit`, `U _lifecycle_note_main`; `otool -l` confirmed `__TEXT/__text` (`0x38` B) and `LC_BUILD_VERSION` platform `1` (`minos 14.0`).
- **Native execution with `test/fixtures/runtime/macos_dyld_lifecycle_callbacks.c`:**
  `clang -Wl,-e,___simple_main wt2_dyld.o wt2_dyld_cb.o -o wt2_dyld_bin` exited `0`, printed `init`, `main`, `fini`, and returned exit status `42`.
- **`test/02_integration/compiler/linker/macos_dyld_lifecycle_link_spec.spl` (`--mode=interpreter`):** hit `180s` timeout under shared CPU (`exit 124`, `609,222,656` B RSS).
- **Disposition:** Advanced `TODO-1150` from `open` -> `verification_pending` (Arm64 `--emit-object` + `clang` lifecycle proven; `internal:macho` link spec + macOS `x86_64` host receipt remain pending).

## Evidence 2026-12-18 (Wave M1 at `4a5b60dc173`): `internal:macho` Arm64 PASS (`-fno-use-cxa-atexit`) & Rosetta `x86_64` Exec

- **Mach-O fixes landed (`4a5b60dc173`):**
  - `src/compiler/70.backend/linker/macho/hosted_link.spl`: allowed `segname == "__TEXT" and sectname == "__StaticInit"` in `_macho_hosted_darwin_section_allowed`.
  - `test/02_integration/compiler/linker/macos_dyld_lifecycle_link_spec.spl`: added `"-e", "___simple_main"` fallback retry when `native-build --emit-object` emits `___simple_main` without `_main`.
- **Native `internal:macho` Arm64 verification:** Compiled `macos_dyld_lifecycle_link_spec.spl` natively (`773.70s`, `5.04 GiB` max RSS, `0` swaps). Linked `/private/tmp/m1_dyld_arm64.o` with `clang -O2 -arch arm64 -fno-use-cxa-atexit -c macos_dyld_lifecycle_callbacks.c` via `internal_link_macho_native`: `Total: 1, Passed: 1, Failed: 0`, `M1_EXECUTED=1`, `exit 0`; running `/private/tmp/m1_internal_arm64_bin` printed `init`, `main`, `fini` and exited `42` (`otool -l` shows `__mod_init_func`, `LC_DYLD_INFO_ONLY`, `LC_MAIN`, `LC_CODE_SIGNATURE`, zero `__init_array`/`__fini_array`).
- **Rosetta `x86_64` verification:** `--target x86_64-apple-darwin --emit-object` (`7.47s`, `670,154,752` B RSS) linked with `clang -arch x86_64 -Wl,-e,___simple_main` and executed under `arch -x86_64` printed `init`, `main`, `fini` and exited `42`.
- **Remaining gaps (`verification_pending`):** Xcode 17 default `-fuse-cxa-atexit` references `___dso_handle`, which `internal:macho` does not yet synthesize (`unresolved hosted import ___dso_handle`), and physical Intel `x86_64` host hardware execution remains pending.

## Evidence 2026-12-19: `___dso_handle` Private-Extern Synthesis Landed (`PR #18544` / `PR #18546`)

- **Landed commits:** `PR #18544` on `release/1.0.0` (head `473c074f6be`, merge `268f68ab51f`) and `PR #18546` on `main` (head `4d1a63a7dcb`, merge `7a527a2737d`) synthesize `___dso_handle` as a non-exported private-extern `MachOBinding(owner: -1, n_type: 0x1f, n_sect: 1, n_value: 0x100000000)` under `hosted_darwin_abi`.
- **Arm64 `-fuse-cxa-atexit` PASS:** `test/02_integration/compiler/linker/macos_dyld_lifecycle_link_spec.spl` (1/1 PASS) compiled C callbacks with Xcode default `-fuse-cxa-atexit`, linked via `internal:macho` against Stage-2 `--emit-object`, printed `init` -> `main` -> `fini` with exit `42`, and `nm -m` / `otool -l` confirmed `___dso_handle` non-external with `__mod_init_func`, `LC_DYLD_INFO_ONLY`, `LC_MAIN`, and `LC_CODE_SIGNATURE`.
- **Remaining gap:** Physical Intel `x86_64` Mac hardware execution only (remains `verification_pending`).
