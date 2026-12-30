# Wave 6A SimpleOS In-Tree P1 Audit, Fixes, and Verification Receipts (2026-12-27)

- **Lane:** `W6A-SIMPLEOS-INTREE-P1`
- **Target Branch:** `release/1.0.0`
- **Base `source_sha` (audited):** `e7b7a502ba` (rebased onto `origin/release/1.0.0` `fc7f50bbe4` before merge)
- **Host Environment (`environment_id`):** `linux-x86_64-ubuntu-llvm23` (`clang` `/usr/lib/llvm-23/bin/clang`, `ld.lld` `/usr/lib/llvm-23/bin/ld.lld`, `llvm-nm`, `llvm-objdump`; `qemu-system-*` and OVMF NOT installed on this host)
- **Compilers Exercised:**
  - Pure-Simple Stage 4a (`P4A`): `/home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug` (`Simple v1.0.0-rc.1`, run with `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0` for the pre-fix P4a seed)
  - Rust Bootstrap Seed (`SEED`): `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple` (`Simple Language v1.0.0-rc.1`, `build-commit: 425dca78b21d3fef853c98d98de65ebb0eeb804b`)
- **Frozen-Path Compliance:** Zero edits to `src/os/**`, `examples/09_embedded/simple_os/**`, or `doc/08_tracking/bug/bug_db.sdn` (per `config/check/frozen_migrated_sources.sdn` and single-writer tracking policy).

---

## Summary Table (Single-Writer `bug_db.sdn` Handoff)

| Bug ID | Current DB Status | In-Tree Status | Recommended DB Disposition | Remaining Gate (Phase 6B / Wave 7) | Distinct Existing `_spec.spl` Paths (`>= 2`) |
|---|---|---|---|---|---|
| `self_hosted_simpleos_target_native_build_crash_2026-07-11` | `fix-implemented-verification-pending` | Crash **resolved** on P4a (`4-arg rt_env_set`, `--target x86_64-unknown-simpleos` compiles to ELF `.o` with exit 0) | **`STAY VP` (`fix-implemented-verification-pending`)** | `blk_simpleos_sysroot` (`build/os/sysroot/share/simpleos/sysroot-receipt.sdn` + target archives) + admitted P4b/Stage3 builder + Phase 6B QEMU in-guest `--version` run | `test/03_system/os/simpleos_native_build_entry_closure_spec.spl`, `test/01_unit/compiler/backend/simpleos_native_target_flow_spec.spl`, `test/01_unit/compiler/backend/simpleos_cranelift_target_normalization_spec.spl`, `test/01_unit/lib/common/contracts/execution/simpleos_target_v1_spec.spl` |
| `baremetal_entry_closure_class_instantiation_fault_2026-07-06` | `fix-implemented-verification-pending` | Findings 1–4 + worker `--mode=interpreter` **verified fixed** on P4a & SEED; **fixed in-tree `simpleos_entry_key` staging-suffix bug** (`simpleos_native_guards.spl`) | **`STAY VP` (`fix-implemented-verification-pending`)** | Phase 6B live `qemu-system-x86_64` `CLASSOK` serial boot; Wave 7 (`ormastes/simple-os` frozen `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c`) needs real `rt_string_char_count` for P4a strict link | `test/01_unit/compiler/50.mir/entry_closure_imported_class_probe_symbols_spec.spl`, `test/01_unit/os/gui/class_probe_imported_class_spec.spl`, `test/01_unit/compiler/backend/simpleos_entry_key_staging_suffix_spec.spl` |
| `simpleos_freestanding_nil_array_init_optimizer_guard_fold` | `open` | Both root causes **verified fixed** on P4a & SEED (`__module_init_*_dynamic` emitted + `i64 < 4096` guard survives `--opt-level=aggressive`); **repaired red regression spec** `host_bug_a08_freestanding_array_initializer_spec.spl` (4/5 -> 5/5) | **`MOVE TO VP` (`fix-implemented-verification-pending`)** | Phase 6B live OVMF `/hello.spl` board/QEMU gate (`scripts/os/ssh_simple_hello_uefi.shs`, requires QEMU + OVMF + `grub-mkstandalone` + `bin/release/x86_64-unknown-simpleos/simple`) | `test/01_unit/compiler/host_bug_a08_freestanding_array_initializer_spec.spl`, `test/01_unit/os/kernel_bf9/bf9_freestanding_init_and_u32_contract_spec.spl`, `test/01_unit/compiler/simpleos_user_module_init_cache_spec.spl` |

---

## In-Tree Fixes Landed in This PR

1. **`src/compiler/70.backend/backend/simpleos_native_guards.spl` (`simpleos_entry_key`) + `config/build/carbon_lib_packs.sdn` (`compiler_codegen` `2.96.0 -> 2.97.0`, `abi_minor 96 -> 97`):**
   - **Defect observed during P4a freestanding probe:** `native-build` links into `<output>.simple-native-build-<pid>-<micros>.tmp` before atomic rename, so `simpleos_entry_key(output)` returned `class_fault_probe.elf.simple-native-build-3808542-1798338139750692.tmp` instead of `class_fault_probe.elf`, breaking shrink-only baseline lookups and diagnostics in `simpleos_check_no_fabricated_rt_stubs`.
   - **Fix:** Exported `pub fn simpleos_entry_key(output: text) -> text`, normalized path separators (`\\` -> `/`), and stripped the trailing `.simple-native-build-*.tmp` staging suffix when `marker > 0 and base.ends_with(".tmp")` (matching `go_to_end_user_output_v1` in `src/compiler/80.driver/driver_build/go_to_end.spl`).
   - **New regression spec:** `test/01_unit/compiler/backend/simpleos_entry_key_staging_suffix_spec.spl` (`3 total, 3 passed, 0 failed`).

2. **`test/01_unit/compiler/host_bug_a08_freestanding_array_initializer_spec.spl`:**
   - **Defect observed on `origin/release/1.0.0`:** Spec was RED (`4 passed, 1 failed` in `retains exactly one caller edge for each discovered initializer`). `src/compiler/70.backend/backend/simpleos_native_linkers.spl` refactored the x86_64 userspace link body into `pub fn link_simpleos_x86_64_user_with_engine_v1(...)`, leaving `fn link_simpleos_x86_64(...)` as a delegation wrapper, while the spec still split at `fn link_simpleos_x86_64(...)`.
   - **Fix:** Updated the spec to assert both (a) `link_simpleos_x86_64` delegates canonical SimpleOS userspace triples to `link_simpleos_x86_64_user_with_engine_v1`, and (b) `link_simpleos_x86_64_user_with_engine_v1` retains all 7 module-init wiring invariants (`simpleos_module_init_symbols`, `dir_create_all("build/os")`, `simpleos_module_init_caller_source_for_symbol`, `simpleos_x86_64_cached_user_module_init`, `--wrap=__simple_call_module_inits`, `if init_o != "":`, `user_args.push(init_o)`).
   - **Result:** `5 total, 5 passed, 0 failed`.

---

## Detailed Receipts Per Bug

### 1. `self_hosted_simpleos_target_native_build_crash_2026-07-11`

- **Root-cause audit:**
  - Disassembly of `rt_env_set` in P4a (`llvm-objdump -d --disassemble-symbols=rt_env_set /home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug`) confirms the post-fix 4-arg fat-pointer implementation (`setenv@plt` followed by `free@plt` on both allocated C-string copies), eliminating the stale 2-arg `SIGSEGV in __strlen_avx2` crash.
  - `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 "$P4A" native-build --target x86_64-unknown-simpleos --help`: exit `0`, prints `Simple Native Build` usage without crashing.
  - **Probe 1A (P4a `--target x86_64-unknown-simpleos --backend=llvm --emit-object`):**
    ```sh
    SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 SIMPLE_LIB=$PWD/src \
      /home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug native-build \
      --source examples/01_getting_started \
      --entry examples/01_getting_started/hello_native.spl \
      --backend=llvm --target x86_64-unknown-simpleos --emit-object \
      --cache-dir build/tmp/w6a/cache-p1a -o build/tmp/w6a/hello_simpleos.o
    ```
    - Exit `0`, writes cache, publishes `build/tmp/w6a/hello_simpleos.o`: `ELF 64-bit LSB relocatable, x86-64, version 1 (SYSV), with debug_info, not stripped`, `T __simple_main`, `U rt_println_str`.
  - **Probe 1B (P4a `--backend=cranelift --target x86_64-unknown-simpleos`):**
    - Exit `2` (clean structured refusal, zero core dump): `Error: BUILD-MODE-E-CAPABILITY: requested backend 'cranelift' is unqualified on this host/target; pass --backend=llvm`.
  - **Probe 1C (P4a full link attempt `--backend=llvm --target x86_64-unknown-simpleos`, no sysroot):**
    - Compiles `hello_native.spl` (`1/1`), reaches `phase=link`, exits `1` cleanly (zero core dump) on missing sysroot receipt (`build/os/sysroot/share/simpleos/sysroot-receipt.sdn` -> `blk_simpleos_sysroot`).
- **Passing Specs (`>= 2` distinct existing `_spec.spl` paths):**
  1. `test/03_system/os/simpleos_native_build_entry_closure_spec.spl` (`--mode=interpreter`, SEED): `1 total, 1 passed, 0 failed`
  2. `test/01_unit/compiler/backend/simpleos_native_target_flow_spec.spl` (`--mode=interpreter`, SEED): `7 total, 7 passed, 0 failed`
  3. `test/01_unit/compiler/backend/simpleos_cranelift_target_normalization_spec.spl` (`--mode=interpreter`, SEED): `4 total, 4 passed, 0 failed`
  4. `test/01_unit/lib/common/contracts/execution/simpleos_target_v1_spec.spl` (`--mode=interpreter`, SEED): `3 total, 3 passed, 0 failed`
- **Verdict:** **`STAY VP`** — crash no longer reproduces on P4a, but full static `bin/release/x86_64-unknown-simpleos/simple` link (`scripts/os/simpleos-native-build.shs`) and in-guest `--version` execution remain blocked on `blk_simpleos_sysroot` + final P4b builder admission + Phase 6B QEMU.

---

### 2. `baremetal_entry_closure_class_instantiation_fault_2026-07-06`

- **Root-cause audit:**
  - `src/app/cli/native_build_main.spl` contains `0` occurrences of `--mode=interpreter` worker argv injection.
  - **Probe 2A (SEED native-build `class_fault_probe_entry.spl`, `--backend cranelift --target x86_64-unknown-none --entry-closure`):**
    ```sh
    SIMPLE_BOOTSTRAP=1 SIMPLE_LIB=$PWD/src SIMPLE_OS_LOG_MODE=off \
    SIMPLE_ALLOW_FREESTANDING_STUBS=1 \
      /home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple native-build \
      --source src/os --source src/lib --source examples/09_embedded/simple_os/arch/x86_64 \
      --backend cranelift --cpu x86-64-v1 --opt-level=aggressive --log off \
      --entry-closure --entry examples/09_embedded/simple_os/arch/x86_64/class_fault_probe_entry.spl \
      --target x86_64-unknown-none --cache-dir build/tmp/w6a/p2-seed/cache \
      -o build/tmp/w6a/p2-seed/class_fault_probe.elf \
      --linker-script examples/09_embedded/simple_os/arch/x86_64/linker.ld
    ```
    - Exit `0`: linked `57 KB` static `ELF 64-bit LSB executable, x86-64`.
    - `llvm-nm` + `llvm-objdump` confirm: `T __simple_call_module_inits` jumps to `W __module_init_src__os__gui__class_probe`; strong `T` bodies exist for `spl_start`, `ProbeCounter_dot_new`, `ProbeCounter_dot_bump`, `probe_events_len`, `ShortcutHandler_dot_new`, `ShortcutHandler_dot_handle_scancode`.
  - **Probe 2B (P4a native-build `class_fault_probe_entry.spl`, `--backend=llvm --target x86_64-unknown-none --entry-closure`):**
    - Compiled all `4` closure modules cleanly (`[mir-shard] link modules=4 objects=3 objectless=1`).
    - Symbol + disassembly inspection of P4a's cached `.o` files confirms:
      - **Finding 1 fixed:** `os.gui.class_probe` emits `T __module_init_os_gui_class_probe_dynamic` (once-guarded, calls `rt_array_new(0)` and stores into `g_os_gui_class_probe___probe_events`).
      - **Findings 2 & 3 fixed:** Every `U os.gui.*` reference in `class_fault_probe_entry` (`os.gui.class_probe.ProbeCounter.new`, `.bump`, `.probe_events_len`, `os.gui.shortcut.ShortcutHandler.new`, `.handle_scancode`) matches the exact `T os.gui.*` definition.
      - **Finding 4 fixed:** Disassembly of `spl_start`, `ShortcutHandler.new`, and `ProbeCounter.new` confirms matching struct field offsets (`ShortcutHandler.alt_held` at offset `0` in `0x18`-byte allocation; `ProbeCounter.count` at offset `0` and `label` at offset `8` in `0x10`-byte allocation).
    - Exposed **in-tree bug** in `simpleos_entry_key` (fixed in this PR) AND **frozen-repo residual** in `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c` (`rt_string_char_count` undefined for `for ch in s:` in `serial_text`, causing task-#97 guard refusal on P4a strict link — handoff to Wave 7 `ormastes/simple-os`).
- **Passing Specs (`>= 2` distinct existing `_spec.spl` paths):**
  1. `test/01_unit/compiler/50.mir/entry_closure_imported_class_probe_symbols_spec.spl` (`--mode=interpreter`, SEED): `6 total, 6 passed, 0 failed`
  2. `test/01_unit/os/gui/class_probe_imported_class_spec.spl` (`--mode=interpreter`, SEED): `2 total, 2 passed, 0 failed`
  3. `test/01_unit/compiler/backend/simpleos_entry_key_staging_suffix_spec.spl` (`--mode=interpreter`, SEED): `3 total, 3 passed, 0 failed`
  4. `test/01_unit/compiler/backend/simpleos_weak_real_rt_guard_spec.spl` (`--mode=interpreter`, SEED): `1 total, 1 passed, 0 failed`
- **Verdict:** **`STAY VP`** — compiler/linker/MIR findings 1–4 are verified fixed on both SEED and P4a, but live `qemu-system-x86_64` `CLASSOK` serial boot requires Phase 6B QEMU provisioning (and Wave 7 `ormastes/simple-os` `rt_string_char_count` in frozen `baremetal_stubs.c` for pure-Simple P4a link).

---

### 3. `simpleos_freestanding_nil_array_init_optimizer_guard_fold`

- **Root-cause audit:**
  - **Root cause 1 (freestanding module-global array initializers):**
    - `sh scripts/check/check-simpleos-module-init-stub-weak.shs` -> `PASS — 2 target(s) checked, weak module-init stub yields to the strong aggregator`.
    - **Probe 3A (P4a `--opt-level=aggressive --target x86_64-unknown-none --emit-object` on module-global `[text]` + `[u64]` + `if handle < 4096: return -1`):**
      - Exit `0`, emits `T __module_init_build_tmp_w6a_p3_guard_and_array_probe_dynamic` initializing `g_...__MODULE_WORDS` and `g_...__MODULE_IDS`.
  - **Root cause 2 (optimizer folding `i64 < 4096` guard):**
    - Disassembly of `guarded_handle_use` in `guard_and_array_probe_p4a.o` at `--opt-level=aggressive`:
      ```asm
      0: cmpq $0xfff, %rdi
      7: jg   0x11
      9: movq $-0x1, %rax
     10: retq
     11: pushq %rax
     12: callq rt_probe_deref
      ```
      The low-handle guard survives aggressive LLVM optimization intact.
  - **Image generator `scripts/os/fsexec_mkimg_simple.spl`:**
    - Verified on **SEED**: `fsexec_mkimg_simple_status=ok payload=65536 payload_clusters=2 spc=64 fat_sectors=9 prefix_bytes=381440 total_bytes=971264 total_clusters=29 dirs=9 usrbin_simple_alias_cluster=13` (exit `0`, wrote `381440`-byte `fat32-simple-prefix.bin`).
    - Verified on **P4a**: `fsexec_mkimg_simple_status=ok payload=65536 payload_clusters=2 spc=64 fat_sectors=9 prefix_bytes=381440 total_bytes=971264 total_clusters=29 dirs=9 usrbin_simple_alias_cluster=13` (exit `0`).
  - **Regression spec repair:** `test/01_unit/compiler/host_bug_a08_freestanding_array_initializer_spec.spl` repaired from `4/5` FAIL to `5/5` PASS.
- **Passing Specs (`>= 2` distinct existing `_spec.spl` paths):**
  1. `test/01_unit/compiler/host_bug_a08_freestanding_array_initializer_spec.spl` (`--mode=interpreter`, SEED): `5 total, 5 passed, 0 failed`
  2. `test/01_unit/os/kernel_bf9/bf9_freestanding_init_and_u32_contract_spec.spl` (`--mode=interpreter`, SEED): `2 total, 2 passed, 0 failed`
  3. `test/01_unit/compiler/simpleos_user_module_init_cache_spec.spl` (`--mode=interpreter`, SEED): `3 total, 3 passed, 0 failed`
- **Verdict:** **`MOVE TO VP` (`fix-implemented-verification-pending`)** — all in-tree compiler/linker/runtime/image-writer defects are fixed and verified; live OVMF `/hello.spl` in-guest run (`scripts/os/ssh_simple_hello_uefi.shs`) remains pending Phase 6B (QEMU + OVMF + `grub-mkstandalone` + `bin/release/x86_64-unknown-simpleos/simple`).
