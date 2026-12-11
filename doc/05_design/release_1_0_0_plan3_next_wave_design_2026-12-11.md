# Release 1.0.0 — Plan 3 Next-Wave Technical Design (`2026-12-11`)

- **Date:** 2026-12-11
- **Pinned Base:** `7dfdc5d890b` (`origin/release/1.0.0`)
- **Parent Plan:** [plan3_special_environment_bootstrap_2026-12-11.md](../03_plan/release/1.0.0/plan3_special_environment_bootstrap_2026-12-11.md)
- **SPipe State:** [.spipe/plan3_special_env_bootstrap/state.md](../../.spipe/plan3_special_env_bootstrap/state.md)

This design specifies the implementation and verification contracts for the Plan 3 next-wave remediation lanes across SFFI lifetime binding, checked-byte MIR optimization, SimpleOS Cranelift SSP alignment, integration/audit/MCP remediation, and T0–T3 execution isolation.

---

## 1. SFFI Receipt-to-Handle Lifetime Binding & Post-Retire `E-SFFI-021` Native Verification (`TODO 913`)

### 1.1 Ownership & Data Flow
The verified Linux SFFI loader boundary spans three pure-Simple modules:
- `src/lib/nogc_sync_mut/sffi/admission.spl`: `verify_sffi_evidence_v2(...)` produces `SignatureVerifiedSffiAdmissionV1` only after `pure_ed25519_verify` succeeds; its fields are file-private.
- `src/lib/nogc_sync_mut/sffi/dynlib_lifetime_owner_v1.spl`: owns `_DynlibLifetimeStateV1` guarded by `_dynlib_lifetime_gate_cell_v1` (`mutex_new_gate_handle`). Each `_DynlibLifetimeEntryV1` stores `(identity: u64, handle: i64, active_uses: i64, retiring: bool, admitted_digest: text)`.
- `src/lib/nogc_sync_mut/sffi/dynamic.spl`: owns `DynLib`, `ExactArtifactDynLib` (`lib`, `artifact_sha256`), `SignatureVerifiedExactArtifactDynLib` (`sealed`, `admission`), and `DynI64FnSlot` (`fptr`, `symbol`, `provider_path`, `arity`, `lifetime_identity`).

### 1.2 Invariants & Error Contracts
1. **Write-Once Admission Binding (`E-SFFI-021`):**
   - `ExactArtifactDynLib.load_exact_linux(path, expected_sha256)` copies `path` via `spl_dynlib_snapshot_linux` into a sealed Linux `memfd`, hashes `/proc/self/fd/{fd}` with `rt_file_hash_sha256`, rejects mismatches with `E-SFFI-004`, pins the snapshot via `dynlib_snapshot_pin_process_v1(fd)`, and registers the handle via `_dynlib_owned` -> `dynlib_lifetime_register_v1(handle)`.
   - `_map_signature_verified_image_v1(path, admission)` calls `dynlib_lifetime_bind_admission_v1(sealed.lib.lifetime_identity, admission.artifact_digest())`.
   - `dynlib_lifetime_bind_admission_v1` is **write-once**: it returns `false` on empty digest, unknown identity, `retiring == true`, or non-empty `admitted_digest` (rebind attempt). On `false`, `_map_signature_verified_image_v1` immediately retires the identity (`dynlib_lifetime_retire_v1`) and returns `Err("E-SFFI-021: ...")`.
2. **Pre-Resolution Binding Re-Check (`E-SFFI-021`):**
   - `SignatureVerifiedExactArtifactDynLib.resolve_i64_checked(name, arg_count)` invokes `_signed_binding_check_v1(self.sealed, self.admission)` before resolving any symbol.
   - `_signed_binding_check_v1` enforces both `sealed.artifact_digest() == digest` and `dynlib_lifetime_admission_matches_v1(sealed.lib.lifetime_identity, digest)`; failure returns `Err("E-SFFI-021: ...")` without publishing a `DynI64FnSlot`.
3. **Post-Retire Dispatch Revocation (`E-SFFI-019` / `E-SFFI-021`):**
   - `DynI64FnSlot.call_checked(args)` calls `dynlib_lifetime_begin_v1(self.lifetime_identity)` before `_sffi_call_i64_checked` and `dynlib_lifetime_end_v1` afterward.
   - Once `dynlib_lifetime_retire_v1(identity)` marks `retiring = true` (or removes the entry when `active_uses == 0`), subsequent `dynlib_lifetime_admission_matches_v1` returns `false` (`E-SFFI-021` on `resolve_i64_checked`) and `dynlib_lifetime_begin_v1` returns `0` (`E-SFFI-019` on `call_checked` / `sym_checked`).

### 1.3 Native Linux E2E Verification (`thor`)
- Compile a real temporary shared library (`rt_probe_add` via `/usr/bin/gcc -shared -fPIC`) and sign an admission receipt with an ephemeral Ed25519 keypair.
- Execute Stage-3 native AOT binary (`bin/simple native-build --source <wt>/src/lib test/04_smoke/sffi_receipt_binding_linux_e2e_probe.spl -o <isolated_tmp>/sffi_e2e_probe`) verifying:
  1. Positive signed load -> `resolve_i64_checked("rt_probe_add", 2)` -> `call_checked([300, 42]) == Ok(342)`.
  2. Tampered digest / unverified artifact -> `Err("E-SFFI-004: ...")`.
  3. Rebind / missing binding / post-retire resolution -> `Err("E-SFFI-021: ...")` and post-retire cached-slot call -> `Err("E-SFFI-019: ...")`.

---

## 2. Checked-Byte Lowering & BCE `mem_version` / `rt_bytes_u8_set` Guard-Order Contract (`TODO 759`)

### 2.1 Existing BCE Mechanism (`src/compiler/60.mir_opt/mir_opt/bounds_check_elim.spl`)
The bounds-check elimination pass tracks per-block scalar versions (`versions`), constant integers (`const_ints`), canonical array-length witnesses (`len_of_arr`, `len_of_arr_defver`, `len_of_arr_arrver`, `len_of_arr_mem`, `len_is_canon`), and a monotonic `mem_version: i64` counter:
- `_bce_extract_checked_byte_call(inst)` matches `rt_bytes_u8_at` (arity 2) and `rt_bytes_u8_set` (arity 3).
- `_bce_checked_byte_proof_key(idx_key, arr_id, arr_ver, mem_ver)` constructs `"canonbyte:{idx_key}|arr:{arr_id}@{arr_ver}@m{mem_ver}"`.
- When a bounds check dominates on a canonical `rt_array_len(arr)` local that is not `address_taken`, `seen_checks[cb_key] = true` is recorded for the active `mem_version`.
- When a dominated `rt_bytes_u8_at` matches `cb_key`, `_bce_make_unchecked_byte_read_inst` rewrites it to `rt_typed_bytes_u8_unchecked`.

### 2.2 Mandatory Safety & Guard-Order Invariants
1. **`mem_version` Invalidation on Mutation:**
   - Any instruction satisfying `_bce_inst_may_mutate_collection_len(inst)` increments `mem_version = mem_version + 1` and clears `len_of_arr`, `len_of_arr_defver`, `len_of_arr_arrver`, `len_of_arr_mem`, and `len_is_canon`.
   - Because `cb_key` embeds both `arr_ver` and `mem_version`, any intervening aliasing/resizing call (`push`, `pop`, `clear`, unknown `Call`) invalidates prior byte-proof witnesses and prevents unsafe hoisting or unchecked lowering across length mutations.
2. **Guard-Order Preservation for `rt_bytes_u8_set`:**
   - `bounds_check_elim.spl:1228` **must not** strip `rt_bytes_u8_set` into an unchecked write: `rt_bytes_u8_set` enforces bounds check (exit `1` / trap) *before* checking packed-array tag (`F64_PACKED` exit `70`). Stripping `rt_bytes_u8_set` would invert or drop the bounds-first failure order on wrong-kind / out-of-bounds combinations.
   - Standalone unguarded `rt_bytes_u8_at` (e.g., negative index or OOB without prior canonical bounds guard) stays `rt_bytes_u8_at` (lenient `0` on OOB) so unguarded semantics never become UB.
3. **LLVM & Runtime Signature Parity:**
   - `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl:194,760-761,834` declares `declare i8 @rt_bytes_u8_set(ptr, i64, i64) nounwind willreturn` and records `param_types = ["ptr", "i64", "i64"]`, `return_type = "i8"`.
   - Zero-trip loops, alias-mutated arrays, negative indices, and `len` boundary indices must be covered by MIR-to-LLVM specs (`bounds_check_elim_spec.spl`, `llvm_bounds_guard_spec.spl`, `mir_interp_bounds_check_spec.spl`).

---

## 3. Cranelift SimpleOS SSP Policy Alignment with LLVM `resolve_hardening` (`simpleos_ssp_codegen_feature_lag`)

### 3.1 Current Asymmetric State
| Layer / Backend | Current Hardening Wiring | Status |
|---|---|---|
| **Link Policy** (`src/compiler/70.backend/linker/platform_defaults.spl:54`) | `resolve_hardening(preset)` returns `HardeningPolicy(pie, ssp, relro, bind_now)`: `hosted` (`ssp=true`), `baremetal` (`ssp=false`), `embedded_with_heap` (`ssp=false`), unknown -> fail-safe `ssp=true` | Implemented |
| **Clang C / Core-C** (`src/app/compile/native.spl:113-146`) | `native_stack_protector_flags_for_preset(platform, preset)` adds `-fstack-protector-strong` for `linux`/`freebsd`/`simpleos` unless `baremetal`/`embedded_with_heap` | Implemented (`7/7` PASS) |
| **LLVM IR** (`src/compiler/70.backend/backend/_MirToLlvm/class_def.spl:489`) | `stack_protector_enabled: target_os == "simpleos" and not bare_metal and resolve_hardening(hardening_preset).ssp` emits `sspstrong` | Implemented (`5/5` PASS) |
| **SimpleOS CxxABI Runtime** (`src/os/libc/simpleos_cxxabi.c`) | Defines `__stack_chk_guard` and `__stack_chk_fail`; verified via `scripts/check/check-simpleos-ssp-linkage.shs` with `clang-18` + `ld.lld-18` | Runnable on `thor` via `/home/yoon/.local/simpleos-tools/bin/` |
| **Cranelift Backend** (`src/compiler/70.backend/backend/cranelift_codegen_adapter.spl` & `src/compiler_rust/compiler/src/codegen/cranelift_sffi.rs`) | Cranelift `0.116` exposes `enable_probestack`, not stack-canary frame placement (`__stack_chk_guard`/`__stack_chk_fail`), and `cranelift_codegen_adapter.spl` does not consume `resolve_hardening(preset)` | **Feature Lag (Open)** |

### 3.2 Next-Wave Alignment Design
1. **Shared Policy Threading & Fail-Closed Guard (`src/compiler/70.backend/backend/cranelift_codegen_adapter.spl`):**
   - Implemented `CraneliftSimpleOsSspPolicy`, `cranelift_simpleos_ssp_enabled(target_os, bare_metal, hardening_preset)`, `cranelift_simpleos_ssp_refusal_error(...)`, and `cranelift_simpleos_ssp_compile_guard(...)` using `resolve_hardening(hardening_preset)` parity (`target_os == "simpleos" and not bare_metal and resolve_hardening(hardening_preset).ssp`).
   - `cranelift_compile_module_direct` and `CraneliftCodegenAdapter` fail closed with `E-BACKEND-CRANELIFT-SSP` when hosted SimpleOS requires SSP on Cranelift without native stack-canary prologue/epilogue codegen, while `bare_metal=true` and `hardening_preset="embedded_with_heap"` / `"baremetal"` opt out cleanly and continue emitting Cranelift ELF objects.
2. **Future Cranelift Canary Lowering (Remaining for Hosted SimpleOS on Cranelift):**
   - For functions with stack-allocated buffers or escaping stack addresses (`Alloc` / stack slots) when `ssp_required == true`, emit explicit prologue load of `__stack_chk_guard` into a frame canary slot and epilogue comparison branching to `__stack_chk_fail` before `Ret` across both `cranelift_codegen_adapter.spl` and `cranelift_sffi.rs`.
3. **Linkage & Guest Gate:**
   - Keep `check-simpleos-ssp-linkage.shs` as the host linker contract (`__stack_chk_guard` + `__stack_chk_fail`, exit `134` on canary smash).
   - Defer `test/03_system/os/qemu/os/harden/pie_ssp_relro_preset_spec.spl` guest execution until Stage-3/4 SimpleOS x86_64/aarch64 desktop/userland link artifacts pass QEMU boot.

---

## 4. Integration ELF64 / `MirModule` Verification & Orphan / `simple_pipe` Remediation

### 4.1 Integration Spec Completions (`TODO 74` & `TODO 75`)
- **`TODO 74` (`test/02_integration/compiler/native_backend_e2e_spec.spl`):**
  - Implemented real binary header inspection in `read_elf_header` via `file_read_bytes` (from `app.io`), `elf_machine_le16(header)` decoding little-endian `e_machine` at offsets `18..19`, and `build_elf64_header_bytes` validating 64-byte length, ELF magic `[0x7F, 0x45, 0x4C, 0x46]`, and `e_machine == 62` (`EM_X86_64`).
- **`TODO 75` (`test/02_integration/compiler/llvm_backend_e2e_spec.spl` + `src/compiler/70.backend/backend/llvm_backend.spl`):**
  - Constructed a minimal `MirModule` (`make_minimal_llvm_mir_module()`) and verified both LLVM IR emission (`.with_llvm_ir()`) and real ELF object emission via `/usr/lib/llvm-23/bin/llc` + `clang-23`.
  - Fixed `LlvmBackend.compile_module` in `src/compiler/70.backend/backend/llvm_backend.spl:293-296`: removed the redundant prepended `runtime_decls` before `translator.translate_module(optimized_module)` because `MirToLlvm.translate_module()` already emits the module header (`source_filename` / `target datalayout` / `target triple`) followed by its runtime declarations, and prepending `declare` before `source_filename` fails LLVM IR parsing (`expected top-level entity`).

### 4.2 Orphan Script Ratchet Shrinking (`check_script_wiring_orphans_2026-08-01`)
Current state at `7dfdc5d890b`: `2,196` checked, `990` invoked, `1,181` orphaned (`590` opted out, `584` baselined, **`7` NEW unwired**).
1. **Immediate Gate Restoration:** Triage the 7 NEW unwired scripts from PR #15980: wire CI-safe census/self-test gates (`check-shs-clean-room-bootstrap.shs`, `undeclared-imported-symbols-census.shs`, `generate-prsb-m0-census.shs --self-test` or `--check`) into `.github/workflows/repo-hygiene.yml` / `code-idiom-gates.yml`, and document any host-only hardware/benchmark scripts (`check-aarch64-startup-native.shs`, `check-file-view-separate-artifact-dual-run.shs`, `check-pure-array-pilot-bench.shs`, `check-runtime-mem-trace-append.shs`) in `scripts/check/guard_wiring_optout.txt` with explicit non-placeholder reasons.
2. **Next-Wave Baseline Burn-Down (`584` -> `0`):** Partition `guard_wiring_unwired_baseline.txt` into (a) dead/superseded scripts to delete (`git rm`), (b) hardware/QEMU/GPU producers to move into `guard_wiring_optout.txt` with capability tags, and (c) pure unit/hygiene guards to wire into workflows with `if: ${{ !cancelled() }}` and strict count contracts (`PASS — <n> ... checked` / `ERROR — nothing was checked` exit `2`).

### 4.3 `simple_pipe` Codebase Duplicate-Scan Remediation (`simple_pipe_codebase_duplicate_scan_2026-08-24`)
Both `src/app/mcp/main_lazy_query_tools.spl:556` and `src/app/mcp/nogc_async_mut/main_lazy_query_tools.spl:577` duplicate the same unindexed `rg` + child `query.spl` spawn path:
1. **Unified Provider Core:** Extract one shared pure-Simple implementation consumed by both `src/app/mcp` and `src/app/mcp/nogc_async_mut` (plus `src/lib/nogc_async_mut/mcp` parity) so argv safety (no shell concatenation) and response framing stay identical.
2. **Authoritative Declaration Index & Freshness Contract:**
   - Replace the child `simple run src/app/cli/query.spl lsp-workspace-symbols-json` traversal with an in-process declaration-only `src` index storing `(normalized_path, traversal_ordinal, declarations, freshness_epoch)`.
   - Gate index reads on an overflow/loss-aware filesystem watcher + change journal; on startup, watcher overflow, permission uncertainty, or missing checkpoint, fall back to the authoritative producer rather than serving stale symbols.
   - Keep raw `rg` authoritative (1 scan per request) to preserve exact regex dialect, 51/200/100 truncation boundaries, and 15 s timeout parity.

---

## 5. Verification Tier Matrix (T0–T3), Private Cache Isolation & Closure Contracts

| Tier | Scope & Runner | Binary Policy on `thor` | Required Isolation & Admission |
|---|---|---|---|
| **T0 (Host Unit / Contract)** | Fast `.spl` unit specs, shell `--selftest`, syntax/wiring/purity checks | `/home/yoon/dev/simple/bin/local/simple test --mode=interpreter` (diagnostic compatibility) or Stage-3 `bin/simple` | Set `SIMPLE_LIB=<wt>/src`; zero writes to `/home/yoon/dev/simple/build/bootstrap/` |
| **T1 (Host Integration / C & Rust Probes)** | `cargo test -p simple-compiler --lib`, `gcc`/`clang-18` + `ld.lld-18` `.so`/ELF linkage probes, `native_backend_e2e` | `PATH="/home/yoon/.local/simpleos-tools/bin:$PATH"` for `clang-18`/`ld.lld-18`; private `CARGO_TARGET_DIR` | Never share `CARGO_TARGET_DIR` across concurrent lanes; record exact pass/fail/ignore counts |
| **T2 (Stage-3 Native AOT Probes)** | `bin/simple native-build` on bounded closures (`sffi_receipt_binding_linux_e2e_probe.spl`, `checked_array_loop`) | Stage-3 `/home/yoon/dev/simple/bin/simple` (`ffd2e436...`) | Private `--cache-dir` and `-o /tmp/<lane>/...` outside shared `build/`; verify actual native binary stdout + exit code |
| **T3 (Stage-4 Full CLI & Hardware / Foreign-OS)** | Full-CLI `simple test`, QEMU OS desktops, KVM/OVMF-IA32, KV260/GHDL, VisionFive2, macOS ES, Windows D3D11, FreeBSD media | Admitted Stage-4 Full CLI (`#508/#882/#725`) + provisioned Wave 4 capability | **Fail-closed on `thor`** whenever capability is absent; record exact missing tool/hardware + resume command |

### Closure & Concurrency Contracts
1. **Worktree Isolation:** Every Plan 3 lane works in its own `/tmp/wt-plan3-*` worktree and private `/tmp/<lane>` scratch output directory.
2. **Shared-Resource Guard:** Never modify `/home/yoon/dev/simple/build/bootstrap/`, `.claude/worktrees/`, `/home/yoon/dev/simple-wt-*`, `doc/08_tracking/todo/todo_db.sdn`, or `doc/08_tracking/bug/bug_db.sdn` from parallel worker lanes; the integrator reconciles tracker databases after PR verification.
3. **Honest Status Transitions:** A Wave 1–3 item closes only with reproduced baseline failure, pure-Simple-first fix, exact passing verification receipt, and zero stub/placeholder assertions; Wave 4 items remain `open` / `blocked` with explicit resume receipts until their hardware or Stage-4 dependency is satisfied.
