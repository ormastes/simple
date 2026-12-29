# VP-Close-3: Workaround Retire, Decision 33 & Vulkan Verification (`2026-12-29`, `linux_aarch64`)

- **Worktree branch:** `work/rel100-vp-close-3-20261229` (base `2d248726a3e9`, `origin/release/1.0.0`)
- **Host / environment:** `spark-f0ce` (`linux_aarch64`, Vulkan 1.4.328 loader, `NVIDIA GB10` physical GPU + `llvmpipe` ICD)
- **Stage-2 Wave 2 LLVM compiler:** `/home/yoon/.cache/carbon-lp1-bin/stage2-wave2/simple`
  - `source_sha`: `2b4502708c73afa6de338847b4506b33246527ee`
  - `artifact_digest` (SHA-256): `6067e68c0068c917dc4c9b1bf20b69a7a813db32ffe7d15f5a7be13a5db7d7f2`
- **Seed interpreter/test runner:** `/home/yoon/.cache/carbon-lp1-bin/simple-seed` (`--mode=interpreter`, `SIMPLE_LIB=src`)
  - `artifact_digest` (SHA-256): `92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`
- **Native build flags:** `native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap --mode one-binary --low-memory --threads 1 --entry-closure`
- **Pure-C Vulkan runtime provider DSO:** built via `CC=gcc sh scripts/bootstrap/build-vulkan-runtime-provider.shs <scratch>/providers` (`libsimple_vulkan_runtime_provider_v1.so`, 94160 bytes, SHA-256 `d0d479e847a1d3d6518c4e6195e681346e17976bc9a6a4c1759253c820943e9e`)

## Summary

| Bug ID | Sev | Status Change | Wave 2 Native Result | Spec Results (`simple-seed --mode=interpreter`) |
|---|---|---|---|---|
| `stage2_generic_tail_unwrap_reboxes_record_2026-11-19` | P1 | `verification_pending` (kept) | PASS (`1 left 2 right`, `BUILD_RC=0 RUN_RC=0`) | `generic_tail_unwrap_record_spec.spl` (9/9 RC 0), `generic_tail_unwrap_scalar_and_record_spec.spl` (7/7 RC 0), `wa_src_lane5_workaround_audit_spec.spl` (8/8 RC 0) |
| `stage2_if_val_text_option_transport_tls_end_2026-11-04` | P1 | `verification_pending` (kept) | PASS (`PASS text_optional_unwrap_byte_at`; dict `if val` probe `id:Point:5 / none / id:Point:5 / none`) | `wa_src_lane5_workaround_audit_spec.spl` (8/8 RC 0; E1003 collision already resolved) |
| `native_list_element_kind_unchecked_places_2026-12-24` | P1 | `verification_pending` (cleared `blk_wave2_stage2_rebuild`, kept `blk_decision33_promote_error`) | PASS warning & error toggle (`WARN BUILD_RC=0` count=1 + raw addr `26504708256090`; `ERROR BUILD_RC=1` fatal refusal) | N/A (live `stage2-wave2` check cleared rebuild blocker) |
| `vulkan_provider_unpacked_bytes_refused_2026-12-23` | P1 | `verification_pending -> closed` | PASS 20/20 on `NVIDIA GB10` (`RC=0`) AND 20/20 on `llvmpipe` (`RC=0`) | `sffi_vulkan_unpacked_bytes_repro_spec.spl` (2/2 RC 0), `sffi_vulkan_unpacked_bytes_prevention_spec.spl` (3/3 RC 0), `sffi_vulkan_provider_candidates_spec.spl` (2/2 RC 0), `vulkan_provider_admission_spec.spl` (8/8 RC 0) |

## Detailed Verification

### 1. `stage2_generic_tail_unwrap_reboxes_record_2026-11-19` — KEPT `verification_pending`

- **Specs (`simple-seed --mode=interpreter`):**
  - `test/01_unit/compiler/mir/generic_tail_unwrap_record_spec.spl`: `outcome=OK`, `9/9 PASS` (`RC=0`, 10282 ms)
  - `test/01_unit/compiler/50.mir/generic_tail_unwrap_scalar_and_record_spec.spl`: `outcome=OK`, `7/7 PASS` (`RC=0`, 40812 ms)
  - `test/01_unit/compiler/50.mir/wa_src_lane5_workaround_audit_spec.spl`: `outcome=OK`, `8/8 PASS` (`RC=0`, 18102 ms)
- **Wave 2 native fixture:**
  - `test/fixtures/native_generic_tail_unwrap_record/main.spl`: `GTU_BUILD_RC=0`, `GTU_RUN_RC=0`, stdout `1 left 2 right`.
- **Why not retired / closed yet:**
  - Active `@workaround` markers at `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:111` (`_sffi_hir_expr_payload_req`) and `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:230` (`_sffi_*_payload_req`) are explicitly pinned by `wa_src_lane5_workaround_audit_spec.spl:255-262` (and `_sffi_mir_operand_list_payload_req` by `mir_to_llvm_empty_operand_list_{repro,prevention}_spec.spl`).
  - `expr_dispatch.spl` is concurrently being split in upstream PR `#21929`, and retiring the markers requires a post-retirement Stage-2/3 rebuild and coordinated spec update. Kept `verification_pending` with fresh Wave 2 passing receipts.

### 2. `stage2_if_val_text_option_transport_tls_end_2026-11-04` — KEPT `verification_pending`

- **Spec (`simple-seed --mode=interpreter`):**
  - `test/01_unit/compiler/50.mir/wa_src_lane5_workaround_audit_spec.spl`: `outcome=OK`, `8/8 PASS` (`RC=0`, 18102 ms). No `E1003` collision on `_sffi_enum_payload` (previously resolved in `core_codegen.spl` by renaming private `_sffi_enum_payload(MirInstKind)` to `_sffi_mir_inst_kind_payload`).
- **Wave 2 native smoke & probe:**
  - `test/04_smoke/native_text_optional_unwrap_byte_at.spl`: `TXTOPT_BUILD_RC=0`, `TXTOPT_RUN_RC=0`, stdout `PASS text_optional_unwrap_byte_at`.
  - In-tree probe `if_val_dict_text.spl` (`if val owner = self.names.get(id)` and `if val owner = names.get(id)` over `Dict<i64, text>`): `IFVAL_BUILD_RC=0`, `IFVAL_RUN_RC=0`, stdout `id:Point:5`, `none`, `id:Point:5`, `none`.
- **Why not retired / closed yet:**
  - The `@workaround` guard at `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:1721` (`self.array_element_struct_syms.get(base_local.id) ?? ""`) is explicitly pinned by `wa_src_lane5_workaround_audit_spec.spl:301-302`.
  - `expr_dispatch.spl` is in flight in upstream PR `#21929`, and retirement requires a Stage-3 build compiled by a Stage-2 built from source without the guard. Kept `verification_pending`; marked the old 2026-12-19 `E1003` failure receipt `stale` and recorded fresh Wave 2 passing receipts.

### 3. `native_list_element_kind_unchecked_places_2026-12-24` — KEPT `verification_pending` (`blk_wave2_stage2_rebuild` cleared)

- **Wave 2 live verification on `any_record_elem.spl` (`fn f(d: list) -> i64: d[0]` called with `f([Pt(x: 25185)])`):**
  - Default warning mode (`SIMPLE_MIR_VERIFY_WARNING_CAP=100000`):
    - `ANYREC_WARN_BUILD_RC=0`, `ANYREC_WARN_RUN_RC=0`
    - Emits: `[mir] build.vp_close_3_probes.any_record_elem: 8:16: [W-ANY-RECORD-ELEMENT] record value of type Pt enters a list (Any) element (array literal); struct and class pointers carry no tag in list so integer reads return a raw address (decision 33) (fn main, module build.vp_close_3_probes.any_record_elem)`
    - `[typecheck-count] W-ANY-RECORD-ELEMENT count=1 module=build.vp_close_3_probes.any_record_elem`
    - Runtime stdout: `26504708256090` (raw address while warning-only).
  - Error toggle (`SIMPLE_MIR_VERIFY_LEVELS="W-ANY-RECORD-ELEMENT=error"`):
    - `ANYREC_ERR_BUILD_RC=1`
    - Fatal compile-time error: `error: MIR lowering error: W-ANY-RECORD-ELEMENT: record value of type Pt enters a list (Any) element (array literal); struct and class pointers carry no tag in list so integer reads return a raw address (decision 33) (fn main, module build.vp_close_3_probes.any_record_elem)`
- **Disposition:** Cleared `blk_wave2_stage2_rebuild`. Kept `blk_decision33_promote_error` (`verification_pending`): `stage2-wave2-build/logs/.../stage2-native-build.log` is `producer=rust-seed` (false zero), and `simple check` stops before MIR, so the Decision 33 full-closure MIR census waits for the Phase D Stage-3 build (`SIMPLE_MIR_VERIFY_WARNING_CAP=100000`) before promoting `W-ANY-RECORD-ELEMENT` to default `error`.

### 4. `vulkan_provider_unpacked_bytes_refused_2026-12-23` — CLOSED

- **Host Vulkan availability (`spark-f0ce`, `linux_aarch64`):**
  - `vulkaninfo`: `/home/yoon/.local/bin/vulkaninfo` (Vulkan Instance Version 1.4.328)
  - Loader: `/usr/lib/aarch64-linux-gnu/libvulkan.so.1 -> libvulkan.so.1.4.328`
  - ICDs in `/usr/share/vulkan/icd.d/`: 11 installed, including `nvidia_icd.json` and `lvp_icd.json`
  - Physical GPU: `GPU0: NVIDIA GB10` (`apiVersion=1.4.312`, `driverVersion=580.173.2.0`, `vendorID=0x10de`, `deviceID=0x2e12`, `PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU`)
  - Provider DSO: built cleanly from `src/runtime/providers/vulkan/vulkan_runtime_provider_v1.c` via `CC=gcc sh scripts/bootstrap/build-vulkan-runtime-provider.shs` (94160 bytes, SHA-256 `d0d479e847a1d3d6518c4e6195e681346e17976bc9a6a4c1759253c820943e9e`)
- **Wave 2 native integration run (`test/02_integration/gpu/vulkan_provider_bytes_native.spl`):**
  - `VK_BUILD_RC=0`
  - **NVIDIA GB10 (default ICD):** `VK_RUN_RC=0`
    ```
    device=NVIDIA GB10 type=integrated
    shader bytes=1288 packed=1288
    pushed packed=8 text packed=16
    PASS checks=20 failures=0
    ```
  - **llvmpipe (`VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json`):** `VK_LVP_RUN_RC=0`
    ```
    device=llvmpipe (LLVM 20.1.2, 128 bits) type=cpu
    shader bytes=1288 packed=1288
    pushed packed=8 text packed=16
    PASS checks=20 failures=0
    ```
- **Specs (`simple-seed --mode=interpreter`):**
  - `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan_unpacked_bytes_repro_spec.spl`: `outcome=OK`, `2/2 PASS` (`RC=0`)
  - `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan_unpacked_bytes_prevention_spec.spl`: `outcome=OK`, `3/3 PASS` (`RC=0`)
  - `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan_provider_candidates_spec.spl`: `outcome=OK`, `2/2 PASS` (`RC=0`)
  - `test/01_unit/compiler/backend/vulkan_provider_admission_spec.spl`: `outcome=OK`, `8/8 PASS` (`RC=0`)
- **Pre-existing unrelated failures observed (untouched):** `vulkan_sffi_provider_ownership_spec.spl` (1/3 pass, 2 fail on historical alias drift) and `vulkan_sffi_provider_parity_spec.spl` (0/4 pass on historical alias drift).
- **Disposition:** Closed `verification_pending -> closed` (`bug_disposition=fixed`).
