# Wave F Lane F3 — Verification & Closure Evidence (2026-12-21)

- **Lane:** Wave F Lane F3 (`todo_db.sdn` exclusive owner)
- **Branch:** `work/rel100-carbon-wave-f3-vp-todos-20261221`
- **Base commit (`F_BASE`):** `5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`
- **Environment:** `linux_aarch64_gb10` (Linux aarch64, NVIDIA GB10 GPU, `Xvfb` available in `$HOME/toolchains/xvfb-root/root/usr/bin`, NVIDIA Vulkan ICD `/usr/share/vulkan/icd.d/nvidia_icd.json`)
- **Seed Binary (`<tip-seed>`):** Rust bootstrap seed (`sha256: a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`, `stage=seed`, `execution_mode=interpreter`, `backend=rust_seed`)
- **Policy Authority:** `doc/07_guide/infra/tracking/tracking_acceptance_policy.md` and `src/lib/common/database/tracking_policy_v2.spl` (§9 & §10)
- **Scope:** Verified 5 `verification_pending` TODOs (`#446`, `#448`, `#1388`, `#1367`, `#1335`); zero source files and zero bug shards modified.

---

## Disposition Summary

| TODO | Priority | Applicability / Confidence | Component | Old -> New Status | §9 Verdict | Disposition |
|---|---|---|---|---|---|---|
| `#446` | P1 | `common` / `reviewed` | `core_lib.crypto` | `verification_pending` -> `closed` | `allowed_common_global` | `completed` |
| `#448` | P1 | `multi_platform` / `reviewed` | `core_lib.crypto` | `verification_pending` -> `verification_pending` | `verification_pending` | held |
| `#1388` | P3 | `common` / `reviewed` | `compiler.driver` | `verification_pending` -> `closed` | `allowed_common_global` | `completed` |
| `#1367` | P3 | `configuration_specific` / `reviewed` | `compiler.backend` | `verification_pending` -> `verification_pending` | `verification_pending` | held |
| `#1335` | P3 | `environment_specific` / `reviewed` | `app_lib.ui` | `verification_pending` -> `verification_pending` | `verification_pending` | held |

---

## Detailed Live Evidence at `F_BASE` (`5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`)

### 1. `TODO #446 [P1]` — CLOSED (`allowed_common_global`)

- **Classification:** `common`, `core_lib.crypto`, `implementation`, `reviewed` (`root_owner_ref=src/os/crypto/chacha20_poly1305.spl`, `review_ref=doc/08_tracking/evidence/goal_s2_w2_l2c_2026-12-18.md`).
- **Scope selector added:** `446, primary, host_os, linux` (explicit non-vacuous selector matching `route_ref=primary`).
- **Live results at `F_BASE`:**
  - `w2a_owner_446` — `test/01_unit/lib/crypto/chacha20_poly1305_dyn_input_rejection_spec.spl`: **PASS 2/2** (`outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`), receipt `rcpt_f3_446_dyn_reject_20261221`.
  - `crit_446_rfc8439` — `test/01_unit/lib/crypto/chacha20_poly1305_rfc8439_spec.spl`: **PASS 12/12** (`outcome=OK declared>=12 executed=12 passed=12 failed=0 skipped=0 blocked=0 dropped=0`), receipt `rcpt_f3_446_rfc8439_20261221`.
  - `crit_446_audit` — `sh scripts/audit/crypto-sffi-checked-callers.shs`: **PASS** (`rc=0`, `crypto SFFI checked-caller audit: PASS`), receipt `rcpt_f3_446_audit_20261221`.
- **Contradictory failures:** Zero active `fail` receipts (prior `rcpt_s2w2l2c_446_audit_20261218` is `stale`).
- **Notes:** Sibling crypto TODOs `#441`, `#442`, `#443`, `#445`, `#447`, `#449` are already `closed`. Per §9, `release_qualification_independent=true`: independent Stage-4 / cross-platform release qualification remains tracked separately.

### 2. `TODO #448 [P1]` — KEPT `verification_pending`

- **Classification:** `multi_platform`, `core_lib.crypto`, `implementation`, `reviewed` (`root_owner_ref=src/os/crypto/aes128_gcm.spl`, `review_ref=doc/08_tracking/evidence/goal_s2_w2_l2c_2026-12-18.md`).
- **Declared scope selector:** `448, primary, target_os, linux` (single declared group `primary`).
- **Live results at `F_BASE` (4/4 seed/shell criteria PASS):**
  - `w2a_owner_448` — `test/01_unit/lib/crypto/aes256_gcm_no_seed_extern_spec.spl`: **PASS 2/2** (`outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`), receipt `rcpt_f3_448_no_seed_ext_20261221`.
  - `crit_448_aes_nist` — `test/01_unit/os/crypto/aes_modes_nist_spec.spl`: **PASS 22/22** (`outcome=OK declared>=22 executed=22 passed=22 failed=0 skipped=0 blocked=0 dropped=0`), receipt `rcpt_f3_448_aes_nist_20261221`.
  - `crit_448_aes256_audit` — `sh scripts/audit/aes256-gcm-sffi-authority.shs`: **PASS** (`rc=0`, `AES-256-GCM SFFI authority audit: PASS (33 audited byte-read calls/1 module extern; rt_tls13_aes256_gcm_{encrypt,decrypt} remain registry/interpreter-backed for ssh_cipher_live; constant-time tag accumulator in std.common.crypto.aes_gcm; once-per-message schedule retained; no unsafe wrappers or forced inlining)`), receipt `rcpt_f3_448_aes256_audit_20261221`.
  - `crit_448_ssh_cipher_pure_audit` — `sh scripts/audit/ssh-cipher-pure-boundary.shs`: **PASS** (`rc=0`, `Pure Simple SSH cipher boundary audit: PASS (no SFFI/logging; exact AES key/IV/frame/output contracts)`), receipt `rcpt_f3_448_ssh_cipher_audit_20261221`.
- **Two-tree source-drift check (`git diff --stat d93946be148 5d24f4bb5adc -- ...`):**
  - **Zero byte delta** between `d93946be148` and `5d24f4bb5adc` on:
    - `src/lib/common/crypto/aes*`
    - `src/os/crypto/aes*`
    - `src/os/crypto/gcm*`
    - `src/lib/nogc_sync_mut/simd_crypto.spl`
    - `test/fixtures/devhub/native_os_crypto_kat/main.spl`
  - **Changed transitively / in native runtime (`5 files changed, 1694 insertions(+), 42 deletions(-)`):**
    - `src/os/crypto/curve25519_smalllimb.spl` (`24 +-`, commit `fd4e2c2c404`, transitively imported by `test/fixtures/devhub/native_os_crypto_kat/main.spl:11` via `src/os/crypto/curve25519.spl:14`).
    - `src/runtime/runtime.h` (`141 +`), `src/runtime/runtime_crypto_sffi_v2_impl.h` (`627 +`), `src/runtime/runtime_native.c` (`240 +-`), and `src/runtime/runtime_simd_dispatch.c` (`704 +-`) in commits `f0c32aed23b` and `1cffe87c435`.
- **Why held at `verification_pending` (Round-2 fix):**
  - Prior native KAT receipt `rcpt_s2w2l2c_448_kat_20261218` (`d93946be148`, `20/20` `phase3b`) was marked **`stale`** (preserved, not deleted) because the transitive import `curve25519_smalllimb.spl` and C runtime files changed after `d93946be148`.
  - Recorded honest `not_run` (`executed_count=0`) receipt `rcpt_f3_448_native_kat_stale_20261221` for `crit_448_native_kat` at `F_BASE`.
  - Added blocker `blk_f3_448_native_kat_post_sffi_v2`: requires (a) replaying `native_os_crypto_kat/main.spl` natively after the `fd4e2c2c404` / `f0c32aed23b` / `1cffe87c435` changes and (b) resolving the `multi_platform` vs `configuration_specific`/`common` + `execution=native` selector mismatch before closure.
  - Linked bug `os_crypto_native_failures_2026_10_31` has status `verification_pending` (read-only, untouched).

### 3. `TODO #1388 [P3]` — CLOSED (`allowed_common_global`)

- **Classification:** `common`, `compiler.driver`, `implementation`, `reviewed` (`root_owner_ref=src/compiler/80.driver/cache/gc/verified_generation_reachability_v1.spl`, `review_ref=test/01_unit/compiler/cache/semantic_live_execution_r100_v1_spec.spl`).
- **Scope selectors added (`route_ref=seed_interpreter`):** `host_os=linux`, `execution=interpreter`, `stage=seed`.
- **Live result at `F_BASE`:**
  - `semantic_live_execution_r100_unit` — `test/01_unit/compiler/cache/semantic_live_execution_r100_v1_spec.spl`: **PASS 3/3** (`outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0`), receipt `rcpt_f3_1388_r100_20261221`.
- **Obsolete failure receipt preserved & marked stale:** `rcpt_s4l1c_1388_seed_repro_20261218` (`2026-12-18`, `c81ff56eb924ca62808506426a74ba28e4f7acb3`) transitioned `fail` -> `stale` (row preserved intact, superseded by `rcpt_bug_lane2_1388_r100_20261220` and `rcpt_f3_1388_r100_20261221`).
- **Linked bug (read-only check):** `doc/08_tracking/bug/db/semantic_live_execution_r100_scope_generation_mismatch_2026_12_12.sdn` status is `verification_pending` (untouched).

### 4. `TODO #1367 [P3]` — KEPT `verification_pending`

- **Classification:** `configuration_specific`, `compiler.backend`, `implementation`, `reviewed`.
- **Declared primary selector group:** `primary` (`target_os=baremetal`, `backend=cranelift`).
- **Live results at `F_BASE` (host lanes only):**
  - `vfs_ovmf_selftest` — `sh scripts/check/check-simpleos-vfs-server-roundtrip-ovmf.shs --selftest`: **PASS 9/9** (`rc=0`, `[vfsrt] selftest: 9 fixture(s) OK`, `PASS — 9 check(s) checked, selftest fixtures only (no VM was booted)`), receipt `rcpt_f3_1367_ovmf_st_20261221`.
  - `cranelift_unwrap_contract` — `test/01_unit/compiler/backend/cranelift_runtime_unwrap_semantics_spec.spl`: **PASS 2/2** (`outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`), receipt `rcpt_f3_1367_unwrap_20261221`.
- **Scope selectors added:** Explicit selectors for `linux_aarch64_selftest` (`host_os=linux`, `host_arch=aarch64`) and `linux_aarch64_seed_interp` (`host_os=linux`, `host_arch=aarch64`, `execution=interpreter`, `stage=seed`); `primary` (`target_os=baremetal`, `backend=cranelift`) preserved intact.
- **Primary acceptance criterion added (Round-2 fix):** `ovmf_baremetal_pcimgr_gate` (`scripts/check/check-simpleos-vfs-server-roundtrip-ovmf.shs`, `route_ref=primary`, `policy=all_required_routes`) with honest `not_run` (`executed_count=0`) receipt `rcpt_f3_1367_ovmf_baremetal_20261221` at `F_BASE`.
- **§9 verdict:** `verification_pending` (missing valid passing receipt for `ovmf_baremetal_pcimgr_gate:primary`).
- **Why held at `verification_pending`:** Neither host passing receipt satisfies `primary` (`target_os=baremetal`, `backend=cranelift`). Live baremetal `x86_64-unknown-none` Cranelift OVMF boot and `src/os/services/pcimgr/pcimgr.spl` sentinel removal remain unmet. Added blocker `blk_f3_1367_baremetal_cranelift_ovmf`.

### 5. `TODO #1335 [P3]` — KEPT `verification_pending`

- **Classification:** `environment_specific`, `app_lib.ui`, `implementation`, `reviewed`.
- **Declared primary selector group:** `primary` (`host_os=linux`, `provider=vulkan`, `device=display`).
- **Live results at `F_BASE`:**
  - `s1_w3_l3e_1335_self_check` — `sh scripts/check/check-gui-vulkan-window.shs --self-check`: **PASS** (`rc=0`, `GUI Vulkan window provenance self-check: PASS`), receipt `rcpt_f3_1335_self_check_20261221`.
  - `s1_w3_l3e_1335_live_xvfb_wsi` — `sh scripts/check/check-gui-vulkan-window.shs` with `Xvfb` on `PATH`, `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json`, and `SIMPLE_BIN=<tip-seed>`: **fail-closed `rc=2`**, `overall=fail`, `error=unprovenanced-simple-bin:<tip-seed>`. Recorded honestly as `not_run` (`executed_count=0`, receipt `rcpt_f3_1335_live_xvfb_wsi_20261221`).
- **Scope selectors added:** Explicit selectors for `posix_sh` (`host_os=linux`) and `linux_xvfb_wsi` (`host_os=linux`, `provider=vulkan`, `device=display`, `stage=stage4`); `primary` preserved intact.
- **Why held at `verification_pending`:** `check-gui-vulkan-window.shs` enforces `stage4_verify_candidate_provenance "$SIMPLE_BIN.provenance.env" "$SIMPLE_BIN" "$ROOT_DIR"`. No post-fix Stage-4 provenanced CLI artifact with `.provenance.env` exists in this worktree (`bin/release/` absent). Added blocker `blk_f3_1335_stage4_provenanced_vulkan_replay`.

---

## Tooling & Policy Note

- No `cargo` commands were executed in this lane.
- All `.spl` specs were executed using `<tip-seed>` (`sha256: a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`) with `SIMPLE_LIB=<worktree>/src`.
- Historical rows in `todo_acceptance_receipts`, `todo_work_claims`, `todo_classification`, `todo_effort`, `todo_acceptance`, and `todo_scope_selectors` were preserved without deletion.
