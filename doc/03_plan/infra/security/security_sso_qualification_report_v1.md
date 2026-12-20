# Simple Security & SSO Architecture Qualification Report v1

**Date:** 30 November 2026  
**Target branch:** `release/1.0.0`  
**Reference plan:** `doc/03_plan/infra/security/security_sso_architecture_implementation_plan.md`  
**Host runner used for qualification:** Windows host via `simple-local-20261129-lazy2.exe` (interpreter execution under `SIMPLE_LIB=src`)

---

## 1. Release Branch PR Lineage

| Phase | Scope | PR / Commit Status |
|---|---|---|
| Phase 0 | Authority model (`authority_v1.spl`), MDSOC security closure (`src/compiler/85.mdsoc/security.spl`), runtime context/advice/enforcement gates, `gc_async_mut`/`nogc_async_mut` facades | Merged onto `release/1.0.0` in PR #12864 (`917163c0f3e5e0390a11b5e0f09c438a7cd0d313`) |
| Phase 1 | Provider/algorithm selector (`provider_v1.spl`, `algorithm_selector.spl`), qualified AEAD facade (`dyn_facade.spl`), encrypted vault envelopes & store, Linux/Windows/macOS adapters, `ssecd` broker/CLI | Merged onto `release/1.0.0` in PR #12865 (`9aee0cca45c921bd5ddf6238136c8d0021346867`) |
| Phase 2–3 | Private `ssod` authority store/server, 7-step enrollment, SSH user/host CA & KRL, V2 broker/constrained-agent SSH plans, workload admission, complete `EdDSA`/`ES256`/`RS256` JWT/JWKS, strict OIDC validation, PKCE, Device Flow, atomic refresh rotation & DPoP, WebAuthn Level 3, Web BFF, mobile lifecycle | Merged onto `release/1.0.0` in PR #12874 (`802058520446f62279add12c9943692af7e20153`) |
| Phase 4–5 | FreeBSD/OpenBSD/NetBSD/SimpleOS HAL providers, SDN policy compiler + workspace tightening rules, Caret shared GUI/TUI/CLI/A2UI security service, hash-chained redacted audit pipeline, bounded verification cache + scoped connection pool, perf benchmarks, Section 16 E2E acceptance suite, qualification report | Landing from `work/security-sso-phase4-5-20261130` onto `release/1.0.0` |

---

## 2. Observed Verification Results (Windows Host Interpreter)

All spec files below executed with `EXIT:0` and `outcome=OK` on `simple-local-20261129-lazy2.exe`:

| Check | Result (`passed/executed`) | Verdict |
|---|---|---|
| `test/01_unit/lib/security/phase0_authority_model_spec.spl` | 8 / 8 passed (0 failed, 0 skipped) | `outcome=OK` (pre-PR #12864 & #12865 merge) |
| `test/01_unit/compiler/mdsoc/security_dimension_phase0_spec.spl` | 3 / 3 passed (0 failed, 0 skipped) | `outcome=OK` (pre-PR #12864 merge) |
| `test/01_unit/lib/security/phase1_vault_provider_broker_spec.spl` | 5 / 5 passed (0 failed, 0 skipped) | `outcome=OK` (verified post-Phase 4 `registry_v1.spl` edit) |
| `test/01_unit/lib/security/phase2_ssod_authority_ssh_spec.spl` | 3 / 3 passed (0 failed, 0 skipped) | `outcome=OK` (pre-PR #12874 merge) |
| `test/01_unit/lib/security/phase3_jwt_oidc_web_mobile_spec.spl` | 4 / 4 passed (0 failed, 0 skipped) | `outcome=OK` (pre-PR #12874 merge) |
| `test/01_unit/lib/common/jwt_spec.spl` | 12 / 12 passed (0 failed, 0 skipped) | `outcome=OK` (pre-PR #12874 merge) |
| `test/01_unit/lib/nogc_sync_mut/oidc/id_token_spec.spl` | 3 / 3 passed (0 failed, 0 skipped) | `outcome=OK` (pre-PR #12874 merge) |
| `test/01_unit/lib/security/phase4_bsd_simpleos_policy_caret_spec.spl` | 3 / 3 passed (0 failed, 0 skipped) | `outcome=OK` (Phase 4/5 current branch) |
| `test/05_perf/security/security_sso_perf_spec.spl` | 1 / 1 passed (0 failed, 0 skipped) | `outcome=OK` (Phase 4/5 current branch) |
| `test/03_system/security/security_sso_end_to_end_spec.spl` | 3 / 3 passed (all 15 Section 16 scenario groups; 0 failed, 0 skipped) | `outcome=OK` (Phase 4/5 current branch) |
| `test/01_unit/lib/security/security_support_spec.spl` | 19 / 19 passed (0 failed, 0 skipped) | `outcome=OK` (verified post-Phase 4/5 edits) |
| `src/app/ssecd/main.spl providers` | Listed 5 core providers cleanly | `EXIT:0` (verified post-Phase 4/5 edits) |
| `src/app/ssod/main.spl status` & `jwks` | Printed `realm=local.lan`, `issuer=https://sso.local.lan`, valid OKP/Ed25519 JWK | `EXIT:0` (pre-PR #12874 merge) |
| Audit guard: `rt_env_get`/`rt_process_run`/`rt_process_run_timeout` in Phase 4/5 modules | 0 matches | PASS |
| Layout check: `*_spec.spl` under `doc/06_spec` | 0 files | PASS |

---

## 3. Observed Microbenchmark Timings (Windows Host Interpreter)

Measured in `test/05_perf/security/security_sso_perf_spec.spl` using `std.nogc_sync_mut.io.time_ops.current_time_ms()` under interpreter mode (`simple-local-20261129-lazy2.exe`). These numbers reflect pure-Simple interpreter execution, not native AOT compilation:

| Benchmark | Observed Elapsed Time | Notes |
|---|---|---|
| `local_no_security_startup_50iters_ms` | `4 ms` | Ordinary loop path executes with zero broker/ssod startup |
| `gate_admit_50iters_ms` | `27 ms` | In-process `CapabilityGate.admit_operation` |
| `verification_cache_200hits_ms` | `122 ms` | Bounded `VerificationCacheV1` lookup with live expiry/revocation/epoch recheck |
| `chacha20_poly1305_10cycles_ms` | `1272 ms` | Pure-Simple ChaCha20-Poly1305 seal + open (128-byte payload) |
| `ed25519_2cycles_ms` | `17641 ms` | Pure-Simple scalar Ed25519 sign + verify in interpreter mode |
| `sdn_policy_compile_1iter_ms` | `3 ms` | Host SDN parse + provider selection + SHA-256 policy snapshot compile |

---

## 4. Platform & Hardware Qualification Boundaries (Honest Scope)

| Platform / Provider | Verified Here | Explicit Non-Host Exclusions & Follow-On Qualification Needed |
|---|---|---|
| **Windows (`windows.dpapi_vault`, `windows.cng_pcp_tpm`, named pipe gate)** | Pure-Simple policy, envelope, provider selection, caller identity validation, and end-to-end protocol contracts executed cleanly on Windows host. | Live hardware TPM/CNG PCP key creation/attestation (`NCrypt*`) and OS kernel named-pipe ACL/impersonation verification against a live broker socket require privileged Windows integration hardware. |
| **Linux (`linux.software_vault_peercred`)** | Capability matrix, caller UID rejection rules, and protocol contracts tested in cross-platform unit & E2E specs. | Live kernel `SO_PEERCRED`, Secret Service DBus IPC, and Linux `/dev/tpmrm0` require a Linux host runner. |
| **macOS / iOS / Android (`macos.*`, `ios.secure_enclave_app_scoped`, `android.keystore_*`)** | Capability contracts, WebAuthn/OIDC/mobile lifecycle state machine, and Binder caller UID/signature gate logic verified. | Native macOS XPC / Keychain / Secure Enclave, `ASWebAuthenticationSession`, Android StrongBox/TEE Keystore, and live Android Binder kernel transactions require Apple/Android device runners. |
| **BSD (`freebsd.capsicum_vault`, `openbsd.pledge_unveil_vault`, `netbsd.independent_vault`)** | Distinct provider capabilities, Capsicum `dirfd`/path rules, OpenBSD `pledge`/`unveil` lock checks, and NetBSD anti-inheritance enforcement verified in `phase4_bsd_simpleos_policy_caret_spec.spl`. | Live OS syscalls (`cap_enter(2)`, `openat(2)`, `pledge(2)`, `unveil(2)`, `LOCAL_PEERCRED` / `LOCAL_PEEREID`) require dedicated FreeBSD/OpenBSD/NetBSD VMs or hosts. |
| **SimpleOS (`simpleos.hal_security`)** | All 8 HAL contract validations (`SimpleOsHalCapabilitiesV1`), fail-closed `ProviderErrorCode.UnsupportedRequirement`, and boot incarnation key invalidation verified. | Live SimpleOS kernel syscall/HAL drivers must be qualified inside SimpleOS VM/hardware boot runs once HAL backends are wired. |
| **Native AOT & Side-Channel Crypto** | ChaCha20-Poly1305 and Ed25519 functional correctness and no-downgrade dynamic facade policies verified under interpreter mode. | AOT compiled performance budgets and constant-time / zeroization assembly audits remain unverified until AOT crypto backends and native profiler harnesses run. |

---

## 5. CI Host Attestation & Supply-Chain Update (2026-12-05)

While OS-native hardware security providers (Windows CNG/TPM, Linux kernel `SO_PEERCRED`/`/dev/tpmrm0`, Apple Secure Enclave, BSD Capsicum/`pledge`, SimpleOS HAL) retain the hardware qualification boundaries above, CI/host check attestation was completed via `simple.ci-host-attest/v2`:
- `config/check/ci_trusted_hosts.sdn` (`simple.ci-trusted-hosts/v1`) and `config/check/ci_attest_checks.sdn` (`simple.ci-attest-checks/v1`) declare BASE-only trusted hosts, public key hashes, salt commitments, allowed check IDs, and pinned command SHA-256 digests.
- `scripts/setup/setup-ci-host-key.shs`, `scripts/check/ci-host-attest.shs`, `scripts/check/verify-ci-host-attest.shs`, and `.github/workflows/ci-host-attest-verify.yml` enforce closed execution-only signing, out-of-repo `0600` keys + anti-LLM-mimic host salts, and BASE-only verification (`test/01_unit/scripts/ci_host_attest_test.shs` PASS).
