# Fresh P4b (`0cab0412...`) TODO Verification & Closure Evidence — Batch T5 (2026-12-29)

- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Compiler under test (`P4b`):** `/home/yoon/dev/wt-rel100-bootstrap/build/phased-selfhost-p4-final/p4-from-p3b/bin/simple` (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, `54,234,432` bytes, built in canonical `--compile-mode=file` from `903f4d0145`)

## Closed P1 TODOs (2)

### TODO `#448` (P1, `crypto`) — Native OS AES-128-GCM / AES-256-GCM / X25519 KAT & SFFI Authority
- `test/fixtures/devhub/native_os_crypto_kat/main.spl` compiled and executed natively via fresh `P4b` (`--target x86_64-unknown-linux-gnu --backend llvm --runtime-bundle core-c-bootstrap --entry-closure --threads 1`): `build_rc=0`, `run_rc=0`, **20/20 KAT PASS** (`aes128gcm` tc1–tc4 encrypt/decrypt/corrupt-tag, `aes256gcm` tc13–tc16 encrypt/decrypt/corrupt-tag, `x25519` tv1/tv2/alice public/ecdh shared, `KAT FAILURES 0`).
- `scripts/audit/aes256-gcm-sffi-authority.shs`: **PASS** (`rc=0`, 33 audited byte-read calls / 1 module extern, barrier-backed `constant_time_compare_bytes`).
- `scripts/audit/ssh-cipher-pure-boundary.shs`: **PASS** (`rc=0`).
- Prior verified seed/unit specs: `aes256_gcm_no_seed_extern_spec.spl` (2/2 PASS) and `aes_modes_nist_spec.spl` (22/22 PASS).
- Classification/selector reconciliation: resolved to `common` (portable crypto KAT + C SFFI authority; Windows-host native replay remains independently tracked in TODO `#1590`) with `primary` `execution=native`, `stage=stage4` selectors.

### TODO `#1269` (P1, `compiler`) — LLVM Empty Aggregate Verification & Strict Operand List Getter
- `scripts/check/check-native-aggregate-empty-option.shs --compiler $P4B`: **PASS** (`exit=0`, `probe_sha256=72b1b764d921184b38f8310469be31be6a5cf91eb6bc5057a96e4d53e295c6e3`, `one=1 empty=0`).
- Strict operand list getter `_sffi_mir_operand_list_payload_req` confirmed restored in `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:260` (panics if required tuple payload slot is absent) and compiled into fresh `P4b` (`0cab0412...`).
