# Fresh P4b (`0cab0412...`) TODO Verification & Closure Evidence — Batch T6 (2026-12-29)

- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Compiler under test (`P4b`):** `/home/yoon/dev/wt-rel100-bootstrap/build/phased-selfhost-p4-final/p4-from-p3b/bin/simple` (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, `54,234,432` bytes, built in canonical `--compile-mode=file` from `903f4d0145`)

## Closed P1 TODO (1)

### TODO `#905` (P1, `sffi`) — SSH AES-256-GCM SFFI v2 Native Stage-4 Execution & Authority
- `scripts/audit/ssh-gcm-sffi-v2-authority.shs`: **21/21 PASS** (`rc=0`, tagged one-pass carrier; legacy interpreter dispatch removed).
- `test/02_integration/runtime/sffi_crypto_v2_c_runtime_spec.spl`: **3/3 PASS** (`rc=0`).
- Native Stage-4 `P4b` (`0cab0412...`, `--target x86_64-unknown-linux-gnu --backend llvm --runtime-bundle core-c-bootstrap --entry-closure --threads 1`) compiled and executed all 4 SSH AES-256-GCM SFFI v2 typed-failure cases (`os.apps.sshd.ssh_cipher_live.{ssh_encrypt_packet_aes_gcm, ssh_decrypt_packet_aes256_gcm_payload_direct}`):
  - `PASS 1/4 roundtrip len=3`
  - `PASS 2/4 tampered err=GCM packet decryption failed: authentication tag mismatch`
  - `PASS 3/4 malformed key/iv/frame rejected`
  - `PASS 4/4 wrong seqno rejected`
  - `TODO905_NATIVE_SSH_GCM_PASS 4/4` (`build_rc=0`, `run_rc=0`).
