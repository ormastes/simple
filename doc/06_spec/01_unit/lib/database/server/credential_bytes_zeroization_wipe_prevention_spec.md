# Server Credential Byte Zeroization Wipe Prevention Spec

Prevention guard for `simpleos_server_credential_zeroization_gap_2026-08-14`, verifying volatile zeroization of caller-owned byte buffers and post-wipe `CapabilityTable` authentication.

## Scenarios
1. `sha256_u8_hex_zeroizing` matches `sha256_u8_hex` and `secure_zero_u8_slots` leaves zero residual non-zero bytes.
2. `CapabilityTable.register_authenticated_bytes` authenticates the wire credential even after caller-side buffer zeroization.
