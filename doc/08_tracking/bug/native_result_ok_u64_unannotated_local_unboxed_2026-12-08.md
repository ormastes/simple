# Native AOT `Result<u64, text>` leaves unannotated `Ok(local)` unboxed while `?`/`unwrap` decodes via `rt_value_as_u64`

Status: open
Severity: P1
Area: compiler / MIR lowering (`switch_operators_calls.spl`)
Found: 2026-12-08 (ARM64 Linux native-build verification of `test/04_smoke/sffi_crypto_native_probe.spl`)

## Summary

When a function with declared return type `Result<u64, text>` constructs `Ok(local)` from a local binding whose `u64` type is inferred rather than explicitly annotated (`val packet_length = ssh_get_u32(data, 0u64).to_u64()`), native MIR lowering skips `box_u64_runtime_value(payload_local)` before calling `rt_enum_new(0, 0, payload)`. Meanwhile, the caller's `?` / `.unwrap()` site reads the declared `Result<u64, text>` return type and emits `rt_enum_payload` followed by `rt_value_as_u64(payload)`, shifting the unboxed value right by 3 bits (`12 >> 3 == 1`).

## Evidence (ARM64 Linux `native-build --runtime-bundle core-c-bootstrap`)

Observed disassembly of `/tmp/sffi_crypto_native_probe`:

- Inside `os.apps.sshd.ssh_cipher_live._validate_gcm_wire_packet` (`0x1c5b8..0x1c5cc`):
  `w20` holds raw `12` (`0xc`), passed unboxed into `x2` (`rt_enum_new(0, 0, x20)`).
- Inside caller `os.apps.sshd.ssh_cipher_live.ssh_decrypt_packet_aes256_gcm_payload_direct` (`0x1c664..0x1c670`):
  `bl rt_enum_payload` returns `12`, then `bl rt_value_as_u64` shifts `12 >> 3 == 1`, so `packet_length` becomes `1` instead of `12` and triggers `if payload.len() > packet_length - 5u64` (`"GCM packet decryption failed: payload length invalid"`).

Root cause in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`:

- `lower_enum_construct_named` (~L7355) checks only `self.local_mir_type_of(payload_local)` for `MirTypeKind.U64` before calling `box_u64_runtime_value(payload_local)`.
- `enum_payload_value` (~L812) dispatches `case MirTypeKind.U64:` to `rt_value_as_u64` from the consumer's `result_type`.

## Reproducer

```simple
fn f(data: [u8]) -> Result<u64, text>:
    val n = ssh_get_u32(data, 0u64).to_u64()  # without `: u64`, lower_enum_construct_named leaves n unboxed
    Ok(n)

fn g(data: [u8]) -> Result<u64, text>:
    val x = f(data)?  # decodes via rt_enum_payload + rt_value_as_u64(n) -> n >> 3
    Ok(x)
```

## Fix Needed

In `switch_operators_calls.spl` (`lower_enum_construct_named` / `encode_declared_enum_payload_slot` / `to_u64` local type propagation), box `Result<u64, _>` / `Option<u64>` payloads against the declared expected variant payload type (as well as `local_mir_type_of`) and ensure `.to_u64()` preserves `MirTypeKind.U64` in `local_mir_type_of` on unannotated `val` bindings.
