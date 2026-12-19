# Native: text payload bound by enum pattern prints as integer

**Status:** CLOSED (2026-12-19) — verified on `STAGE2_TIP` (`native-build --backend llvm` single & cross-module probes) and `SEED_TIP` MIR specs
**Severity:** P2
**Date:** 2026-10-31

## Symptom

On the pinned producer, a text payload bound by an enum pattern, `MalformedSchema(message)`, printed as a raw 13-digit integer through both `"{message}"` and `"x: " + message`. Calling `.len()` and `.contains()` on the same binding worked.

## Evidence

- Seen in `fresh_secured_db` and `sqlcipher4_error_text`.

## Unverified

- Whether the defect reproduces on a rebuilt compiler. Not tested.
- Whether the cause is in pattern binding or in text interpolation and concatenation.

## Wave C W3 Verification (2026-12-19)

- Host: `linux_aarch64`, checkout `0900435d3f85`, pinned `SEED_TIP` (`59dced1d2b11`) & `STAGE2_TIP` (`7c97737256b9`) from `c1f6d40415a5`.
- `SEED_TIP test --mode=interpreter`:
  - `test/01_unit/compiler/mir/enum_pattern_text_payload_interp_spec.spl`: `3 total, 3 passed, 0 failed` (`rc=0`).
  - `test/01_unit/compiler/mir/try_unwrap_text_interp_concat_spec.spl`: `5 total, 5 passed, 0 failed` (`rc=0`).
- `STAGE2_TIP native-build --backend llvm`:
  - Single-module `StoreError.MalformedSchema(text)` probe: `B5_OUT interp=[bad: schema_err] concat=[x: schema_err]` / `B5_PASS` (`rc=0`).
  - Cross-module `StoreError.MalformedSchema(text)` probe: `B5XM interp=[bad: xm_schema] concat=[x: xm_schema]` / `B5XM_PASS` (`rc=0`).
- **Status:** `CLOSED (2026-12-19)`.
