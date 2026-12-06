# SLH-DSA-SHA2-256s (FIPS 205) Specification Manual

> Executable unit evidence covering FIPS 205 §11.2.1 SHA-2 tweakable hash instantiations (`F`, `PRF`, `H`, `T_l`, `PRF_msg`, `H_msg`), §10.2 external context framing (`M' = 0x00 || len(ctx) || ctx || M`), §11 Table 2 parameter byte sizes (`128s` / `192s` / `256s`), fail-closed `pk`/`sk`/`sig` length validation, and reduced-parameter end-to-end round-trips.

| Spec File | Executed | Passed | Failed | Skipped | Mode |
|-----------|----------|--------|--------|---------|------|
| `test/01_unit/lib/crypto/slh_dsa_192s_256s_spec.spl` | 20 | 20 | 0 | 0 | cranelift-jit |
| `test/01_unit/lib/crypto/slh_dsa_128s_spec.spl` | 7 | 7 | 0 | 0 | cranelift-jit |

## Scope & FIPS 205 Conformance Rules

### 1. SHA-2 Function-Specific Instantiations (FIPS 205 §11.2.1 Table 4)

For all SLH-DSA SHA-2 parameter sets, `PK.seed` is padded to the underlying compression block size (`64` bytes for SHA-256, `128` bytes for SHA-512) and `ADRS` is compressed to the 22-byte `ADRSc` form:

| Primitive | SLH-DSA-SHA2-128s (`n=16, m=30`) | SLH-DSA-SHA2-192s (`n=24, m=39`) & 256s (`n=32, m=47`) |
|-----------|----------------------------------|--------------------------------------------------------|
| `slh_F(PK.seed, ADRS, M_1)` | `Trunc_n(SHA-256(PK.seed \|\| 0^(64-n) \|\| ADRSc \|\| M_1))` | `Trunc_n(SHA-256(PK.seed \|\| 0^(64-n) \|\| ADRSc \|\| M_1))` |
| `slh_PRF(PK.seed, SK.seed, ADRS)` | `Trunc_n(SHA-256(PK.seed \|\| 0^(64-n) \|\| ADRSc \|\| SK.seed))` | `Trunc_n(SHA-256(PK.seed \|\| 0^(64-n) \|\| ADRSc \|\| SK.seed))` |
| `slh_H(PK.seed, ADRS, M_2)` | `Trunc_n(SHA-256(PK.seed \|\| 0^(64-n) \|\| ADRSc \|\| M_2))` | `Trunc_n(SHA-512(PK.seed \|\| 0^(128-n) \|\| ADRSc \|\| M_2))` |
| `slh_T_l(PK.seed, ADRS, M)` | `Trunc_n(SHA-256(PK.seed \|\| 0^(64-n) \|\| ADRSc \|\| M))` | `Trunc_n(SHA-512(PK.seed \|\| 0^(128-n) \|\| ADRSc \|\| M))` |
| `slh_prf_msg_p(SK.prf, opt_rand, M)` | `Trunc_n(HMAC-SHA-256(SK.prf, opt_rand \|\| M))` | `Trunc_n(HMAC-SHA-512(SK.prf, opt_rand \|\| M))` |
| `slh_h_msg_p(R, PK.seed, PK.root, M)` | `MGF1-SHA-256(R \|\| PK.seed \|\| SHA-256(R \|\| PK.seed \|\| PK.root \|\| M), m)` | `MGF1-SHA-512(R \|\| PK.seed \|\| SHA-512(R \|\| PK.seed \|\| PK.root \|\| M), m)` |

### 2. Parameter Sizes (FIPS 205 §11 Table 2)

| Parameter Set | `pk_bytes` (`2n`) | `sk_bytes` (`4n`) | `sig_bytes` | Accessors |
|---------------|-------------------|-------------------|-------------|-----------|
| `SLH-DSA-SHA2-128s` | 32 | 64 | 7856 | `slh_dsa_128s_{pk,sk,sig}_bytes()` |
| `SLH-DSA-SHA2-192s` | 48 | 96 | 16224 | `slh_dsa_192s_{pk,sk,sig}_bytes()` |
| `SLH-DSA-SHA2-256s` | 64 | 128 | 29792 | `slh_dsa_256s_{pk,sk,sig}_bytes()` |

### 3. External Context Framing & Fail-Closed Validation (FIPS 205 §10.2)

- `slh_dsa_encode_external_msg(msg, ctx)` encodes `M' = 0x00 || toByte(len(ctx), 1) || ctx || msg` and returns an empty array when `ctx.len() > 255`.
- `slh_dsa_256s_sign_external(sk, msg, ctx)` and `slh_dsa_256s_verify_external(pk, msg, ctx, sig)` reject `ctx.len() > 255` and mismatched key/signature byte lengths before executing internal signing or verification.
- `slh_dsa_{128s,192s,256s}_{sign,verify}` validate exact `sk`/`pk`/`sig` byte lengths fail-closed (`[]` on sign error, `false` on verify error).

<details>
<summary>Verified Scenario Summary (20 scenarios in slh_dsa_192s_256s_spec.spl, 7 in slh_dsa_128s_spec.spl)</summary>

## Scenarios (`test/01_unit/lib/crypto/slh_dsa_192s_256s_spec.spl`)

1. **SLH-DSA-SHA2-192s WOTS+ / XMSS / FORS / Hypertree / End-to-End** (6 examples):
   - WOTS+ round-trip at `n=24` (`wots_len=51`, `sig=1224` B).
   - XMSS 4-leaf subtree round-trip (`h'=2`, `n=24`).
   - FORS reduced `(k=4, a=2, n=24)` round-trip.
   - Hypertree reduced `(d=2, h'=2, n=24)` round-trip.
   - End-to-end `slh_keygen_internal_p -> slh_sign_internal_p -> slh_verify_internal_p` accept + bit-0 tamper rejection (`pk=48` B, `sig=2856` B).
2. **SLH-DSA-SHA2-256s WOTS+ / XMSS / FORS / Hypertree / End-to-End** (6 examples):
   - WOTS+ round-trip at `n=32` (`wots_len=67`, `sig=2144` B).
   - XMSS 4-leaf subtree round-trip (`h'=2`, `n=32`).
   - FORS reduced `(k=4, a=2, n=32)` round-trip.
   - Hypertree reduced `(d=2, h'=2, n=32)` round-trip.
   - End-to-end `slh_keygen_internal_p -> slh_sign_internal_p -> slh_verify_internal_p` accept + bit-0 tamper rejection (`pk=64` B, `sig=4832` B).
3. **Public API Surface** (2 examples):
   - Symbol linkage + short-signature / bad-key rejection for `slh_dsa_192s_*` and `slh_dsa_256s_*` (including `_external`).
4. **FIPS 205 §11.2.1 Python `hashlib`/`hmac` Byte-Exact Reference Vectors** (2 examples):
   - `128s` (`n=16, m=30`) byte-exact checks for `slh_F`, `slh_PRF`, `slh_H`, `slh_T_l`, `slh_prf_msg_p`, and `slh_h_msg_p`.
   - `256s` (`n=32, m=47`) byte-exact checks confirming SHA-256 + 64-byte prefix for `slh_F`/`slh_PRF` and SHA-512 + 128-byte prefix (with inner hash before MGF1 in `slh_h_msg_p`) for `slh_H`/`slh_T_l`/`slh_prf_msg_p`/`slh_h_msg_p`.
5. **FIPS 205 §10.2 External Context, Parameter Sizes & Fail-Closed Length Guards** (4 examples):
   - Exact `pk`/`sk`/`sig` size accessors for `128s`, `192s`, `256s`.
   - `slh_dsa_encode_external_msg` exact byte framing (`ctx` length `0`, `3`, `255` accepted; `256` rejected).
   - Reduced-parameter `256s` external context round-trip (`slh_sign_external_p` / `slh_verify_external_p`) + wrong-context and `ctx > 255` rejection.
   - Fail-closed length validation across `192s`/`256s` `sign`, `verify`, `sign_external`, and `verify_external`.

## Scenarios (`test/01_unit/lib/crypto/slh_dsa_128s_spec.spl`)

- Full `128s` WOTS+ (`n=16, len=35`), XMSS (`h'=2`), FORS (`k=2, a=4`), Hypertree (`d=2, h'=2`), end-to-end reduced round-trip + tamper rejection (`pk=32` B, `sig=1360` B), and `128s` size accessors + fail-closed `sk`/`pk`/`sig` length rejection (7 examples, 0 failures).

</details>

## Sibling Module Audit Note

- `src/os/crypto/slh_dsa_xmss.spl`, `src/os/crypto/slh_dsa_fors.spl`, and `src/os/crypto/slh_dsa_hypertree.spl` all forward `(n, hash_id)` consistently to `slh_F`, `slh_PRF`, `slh_H`, and `slh_T_l`.
- Follow-up needed in `src/os/crypto/slh_dsa_fors.spl` (outside Lane A file ownership): `fors_message_to_indices` uses `if bits < a:` instead of `while bits < a:`, which only loads 1 byte per index and underflows `bits` when `a > 8` (full parameters `a=12` for `128s`, `a=14` for `192s`/`256s`). Reduced-parameter specs (`a <= 8`) are unaffected.
