# The Google Cloud KMS sign request had no last brace, so its body was not JSON

**Status:** FIXED 2026-12-23 (P2).

`gcp_kms_asymmetric_sign_request` and `gcp_kms_asymmetric_sign_request_from_credentials`
(`src/lib/nogc_sync_mut/security/kms_vendor_adapters.spl`) wrote the body as one text literal that ends in `}}`. In a text literal that is
one brace (`string_literal_double_brace_collapse_2026-06-16.md`), so the request was

    {"digest":{"sha256":"AbC="}

The existing spec looked only for the digest in the text and passed. No request was sent to Google Cloud, before or after the repair.

Both builders use `gcp_kms_digest_body` now, which adds the last brace as its own literal.

## Runs

Rust seed 21c05364c248, interpreter. `kms_vendor_adapters_spec`: 7 of 8 on the old code (the whole body is compared now), 8 of 8 now.
`kms_request_bodies_are_json_spec`: 1 of 3 on the old code, 3 of 3 now. It parses the body of every KMS builder with the strict parser.
