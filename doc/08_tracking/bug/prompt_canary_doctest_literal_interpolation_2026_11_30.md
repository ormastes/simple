# Canary example interpolates an undeclared placeholder

- **Status:** FIXED (P2)

The frozen Windows whole-test campaign reported four passing examples and one failure in `src/lib/nogc_sync_mut/security/validation/prompt_sanitizer.spl`. Its `inject_canary` example passed the ordinary interpolating string `"Hello {user}"` without declaring `user`, so it failed before the function could execute.

The implementation correctly appends a newline and `[CANARY:<token>]` to the supplied prompt. The documentation must treat its template placeholder as literal data, using `r"Hello {user}"`. The repair adds only that raw-text prefix; the production function body and the other three separately tracked library-family copies remain unchanged.

`test/01_unit/lib/nogc_sync_mut/security/prompt_canary_owner_example_spec.spl` extracts only the actual `inject_canary` example and appends it to the complete owner source, preserving same-file semantics. It retains the example's canary-presence assertion and adds an exact oracle for the literal prompt plus the single newline and canary suffix. The child must then print `canary-example-ok` and exit zero.

The faithful baseline reproduced the original `variable user not found` error: exit 1, one executed case, one failure, 61.0 seconds. Producer: lazy5 build `156d68b87ed07d900f0ee4b354a390bd0269d7aa838c8`, default Simple runner, interpreter mode, `SIMPLE_BINARY` selected explicitly, and no Rust runner override. Evidence is retained under `C:/dev/simple/build/verify/windows-whole-tests-20261130/prompt-canary-doc/`.

After the one-character source-documentation correction, the focused regression passed once: exit 0, one executed case, one pass and no failures, 59.0 seconds. The exact-value oracle confirms `Hello {user}` remains literal and the canary suffix is appended once. Receipts are `baseline-owner-example.txt` and `raw-prompt-visible.txt` with their corresponding logs.

This is a documentation-literal regression, not evidence that an external language model will obey a canary instruction. It does not change sanitization behavior or qualify MC/DC on the selected seed. The earlier four passing examples are retained without rerunning them.

Per-bug provider input/output and cache-read/cache-create token counts are unavailable. Comparable cohort average and ratio are unavailable; no usage values were guessed.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-8)

- Verified `src/lib/nogc_sync_mut/security/validation/prompt_sanitizer.spl:120` uses raw literal `r"Hello {user}"`.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/lib/nogc_sync_mut/security/prompt_canary_owner_example_spec.spl`: 1/1 PASS
  - `test/01_unit/lib/nogc_sync_mut/security/prompt_sanitizer_canary_spec.spl`: 2/2 PASS
