# Text callback examples use the wrong lambda arity

- **Status:** FIXED (P2)

The frozen Windows whole-test campaign found 28 passing doctests and two failures in `src/lib/common/text_advanced.spl`. The `each_char` and `each_line` examples used zero-argument `\:` lambdas, although both APIs accept `fn(text)` and invoke the callback with one text argument. The original failures reported `too many arguments to lambda`.

The repair names the callback argument (`\ch:` and `\line:`). Production function bodies and the earlier 28 passing examples remain unchanged. This is a documentation defect, not unfinished functionality; no development tag is appropriate.

The focused regression at `test/01_unit/lib/common/text_advanced_callback_examples_spec.spl` extracts only these two examples from the actual owner source. It uses the canonical same-file doctest composition—owner source followed by `use std.spec.*` and the selected example—so private-function visibility and module-level mutable callback state retain their original semantics. It checks each child exit status and the examples' actual count assertions.

Producer: `simple-local-20261130-lazy5.exe`, build commit `156d68b87ed07d900f0ee4b354a390bd0269d7aa838c8`. Verification uses the default Simple runner, interpreter mode, `SIMPLE_BINARY` explicitly selected, no Rust runner override, no database writes, and no session daemon.

Evidence is retained under `C:/dev/simple/build/verify/windows-whole-tests-20261130/text-callback-docs/`. Earlier diagnostic harness attempts were not accepted as reproductions: an `it` wrapper introduced a local captured-variable restriction, a Markdown import introduced private-function visibility, and a first same-file harness attempt used a nonexistent temporary parent. Those limitations were corrected in the focused harness without altering the production APIs. The frozen campaign remains the original failure evidence.

Focused verification passed once: exit 0, **2 executed, 2 passed, 0 failed**, 70.0 seconds wall time. The log and command receipt are `repaired-temp-parent.log` and `repaired-temp-parent.txt` in that evidence directory. MC/DC probes are unavailable on the explicitly selected Rust seed; this result verifies the examples, not production coverage or self-hosted compiler qualification.

Per-bug provider input/output and cache-read/cache-create token counts are unavailable. A comparable cohort average and ratio are also unavailable; no usage values were estimated.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-8)

- Verified `each_char` and `each_line` doctests in `src/lib/common/text_advanced.spl:1130,1145` bind 1-argument lambdas (`\ch:`, `\line:`).
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/lib/common/text_advanced_callback_examples_spec.spl`: 2/2 PASS
  - `test/01_unit/lib/common/text_advanced_callback_arity_spec.spl`: 2/2 PASS
