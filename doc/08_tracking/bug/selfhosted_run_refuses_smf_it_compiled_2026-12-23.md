# Self-hosted `run` refuses an SMF that the same compiler wrote (2026-12-23)

**Status:** VERIFICATION PENDING (P2). Fixed in `244ab7e0df0`; needs a Stage 2 that contains it.
**Host:** linux aarch64. **Compiler:** Stage 2 `12300caf1aed`, source `eefba6a212f`; also Stage 2 `c977f89e6f12`.

```
simple compile test/fixtures/repro/rel100_c21f_b/hello.spl -o h.smf     # exit 0, 920 bytes
simple run h.smf
error: SMF load failed for h.smf: Invalid SMF magic: expected 'SMF\0'      # exit 1
```

The last 96 bytes of the file start with `53 4d 46 00 01 03`: the magic and version 1.3, where `find_smf_header_offset`
looks for a v1.3 trailer. So the writer looks right and a reader step before or in the header search is wrong. Not found yet.

Done when `run h.smf` prints the program output on a Stage 2 built from the fix.

This blocks the SMF part of `cross_language_actual_execution_mode_receipt_missing_2026-08-12`.
