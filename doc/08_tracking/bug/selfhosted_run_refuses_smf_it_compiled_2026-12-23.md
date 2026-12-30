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

## 2026-12-27 W15-ARM re-check (thor, `d79c435f3f6`)

- `244ab7e0df0` IS an ancestor of `HEAD` (`d79c435f3f6`).
- `FRESH_SIMPLE` (`/tmp/carbon-selfhost-w13b/phase3-a/simple`, sha256 `e20aa7ff2f7a7c5149fe6e2a2561536ff281a491af5f98daeefe632f97c658cf`, slim-core) compiled `test/fixtures/repro/rel100_c21f_b/hello.spl` to `/tmp/w15-arm-smf/h.smf` (`compile_rc=0`, 1507 bytes, v1.3 trailer `53 4d 46 00 01 03` at EOF-96), but `FRESH_SIMPLE run` exits 1 with `CORE-E-OPTIONAL-TOOL: optional command 'smf-run' is not installed in this slim-core binary`.
- `/tmp/sq2-rc-bin/simple` (`rc.87`, sha256 `1b179e5c153fa0892e1ccaa4aa5ce32cca618147240385125f656542e54817fc`) failed at compile with `SMF module test.fixtures.repro.rel100_c21f_b.hello: ELF named code symbol is not a function` (`compile_rc=1`).
- `/tmp/sq2-rc-bin/simple run src/app/smf_run/main.spl /tmp/w15-arm-smf/h.smf` parsed the SMF header with **no** `Invalid SMF magic` error (confirming fix `244ab7e0df0`), then exited 1 only because `smf_image_exec` rejects non-x86_64 hosts: `the file is built for another machine or system (platform code 1); this loader runs x86_64 code of the host system only`.
- Status remains `VERIFICATION PENDING` until an admitted Stage-2 compiler with `smf-run` compiles and executes `h.smf` printing `hello native` and exiting 0.
