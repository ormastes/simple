# `SIMPLE_LINK_RECEIPT=1` never skips a `native-build` link

Status: VERIFICATION PENDING (2026-12-23 lane-c82), P3. Fixed in `src/compiler/80.driver/driver_build/native_link_receipt_v1.spl` by stripping `.simple-native-build-<pid>-<micros>.tmp` for the link key, receipt path, and cache-hit lookup, and staging the verified binary at the temporary path on hit; awaiting Stage-2 `native-build` verification. Found 2026-12-23 (linux_aarch64). The setting is opt-in: without it no receipt is read or written.
The relinked program is right, so the only loss is the time of the link.

## Reproducer

Run twice with a self-hosted compiler:

`SIMPLE_LIB=src SIMPLE_LINK_RECEIPT=1 <Stage 2> native-build --entry test/fixtures/repro/bugclose_c1/link_receipt_program.spl --backend llvm -o prog`

Expected: the second run prints `[link-receipt] hit: ...`. Observed: it links again, and `prog.simple-native-build-<pid>-<micros>.tmp.link-receipt`
files stay beside the output, each with a different key.

## Cause (from the source)

`native-build` links to a temporary name (`build_intermediate_policy.spl`) and renames the result. `native_link_receipt_v1.spl` gets that
temporary name as the output path. It puts the path in the key and stores the receipt at `<path>.link-receipt`, so both change with each build.

## Also seen

- The header of `native_link_receipt_v1.spl` says that unset means `shadow` and is the default. In the code unset turns receipts off.
- `<temporary name>.link-command.txt` files stay beside the output too, with receipts on or off. That is not part of the opt-in setting.
