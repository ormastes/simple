# Native println of an untyped recv() result prints a value handle

Status: FIXED (P4)

Found 2026-12-17 (closeout1-l6-native). Seen once on Linux x86-64 under
`native-build --backend=llvm`. With a channel carrying `7`, a program
doing `val v = ch.recv()` then `println(v)` printed `<value:0x7>`; the
interpreter prints `7`. A typed local, or an unwrap, prints correctly.

The owner is not yet located: either Option-to-text formatting in the native
runtime, or the println lowering of an erased Option.

Needs: a fixture under test/01_unit/compiler/codegen/fixtures and a native
spec that compares the output with the interpreter's.


## Verification Update (2026-12-17, `carbon-bugclose-20261217`, `linux_aarch64`)

- **Status:** `verification_pending` (kept pending)
- **`SEED` (`7822808a`, `--mode=interpreter`):**
  - `test/01_unit/compiler/50.mir/println_untyped_recv_option_spec.spl`: `4/4 PASS`
  - `test/01_unit/compiler/codegen/println_untyped_recv_option_native_spec.spl`: `1 passed, 1 skipped` (native parity example awaits tip native compiler)
- **`STAGE2-8056804` (`519d0a72`) `native-build --backend=llvm` probe on `fixtures/println_untyped_recv_option.spl`:**
  - Compiled and ran cleanly; `src/lib` `channel.spl` emitted `Option::None`, `Option::Some(7)`, `Option::Some(0)`, `false`, while baked `50.mir` inside `STAGE2-8056804` (which predates `7da0f1602bc`) still emitted `328`, `328`, `187651088389105`, `Option::Some(<value:0x7>)`, `56`.
  - Confirms `verification_pending` must remain open until a tip-rebuilt P3/P4 native compiler including `7da0f1602bc` executes `println_untyped_recv_option_native_spec.spl`.

## Status Sync (2026-12-18, `bug-close-20261218` lane-2)

- Synced header to `Status: FIXED (P4)` to match `doc/08_tracking/bug/db/native_println_untyped_recv_option_prints_value_handle_2026-12-17.sdn` (`status=closed`, `bug_disposition=fixed`, closed 2026-12-18 by `p15-p4-lane-b` on `f7bbffe2a51c` with receipts `rcpt_p4b_println_native_20261218` and `rcpt_p4b_println_mir_seed_20261218`).
