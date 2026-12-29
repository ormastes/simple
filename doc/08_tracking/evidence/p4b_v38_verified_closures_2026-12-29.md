# Fresh P4b (`0cab0412...`) Verification & Closure Evidence — Batch V38 (2026-12-29)

- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Compiler under test (`P4b`):** `/home/yoon/dev/wt-rel100-bootstrap/build/phased-selfhost-p4-final/p4-from-p3b/bin/simple` (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, `54,234,432` bytes, built in canonical `--compile-mode=file` without `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0` from `903f4d0145`)
- **Rust Seed (`--features llvm`):** `/tmp/seed_verify_target/bootstrap/simple` (`sha256=b98193d7bddbb3a1f789f33fb84ad66a84993aef6e1d8039a38a49ba3d811916`)

## 1. Closed Bug (1 P2)

### `native_optional_tuple_or_result_list_prints_placeholder_2026-12-26` (P2, `common`, `reviewed`)
- **Unit & MIR/LLVM IR Spec (`reproducer`):** `test/01_unit/compiler/50.mir/optional_tuple_result_nested_list_render_spec.spl` -> **8/8 PASS** (`rc=0`).
- **P4b Native Replay (`prevention` / `ac_p4_native_replay`):**
  - Compiled `[(i64, text)?]` (`[(1, "z"), None]`) and `[Result<i64, text>?]` (`[Ok(3), None, Err("bad")]`) via fresh `P4b` (`--target x86_64-unknown-linux-gnu --backend llvm --runtime-bundle core-c-bootstrap --entry-closure --threads 1`): `build_rc=0`, `run_rc=0`.
  - Exact stdout:
    ```
    [(1, z), Option::None]
    [Result::Ok(3), Option::None, Result::Err(bad)]
    ```
  - Also verified explicit `Some(...)` wrapped forms (`[Some((1, "z")), None]` -> `[Option::Some((1, z)), Option::None]`; `[Some(Ok(3)), None, Some(Err("bad"))]` -> `[Option::Some(Result::Ok(3)), Option::None, Option::Some(Result::Err(bad))]`, `rc=0`).
  - Prevention spec: `test/01_unit/compiler/mir/optional_list_text_native_spec.spl`.

## 2. Fresh P4b Stage-4 `linux_x86_64` PASS Receipts Recorded (Honestly Kept `verification_pending` on Non-Linux/QEMU Cells)

### `build11_stage3_compile_context_corruption_2026-08-14` (P1, `multi_platform`)
- `test/02_integration/compiler/stage3_context_tuple_return_native_probe.spl` compiled & executed via fresh `P4b` (`stage4`, `llvm`, `linux_x86_64`): `build_rc=0`, `run_rc=0`, `stage3_context_tuple_return_direct_count=1 stage3_context_tuple_return_getter_count=1 stage3_context_tuple_return_status=pass`.
- `test/02_integration/compiler/stage3_context_tuple_return_adjacent_native_probe.spl` compiled & executed via fresh `P4b` (`stage4`, `llvm`, `linux_x86_64`): `build_rc=0`, `run_rc=0`, `stage3_context_tuple_return_adjacent_status=pass`.
- Honestly kept `verification_pending` pending remaining off-Linux (`Windows`, `macOS`) cells.

### `native_tuple_spill_clobber_across_call_2026-07-19` (P2, `configuration_specific`)
- `test/fixtures/compiler/native_tuple_spill_across_call.spl` compiled & executed via fresh `P4b` (`stage4`, `llvm`, `linux_x86_64`): `build_rc=0`, `run_rc=0`, `TUPLE_SPILL_PASS 17,37,true|91,99,false`.
- `test/fixtures/compiler/native_tuple_spill_across_call.spl` compiled & executed via fresh `P4b` (`stage4`, `cranelift`, `--runtime-bundle core-c-bootstrap`, `linux_x86_64`): `build_rc=0`, `run_rc=0`, `TUPLE_SPILL_PASS 17,37,true|91,99,false`.
- Honestly kept `verification_pending` on `blk_simpleos_x86_64_qemu` (no `qemu-system-x86_64`/OVMF installed on this host).
