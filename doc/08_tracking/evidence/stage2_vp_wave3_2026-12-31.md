# Stage-2 Verification Wave 3 Closure & Receipt Evidence (2026-12-31)

- **Host:** `linux_x86_64`
- **Admitted Stage-2 Pure-Simple Binary (`$S2_NEW`):**
  - `source_sha`: `698005a0623bef9a209d03f3b93d069602235216` (`Merge pull request #22662`)
  - `candidate_sha256`: `274129e19d94d1c5cb58a7800006ab23d4d95cfd9559837372dace212213da5c`
  - `stage2-provenance`: `pure-simple` (`authority=explicit-full-bootstrap-stage2-trust-root`, `admission_receipt_sha256=d4cf520a7fa5d718ead7d4fe2b1d658b6f96ee57db57b71518620f8f780db169`)
  - `stage2-sanity`: `PASS` (`0 tombstone reference(s)`, `7 of 7 form(s) compared, no name of a finished call is visible`, `exit=0`)

## Closed Bugs (3)

### 1. `one_line_return_before_else_refused_2026-12-24` (P3) — **CLOSED**
- **Exact fixture (`test/fixtures/repro/rel100_c21f/untyped_function_return_in_value_if.spl`):**
  - `$S2_NEW run`: stdout `x 1`, `RC=0` (34ms).
  - `$S2_NEW native-build --backend llvm --entry-closure`: built cleanly (`RC=0`), binary stdout `x 1`, `RC=0`.
- **Multi-form value-if probe (`if flag: return 11 else: return 22` + untyped `if flag: return 33 else: return 44`):**
  - Both `$S2_NEW run` and `$S2_NEW native-build --backend llvm`: stdout `p=11,22 u=33,44`, `RC=0`.
- **Unit specs:** `test/01_unit/compiler/parser/one_line_return_before_else_spec.spl` (6/6 PASS) and `test/01_unit/compiler/parser/return_multiline_literal_spec.spl` (9/9 PASS).

### 2. `llvm_function_operators_call_missing_runtime_2026-12-22` (P3) — **CLOSED**
- **Admitted Stage-2 LLVM binary symbol audit (`$S2_NEW`, built past `9f9e98768c9645ddfe2807054289f1fe5e93f158`):**
  - `strings "$S2_NEW" | grep -E '__simple_runtime_(compose|parallel|layer_connect)'` returned **0 matches** (zero undeclared `@__simple_runtime_*` symbols emitted; advisory hints lowered to no-op LLVM comments; unknown intrinsics fail closed with `codegen_error`; legitimate `@__simple_intrinsic_bounds_check` preserved).
- **Unit specs:** `test/01_unit/compiler/backend/llvm_function_operators_fail_closed_spec.spl` (6/6 PASS) and `test/01_unit/compiler/backend/llvm_aot_module_codegen_error_spec.spl` (PASS).

### 3. `native_untyped_return_fn_drops_tail_value_2026-09-13` (P3) — **CLOSED**
- **Admitted Stage-2 LLVM & interpreter differential probe (`untyped_tail_probe.spl`, covering Log 1 `mk_untyped()` array `.len()` and Log 2 `fn same(c: bool): if c: take() else: "y"` + `fn plain(a: i64): a + 1`):**
  - `$S2_NEW run`: `RUN_RC=0`, stdout:
    ```
    untyped val=[7] len=1
    typed   val=[7] len=1
    same_t=x same_f=y plain=5
    ```
  - `$S2_NEW native-build --backend llvm --entry-closure`: `BUILD_RC=0`, `NATIVE_RC=0`, stdout byte-for-byte identical (`UT_DIFF=IDENTICAL`).
- **Differential harness selftest:** `sh scripts/check/check-native-interp-differential.shs --seed <bootstrap_seed> --selftest` -> `PASS — 3 fixture(s) checked, 0 spec(s) compared (--selftest)`, `RC=0`.
- **Unit specs:** `test/01_unit/compiler/hir/untyped_tail_return_infer_spec.spl` (23/23 PASS), `test/01_unit/compiler/hir/undeclared_return_call_tail_spec.spl` (19/19 PASS), `test/01_unit/compiler/hir/statement_branches_not_joined_spec.spl` (19/19 PASS).

## Stage-2 Receipt Updates (Kept `verification_pending` Honestly)

### 4. `interpolation_struct_tuple_dict_print_labels_not_values_2026-12-26` (P2) — **HELD `verification_pending`**
- **Stage-2 native LLVM proof (`SIMPLE_NATIVE_TEXT_RC=3`, `M_PERTURB=165`):**
  - Built and executed struct, list-of-struct, tuple, dict, `Result::Ok(Pt)`, user enum payloads (`Tag::Hold(Pt)`, `Tag::Pair((2, "b"))`), and self-referential cyclic `Node` (`cyc.next = Some(cyc)`):
    ```
    s=Pt(x: 1, y: 2)
    l=[Pt(x: 3, y: 4)]
    t=(1, a)
    d={k: 5}
    r=Result::Ok(Pt(x: 7, y: 8))
    h=Tag::Hold(Pt(x: 9, y: 10))
    pr=Tag::Pair((2, b))
    cyc_has_ellipsis=true
    INTERP_PROBE_RC=0
    ```
- **Blocker update:** Removed satisfied `blk_w5f22_stage2_rebuild`; kept `blk_w5f22_seed_interp_parity` (`src/compiler_rust/compiler/src/value.rs` Rust seed parity, out of scope under Rust seed fade-out policy).

### 5. `change_to_a_temporary_is_lost_without_message_2026-12-26` (P2) — **HELD `verification_pending`**
- **Stage-2 check proof:** `SIMPLE_LIB=src SIMPLE_TYPECHECK_WARN=1 "$S2_NEW" check test/fixtures/repro/slice_search_faults/change_a_temporary.spl` emitted all 4 expected `[must-use SPL-USE-003]` warnings (`3 push + 1 add` with bind-to-var hint), `CHECK_RC=0`.
- **Blocker update:** Kept `verification_pending` strictly for the open language-owner ruling on call-result place assignment (`f()[0] = 5`).

### 6. `selfhosted_run_refuses_smf_it_compiled_2026-12-23` (P2) — **HELD `verification_pending`**
- **Stage-2 SMF compile+run check:** `$S2_NEW compile test/fixtures/repro/rel100_c21f_b/hello.spl -o build/s2_w3/hello.smf` succeeded (`RC=0`), and `$S2_NEW run build/s2_w3/hello.smf` passed SMF magic and arch/machine header validation completely (confirming PR `#22639` `smf_*_wire_u8()` eliminated both `Invalid SMF magic` and `unknown machine 241`).
- **Remaining blocker:** `$S2_NEW run build/s2_w3/hello.smf` exits 1 at `src/compiler/99.loader/loader/module_loader.spl:361` with `error: SMF load failed for build/s2_w3/hello.smf: SMF v1.2 requires native batch section loading` because `simple run <file.smf>` still routes to the Code-only v1.1 `module_loader.spl` instead of dispatching v1.2 object-image SMFs to `smf_image_exec`.
