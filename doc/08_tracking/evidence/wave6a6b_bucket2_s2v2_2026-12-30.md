# Wave 6A-6b Fresh Stage-2 (`S2_V2`) Bucket-2 Verification & Closure Evidence (2026-12-30)

- **Branch:** `work/close-bucket2-s2v2-wave6a6b-20261230`
- **Base commit (`origin/release/1.0.0`):** `0212907203` (`Merge pull request #22483 from ormastes/work/rel100-c6-todo1468-elision-only-20261230`)
- **Environment:** `linux-x86_64` (`systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src ...`, strictly sequential)
- **Stage Honesty:** `S2_V2` carries `stage2-provenance.receipt` (`pure-simple`) and `stage2-sanity.receipt` (`pass`, `checks_run=5`, bootstrap-0/1 llvm frontend smoke + receiver guard `pass`), with `stage2-compiler-tests` deferred (NOT admitted for Stage-3). Used strictly for `stage=stage2` native/run behavior.

## Verified Binary Provenance

### Fresh Stage-2 (`S2_V2`)
- **Binary:** `/home/yoon/dev/bootstrap-stage2-tip-v2/stage2/x86_64-unknown-linux-gnu/simple`
- **Binary SHA-256:** `e00513b80dd8029ad12a272fbe13a6461ab1ba6f5c636662993a97596d568dd8`
- **Source SHA:** `e16ed3bf7d77ccfb99ba746a26f041d244873ac6` (built strictly in `file -> obj` mode)
- **Version:** `Simple v1.0.2`
- **Receipts:**
  - `stage2-provenance.receipt`: `sha256=35179a6f8ca61cdff849d1e3a0c1af3d0a54610bc32a055077efd4da967e024a` (`pure-simple`)
  - `stage2-sanity.receipt`: `sha256=f90724d13f2a6f294255ada6e4081fe31dc1d3cc04f2e51d50a4ef3d454bdab5` (`pass`; `stage2-sanity.env` `sha256=dea92c83cb12a51fcfca963a3f44b810e406cb0ef247c7968401392c0b623c10` `checks_run=5`, bootstrap-0/1 llvm frontend smoke + `stage2-receiver.env` `bootstrap_stage2_struct_receiver=PASS`, `bootstrap_stage2_positional_stage3_route=PASS`)
  - `stage3/x86_64-unknown-linux-gnu/stage2-admitted/admission.env`: `sha256=fc7d31c88478bc4a8353a364156c1403a7d39ef9fbb581d37e788c27598c6f99` (`stage2-compiler-tests/x86_64-unknown-linux-gnu/deferred.env` deferred)

### Fresh Rust Seed (`SEED`, used for `seed_interp` unit spec receipts)
- **Binary:** `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-llvm-seed-bin/simple`
- **Binary SHA-256:** `473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`
- **Worktree under test:** `0212907203` (`origin/release/1.0.0`)

## Summary of All 7 Target Shards

| # | Bug ID | Severity | Before | After | Verdict Summary |
|---|---|---|---|---|---|
| 1 | `native_undeclared_return_call_tail_is_unit_2026-12-30` | P1 | `verification_pending` | `verification_pending` | Core tail-call inference + `W-UNIT-VALUE-USED` PASS on `S2_V2` (`e16ed3bf7d`); HELD honestly because post-`e16ed3bf7d` trait-method-tail fix (`0715dfeb7c` + `bb440b1e2f`, PR #22447) is not in `S2_V2` and `S1c` still reproduces `incompatible native trait object signature`. |
| 2 | `native_equality_of_option_result_struct_payload_2026-12-30` | P1 | `verification_pending` | `closed` | Zero post-`e16ed3bf7d` deltas; `S2_V2` native LLVM probe PASS (`RC=0`, 28 structural equality checks); `result_constructor_equality_lowering_spec.spl` 9/9 PASS and `struct_store_copies_lowering_spec.spl` 7/7 PASS on `linux-x86_64` seed. |
| 3 | `native_generic_field_arithmetic_behind_optional_to_int_2026-12-30` | P2 | `verification_pending` | `closed` | Zero post-`e16ed3bf7d` deltas; `S2_V2` native LLVM probe PASS (`RC=0`, exact byte-for-byte parity with `S2_V2 run`); `generic_field_optional_arithmetic_to_int_spec.spl` 8/8 PASS and `field_arithmetic_to_int_prevention_spec.spl` 3/3 PASS on `linux-x86_64` seed. |
| 4 | `private_function_replaces_missing_explicit_import_2026-12-30` | P1 | `verification_pending` | `verification_pending` | Cross-package private-fn refusal PASS on both `S2_V2 native-build --backend=llvm` and `S2_V2 run` (`unresolved name: missing_fn ... (undeclared import from ...)`). HELD honestly for the two open follow-ups in the bug record (rc.89 `std.spec.fail` root cause and public-fn / same-dir sibling fallback). |
| 5 | `native_struct_assignment_shares_value_2026-12-30` | P1 | `open` | `open` | Open 1 (`[q]` single-mention array literal copy) PASS natively on `S2_V2` (`lit_local=one:x`, `lit_class=two`, `RC=0`); `struct_store_copies_lowering_spec.spl` 7/7 PASS. Kept `open` honestly for Open 2 (JIT/baremetal). |
| 6 | `native_default_link_has_no_tls_functions_2026-12-30` | P2 | `open` | `verification_pending` | Default `S2_V2 native-build --backend=llvm` (no `--runtime-bundle`) auto-links `runtime_https_openssl_core.c` + OpenSSL for `tls.spl` and direct `rt_tls_client_*` (`libssl=true`, `RC=0`) while leaving `no_tls.spl` without OpenSSL (`libssl false`, `RC=0`). Moved to `verification_pending` awaiting macOS and FreeBSD link verification. |
| 7 | `stage2_run_large_program_segv_in_hir_2026-12-23` | P2 | `open` | `open` | `S2_V2 run src/app/check/main.spl <hi.spl>` lowered 109/454 modules in 180s at peak RSS `4603748 kB` (~4.39 GiB) with 0 signals (`rc=124` timeout). Kept `open` honestly: full 454-module run exceeds 180s bound and `blk_stage2_run_segv` still requires root-cause analysis of the original `12300caf` SIGSEGV. |

---

## Detailed Probe Records

### 1. `native_undeclared_return_call_tail_is_unit_2026-12-30` (P1, HELD `verification_pending`)

- **Post-`e16ed3bf7d` ancestry check:**
  - `git log --oneline e16ed3bf7d..HEAD -- "*native_undeclared_return_call_tail_is_unit_2026-12-30*" src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` returned commits `0715dfeb7c` and `bb440b1e2f` (PR #22447, `fix(hir): keep every method a trait names without a result Unit`), merged post-`e16ed3bf7d`.
- **Probe S1a (multi-module native LLVM build covering struct ctor, class ctor, same-module fn call, method call, `if/else`, `match`, imported fn call, imported struct ctor, and untyped `main`):**
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" native-build --backend=llvm --entry-closure --source build/wave6a6b_tmp/s1 --entry build/wave6a6b_tmp/s1/main.spl -o /tmp/wave6a6b_p15/s1_bin && /tmp/wave6a6b_p15/s1_bin`
  - Build: `phase=link state=succeeded`, 0 `W-UNIT-VALUE-USED` diagnostics.
  - Run stdout:
    `use_doc=9 d.b=9 rd.b=9 bx=13 wrap_i64=42 wrap_doc=3:5 trim=[hi] read_doc=9 if_t=10 if_f=20 match0=10 match1=20 imp_val=33 imp_doc=11:22 imp_ctor=4:8`
  - Run exit code: `0` (confirming untyped `fn main()` ending in `helper_i64()` stays `Unit` and does not exit 42).
- **Probe S1b (negative check for `W-UNIT-VALUE-USED` on an `if`-without-`else` unit function):**
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" compile --format=native --backend=llvm /tmp/wave6a6b_s1/unit_warn.spl -o /tmp/wave6a6b_s1/unit_warn_bin`
  - Build exit code: `0`
  - Diagnostic output:
    `[mir] .tmp.wave6a6b_s1.unit_warn: 12:25: [W-UNIT-VALUE-USED] an argument uses the value of mk_unit, but mk_unit returns nothing; write its return type (fn mk_unit(..) -> T) or do not use the value`
    `[typecheck-count] W-UNIT-VALUE-USED count=1 module=.tmp.wave6a6b_s1.unit_warn`
- **Probe S1c (trait-method-tail regression check on `S2_V2` at `e16ed3bf7d`):**
  - Program: `trait Sink: me put(x: i64)` with `impl Sink for Buf: me put(x: i64): self.add(x)` (`add` returns `bool`).
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" compile --format=native --backend=llvm /tmp/wave6a6b_p146/s1_trait.spl -o /tmp/wave6a6b_p146/s1_trait_bin`
  - Result: build failed (no binary produced) with:
    `MIR lowering error: incompatible native trait object signature: .tmp.wave6a6b_p146.s1_trait::Sink for .tmp.wave6a6b_p146.s1_trait::Buf: method put: return type expected=unit actual=bool`
  - Conclusion: `S2_V2` (`e16ed3bf7d`) proves core tail-call inference and `W-UNIT-VALUE-USED`, but lacks post-`e16ed3bf7d` PR #22447 (`0715dfeb7c` + `bb440b1e2f`). Shard held at `verification_pending` until a post-`bb440b1e2f` Stage-2 rebuild verifies `S1c` natively.

---

### 2. `native_equality_of_option_result_struct_payload_2026-12-30` (P1, CLOSED)

- **Post-`e16ed3bf7d` ancestry check:** Zero commits touched `src/compiler/50.mir/_MirLoweringExpr/element_equality_v1.spl` or the bug record in `e16ed3bf7d..HEAD`.
- **Probe S2 (`S2_V2` native LLVM compile & run — `crit_native_stage2`, `rcpt_wave6a6b_s2v2_native_eq_20261230`):**
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" compile --format=native --backend=llvm /tmp/wave6a6b_p15/s2.spl -o /tmp/wave6a6b_p15/s2_bin && /tmp/wave6a6b_p15/s2_bin`
  - Build: `phase=link state=succeeded` (`rebuilt 1`).
  - Native stdout (`S2_NATIVE_RC=0`):
    ```
    ok=true:false:false:true err=true:true:true:false:true
    opt_ok=true:true:false:false:false:true:false
    opt_err=true:true:false:true
    some=true:false:true arr=true:false dict=true:false:false
    ```
  - Covers 28 structural value equality checks across distinct heap allocations:
    - `Ok(Item)` / `Err(Item)` (`==` and `!=`, equal and unequal fields)
    - `Err("E1")` (`==` and `!=`, both operand orders)
    - `Result<Item, text>?` vs `Ok(Item)` and `Result<i64, text>?` vs `Err("E1")` (`==` and `!=`, both operand orders, matching, non-matching, and `None`/`nil`)
    - `Some(Item) == Some(Item)` and `!=` (equal and unequal fields)
    - `[Item] == [Item]` (equal and unequal elements)
    - `dict.get("k") == Some(Item)` (equal, unequal, and missing key)
- **Seed Unit Specs (`seed_interp`, `linux-x86_64`, `SEED` sha256 `473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`):**
  - Reproducer (`crit_lowering_spec`, `rcpt_wave6a6b_seed_result_eq_20261230`):
    `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_BIN="$SEED" "$SEED" test --mode=interpreter test/01_unit/compiler/mir/result_constructor_equality_lowering_spec.spl`
    `SPEC FILE VERDICT: test/01_unit/compiler/mir/result_constructor_equality_lowering_spec.spl outcome=OK declared>=9 executed=9 passed=9 failed=0 skipped=0 blocked=0 dropped=0`
    `Results: 9 total, 9 passed, 0 failed` (`RC=0`)
  - Prevention (`crit_prevention_spec`, `rcpt_wave6a6b_seed_struct_eq_prev_20261230`):
    `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_BIN="$SEED" "$SEED" test --mode=interpreter test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`
    `SPEC FILE VERDICT: test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl outcome=OK declared>=7 executed=7 passed=7 failed=0 skipped=0 blocked=0 dropped=0`
    `Results: 7 total, 7 passed, 0 failed` (`RC=0`)

---

### 3. `native_generic_field_arithmetic_behind_optional_to_int_2026-12-30` (P2, CLOSED)

- **Post-`e16ed3bf7d` ancestry check:** Zero commits touched `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl` or the bug record in `e16ed3bf7d..HEAD`.
- **Probe S3 (`S2_V2` native LLVM compile & run + interpreter parity — `crit_native_stage2`, `rcpt_wave6a6b_s2v2_gen_field_arith_20261230`):**
  - Native command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" compile --format=native --backend=llvm /tmp/wave6a6b_p15/s3.spl -o /tmp/wave6a6b_p15/s3_bin && /tmp/wave6a6b_p15/s3_bin`
  - Build: `phase=link state=succeeded` (`rebuilt 1`).
  - Native stdout (`S3_NATIVE_RC=0`):
    `i64=42:42:82:-41:420 f64=3:37 f32=3:37 opt_list=7:9 more=120:100:35:11:22:33`
  - Interpreter parity command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" run /tmp/wave6a6b_p15/s3.spl`
  - Interpreter stdout (`S3_INTERP_RC=0`):
    `i64=42:42:82:-41:420 f64=3:37 f32=3:37 opt_list=7:9 more=120:100:35:11:22:33`
  - Exact byte-for-byte match across `Box<i64>?`, `Box<f64>?`, `Box<f32>?`, `Box<i64?>?`, `Box<[i64]>?`, `Box<text>?`, `Pair<text, i64>?`, `Outer<Box<i64>>?`, `Wrap<i64>?`, and `CBox<i64>?` with `.to_int()`, `.to_i64()`, and `.to_f64()`.
- **Seed Unit Specs (`seed_interp`, `linux-x86_64`, `SEED` sha256 `473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`):**
  - Reproducer (`crit_repro_spec`, `rcpt_wave6a6b_seed_gen_field_repro_20261230`):
    `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_BIN="$SEED" "$SEED" test --mode=interpreter test/01_unit/compiler/50.mir/generic_field_optional_arithmetic_to_int_spec.spl`
    `SPEC FILE VERDICT: test/01_unit/compiler/50.mir/generic_field_optional_arithmetic_to_int_spec.spl outcome=OK declared>=7 executed=8 passed=8 failed=0 skipped=0 blocked=0 dropped=0`
    `Results: 8 total, 8 passed, 0 failed` (`RC=0`)
  - Prevention (`crit_prevention_spec`, `rcpt_wave6a6b_seed_gen_field_prev_20261230`):
    `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_BIN="$SEED" "$SEED" test --mode=interpreter test/01_unit/compiler/50.mir/field_arithmetic_to_int_prevention_spec.spl`
    `SPEC FILE VERDICT: test/01_unit/compiler/50.mir/field_arithmetic_to_int_prevention_spec.spl outcome=OK declared>=2 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0`
    `Results: 3 total, 3 passed, 0 failed` (`RC=0`)

---

### 4. `private_function_replaces_missing_explicit_import_2026-12-30` (P1, HELD `verification_pending`)

- **Cross-package `S2_V2` native-build probe (`S4c`):**
  - Modules: `pn/io/owner.spl` defines private `fn missing_fn(state: i64, reason: text) -> i64`; `pn/io/middle.spl` imports `run_owner` only; `pn/app/main.spl` writes `use pn.io.middle.{run_middle, missing_fn}` and calls `missing_fn("x")`.
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" native-build --backend=llvm --entry-closure --source build/wave6a6b_tmp2/s4 --entry build/wave6a6b_tmp2/s4/pn/app/main.spl -o /tmp/wave6a6b_p146/s4c_bin`
  - Result: build refused (`S4C_BIN_EXISTS=no`), diagnostic:
    `HIR lowering error in .../pn/app/main.spl: unresolved name: missing_fn at .../pn/app/main.spl:5:5 (undeclared import from build.wave6a6b_tmp2.s4.pn.io.middle.missing_fn)`
    Zero occurrences of `requires argument(s) reason`.
- **Cross-package `S2_V2` `run` probe (`S4e`):**
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" run build/wave6a6b_s4run/pn/app/main.spl`
  - Result: `S4E_RUN_RC=1`, diagnostic:
    `HIR lowering error in build/wave6a6b_s4run/pn/app/main.spl: unresolved name: missing_fn at build/wave6a6b_s4run/pn/app/main.spl:5:5 (undeclared import from build.wave6a6b_s4run.pn.io.middle.missing_fn)`
    Zero occurrences of `requires argument(s) reason`.
- **Same-directory sibling observation (`S4a`/`S4b`):**
  - When `priv_owner.spl`, `middle.spl`, and `main.spl` live in the same directory (`build/wave6a6b_tmp/s4/`), `S2_V2` still fails with `RC=1` and emits both `function 'missing_fn' requires argument(s) reason, but 1 were provided` and `[E-HIR-IMPORT-NAME-004] build.wave6a6b_tmp.s4.middle.missing_fn does not exist; missing_fn is taken from build.wave6a6b_tmp.s4.priv_owner`.
- **Honest Hold Decision:** Held at `verification_pending` because `doc/08_tracking/bug/private_function_replaces_missing_explicit_import_2026-12-30.md` and `.sdn` log line 0 explicitly list two unresolved open follow-ups: (1) why rc.89 did not find `fail` in `std.spec`, and (2) replacement by a public function (plus same-directory sibling binding noted above).

---

### 5. `native_struct_assignment_shares_value_2026-12-30` (P1, KEPT `open`)

- **Probe S5 (`S2_V2` native LLVM compile & run — Open 1 `[q]` verification):**
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" compile --format=native --backend=llvm /tmp/wave6a6b_p15/s5.spl -o /tmp/wave6a6b_p15/s5_bin && /tmp/wave6a6b_p15/s5_bin`
  - Build: `phase=link state=succeeded` (`rebuilt 1`).
  - Native stdout (`S5_NATIVE_RC=0`):
    `assign_var=one:x assign_field=x bind_element=one assign_element=one push_local=one lit_local=one:x lit_dup=one:one lit_class=two`
  - Confirms Open 1 (`lit_local=one:x`, vs pre-fix `lit_local=two:z`): single-mention `[q]` copies the value struct and its nested struct so mutating `xs[0]` does not mutate `q`, while class instances stay shared by reference (`lit_class=two`).
  - Also verified `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`: `7/7 PASS (RC=0)` on `linux-x86_64` seed interpreter.
- **Honest Status:** Kept `open` for Open 2 (JIT, baremetal, and wasm where `m6_value_ownership_enabled_v1` is off).

---

### 6. `native_default_link_has_no_tls_functions_2026-12-30` (P2, `open` -> `verification_pending`)

All three builds invoked `$S2_V2 native-build --backend=llvm` with NO `--runtime-bundle` flag (default link):

- **Probe S6a (fixture `test/fixtures/compiler/native_default_runtime_functions/tls.spl`):**
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" native-build --backend=llvm --entry-closure --entry test/fixtures/compiler/native_default_runtime_functions/tls.spl -o /tmp/wave6a6b_p146/s6_tls_bin && /tmp/wave6a6b_p146/s6_tls_bin`
  - Build: `phase=link state=succeeded` (auto-compiled `runtime_https_openssl_core.c` and linked `-lssl -lcrypto`).
  - Run stdout (`S6A_RUN_RC=0`): `trust file refused true stub false libssl true`
- **Probe S6b (negative control `test/fixtures/compiler/native_default_runtime_functions/no_tls.spl`):**
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" native-build --backend=llvm --entry-closure --entry test/fixtures/compiler/native_default_runtime_functions/no_tls.spl -o /tmp/wave6a6b_p146/s6_notls_bin && /tmp/wave6a6b_p146/s6_notls_bin`
  - Build: `phase=link state=succeeded`.
  - Run stdout (`S6B_RUN_RC=0`): `libssl false`
- **Probe S6c (direct `rt_tls_client_*` externs: `rt_tls_client_connect_address_with_sni_timeout`, `rt_tls_client_write_timeout`, `rt_tls_client_close`):**
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_LIB=src "$S2_V2" native-build --backend=llvm --entry-closure --source build/wave6a6b_tmp2/s6 --entry build/wave6a6b_tmp2/s6/tls_client_probe.spl -o /tmp/wave6a6b_p146/s6_client_bin && /tmp/wave6a6b_p146/s6_client_bin`
  - Build: `phase=link state=succeeded`.
  - Run stdout (`S6C_RUN_RC=0`): `conn_neg=true wr_neg=true cl=false libssl=true`
- **Honest Status:** Transitioned `open` -> `verification_pending`. Linux `linux-x86_64` default TLS link and non-TLS isolation are proven on `S2_V2`; macOS (including provider manifest check) and FreeBSD native link proofs (plus negative no-`libssl-dev` error check) remain required before closure.

---

### 7. `stage2_run_large_program_segv_in_hir_2026-12-23` (P2, KEPT `open`)

- **Probe S7 (`S2_V2 run src/app/check/main.spl <hi.spl>` under `/usr/bin/time -v` + `MemoryMax=5G` + `timeout 180`):**
  - Input: `/tmp/wave6a6b_p47/hi.spl` (`fn main(): print("hi")`).
  - Command: `systemd-run --user --scope -p MemoryMax=5G -- /usr/bin/time -v timeout 180 env SIMPLE_LIB=src "$S2_V2" run src/app/check/main.spl /tmp/wave6a6b_p47/hi.spl`
  - Result:
    - Exit status: `124` (timeout at `3:00.18` wall, `175.69s` user, `4.52s` sys)
    - Signals delivered: `0` (no SIGSEGV)
    - Maximum resident set size: `4603748 kB` (~4.39 GiB, under 5G cgroup ceiling)
    - Last completed HIR module: `done=109 total=454 remaining=345 succeeded=109` (`elapsed_ms=177368`, `compiler.frontend.core._ParserPrimary.unit_literal_check`, entering `compiler.frontend.desugar.placeholder_lambda`)
- **Honest Status:** Kept `open`. No signal occurred during 180s (109/454 modules lowered), but full 454-module completion exceeds the 180s bound and active blocker `blk_stage2_run_segv` still requires finding the root cause of the original `12300caf` SIGSEGV.

All temporary probe files and compiled binaries under `/tmp` and `build/wave6a6b_*` were removed immediately after execution.
