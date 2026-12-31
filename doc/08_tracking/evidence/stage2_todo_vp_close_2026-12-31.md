# Lane 16 — Admitted Pure-Simple Stage-2 TODO Verification & Closure Evidence (`2026-12-31`)

- **Branch:** `work/rel100-stage2-todo-vp-close` (base: `origin/release/1.0.0` @ `61ff35bc0f`)
- **Host:** `linux_x86_64` (`x86_64-unknown-linux-gnu`)
- **Admitted Pure-Simple Stage-2 Compiler (`$S2`):** `/home/yoon/dev/wt-rel100-bug-drain/build/stage2_out/stage2/x86_64-unknown-linux-gnu/simple`
  - **`S2_SOURCE_SHA`:** `450cc20116537d07f5683d6488f7f8ab20a372ca`
  - **`S2_SHA256`:** `0ba51e2803ca0d654b31082a58c9676cb98aa53b1ef736ba6bec8502e89ec783` (verified live via `sha256sum`)
  - **`PROVENANCE`:** `pure-simple` (`stage2-provenance.receipt` SHA-256 `e5fac86a6d10740d771e3e3fb4d6ba57b2680f2f968e97a32860aca656b6cd50`, `authority=explicit-full-bootstrap-stage2-trust-root`)
  - **`SANITY`:** `pass` (`stage2-sanity.receipt` SHA-256 `734e842204dfed5c712e6d65b786eb5cd4d1f1bdb676be28e11045df666c037c`, `admission_identity=2890873f630c83d68a1293247e56ba73f787cb0b15cb58f6c359dc28d1f7a3ad`)
  - **K1 Backends Available:** LLVM (`--backend llvm`) AND Cranelift (`--backend cranelift`, `kernel_llvm_cranelift`)
- **Authority Rust Bootstrap Seed (`$SEED`, test harness host only):** `/home/yoon/dev/wt-rel100-bug-drain/build/seed_target/bootstrap/simple`
  - **`SEED_SHA256`:** `f5c6e1a64c451055a148867f505c8d9f1b528d9b01f8c3822ca9d476e9f90cc1` (verified live via `sha256sum`)
- **Fix Ancestry Verified on `S2_SOURCE_SHA` (`450cc20116537d07f5683d6488f7f8ab20a372ca`):**
  - `git merge-base --is-ancestor 169b28d334b41 450cc20116537d07f5683d6488f7f8ab20a372ca` -> **YES** (PR #22460, TLS default runtime functions, `#1610`)
  - `git merge-base --is-ancestor 2024e816fb859 450cc20116537d07f5683d6488f7f8ab20a372ca` -> **YES** (PR #22546, Cranelift `native_crossmodule_result_u8`, `#751`)
  - `git merge-base --is-ancestor 761c186644 450cc20116537d07f5683d6488f7f8ab20a372ca` -> **YES** (Wave 5F-50, guarded tuple OR pattern bindings, `#1450`)

---

## Summary

- **5 `verification_pending` TODOs genuinely verified PASS on admitted Stage-2 `$S2` and CLOSED in `todo_db.sdn` (`completed`, Tracking v2 §9 compliant, 0 `fail` receipts):**
  - **`#1271` (P2)** — bounded focused entry default, `--whole-source` explicit opt-in, and conflict refusal across both `native-build` and `compile` branches on `$S2`
  - **`#1373` (P2)** — hosted LLVM `hosted_simple_core_typed_closure/main.spl` passes both default (`core-c-bootstrap`) and `--runtime-bundle simple-core` (exit `42`, zero `rt_pool` references) on `$S2` + prevention spec `4/4 PASS`
  - **`#1450` (P2)** — tuple OR payload + guarded tuple OR bindings verified on BOTH `$S2 native-build --backend llvm` and `$S2 run` (`ALL_1450_PASS`, exit `0`)
  - **`#1584` (P2)** — `Result<char, text>` char payload decode verified on `$S2 native-build --backend llvm` (`Ok('A')`/`Ok('a')`/`Ok('Z')`/`Err("bad")`/`b04_char`) + `result_char_unwrap_repro_spec.spl` `1/1 PASS` + `result_char_unwrap_prevention_spec.spl` `1/1 PASS` with `SIMPLE_NATIVE_COMPILER="$S2"`
  - **`#1610` (P2)** — `default_runtime_functions_native_spec.spl` with `SIMPLE_NATIVE_COMPILER="$S2"`: `10 executed, 10 passed, 0 failed, 0 skipped` (`115718ms`, exit `0`)
- **1 P1 migrated bug-shard item verified PASS on admitted Stage-2 `$S2` (left untouched in `todo_db.sdn` where `25fd71de14` already marked it `closed`/`superseded` -> coordinator may close the bug shard directly from this evidence):**
  - **`#751` -> `doc/08_tracking/bug/db/todo751_qualify_full_native_crossmodule_result_u8_2026-12-31.sdn`** — `native_crossmodule_result_u8` PASS on BOTH Stage-2 LLVM (`result-u8-ok`, exit `0`) and Stage-2 Cranelift (`result-u8-ok`, exit `0`, 2 workers) + `negative_float_literal_parser_utils_spec.spl` `7/7 PASS`.
- **5 `verification_pending` TODOs empirically probed on `$S2` and honestly HELD at `verification_pending` in `todo_db.sdn`:**
  - **`#1428` (P3)** — Stage-2 C1 native-link refusal (`rc=1`) and `$S2 run` refusal (`rc=1`) PASS (progress receipt recorded); honestly held for C3 SimpleOS baseline (`220` `rt_*` + `33` `lib__*` rows) and Stage-4 promotion.
  - **`#1507` (P3)** — Stage-2 `e1` (`n=30000` mut-param fill + alias preservation `b=[1, 2, 3] c=[1, 2, 3, 5]`) functional PASS (`ALL_1507_PASS`, `rc=0`), wall `15.00s`, Max RSS `6,311,428 kB` (`6.02 GiB`); honestly held because `xfer_plan`/callsite slot perf & RSS recovery target (`7.5-8.9s` / `1.84-1.93 GB`) is not yet met.
  - **`#731` (P1)** — `--emit-entry-object` failed (`rc=1`, `error: entry-object-original-receipt-changed`) on all 4 fresh-cache rows (LLVM rel/abs, Cranelift rel/abs); no `.o` emitted.
  - **`#1468` (P1)** — `$S2 run` measured `scalar_loop_32000.spl` `240,752 KiB` (`1.59s`) vs `call_32000.spl` `4,674,156 KiB` (`10.91s`) = **`141,868 B/call` (`~138.5 KB/call`)** against the `<= 2 KB/call` target.
  - **`#1352` (P2)** — cold two-owner Stage-2 Cranelift build of `src/app/mcp/main.spl` (`963` modules) reached `640/963` MIR + `16/963` Cranelift objects with zero worker exit-1 errors before hitting 240s timeout (`rc=124`).
- **2 additional Stage-2 candidates checked and held (untouched where already superseded or slim-core gated):**
  - **`#1216`** (already `closed`/`superseded` -> `todo1216_run_library_unit_partition_sources_v1_2026-12-31.sdn` by `25fd71de14`) — `sh scripts/check/check-library-activation-memory.shs` with `$S2` `admission.env` failed admission replay (`rc=1`: `stage2-sanity-error: frontend-status role=p2_add failure=bounded-session-contract`).
  - **`#1259` (P2)** — slim-core `$S2` lacks optional `test` subcommand (`CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`).
- **All remaining `verification_pending` TODOs** (`#1294`, `#1297`, `#1307`, `#1418`, `#1521`, `#1532`, `#1534`, `#1398`, `#1223`, `#716`, `#581`, `#583`, `#588`, `#662`, `#444`, `#1267`, `#1363`, and all Stage-3/Stage-4/Windows/macOS/FreeBSD/ARM64/QEMU/display/hardware items) were audited and honestly retained at `verification_pending`.

---

## 1. Detailed Verification Receipts — Closed TODOs (5)

### 1.1 TODO `#1610` (`default_runtime_functions_native_spec.spl` on admitted Stage-2 `$S2`)
- **Command:**
  ```bash
  SIMPLE_NATIVE_COMPILER="$S2" SIMPLE_LIB=src "$SEED" test test/02_integration/compiler/backend/default_runtime_functions_native_spec.spl --mode=interpreter
  ```
- **Exit Code:** `0`
- **Verdict Output:**
  ```text
  Files: 1
  Passed: 10
  Failed: 0
  Results: 10 total, 10 passed, 0 failed
  Duration: 115718ms
  PASS test/02_integration/compiler/backend/default_runtime_functions_native_spec.spl
  SPEC FILE VERDICT: test/02_integration/compiler/backend/default_runtime_functions_native_spec.spl outcome=OK declared>=10 executed=10 passed=10 failed=0 skipped=0 blocked=0 dropped=0
  ```
- **Closure Basis:** `S2_SOURCE_SHA` (`450cc20116537d07f5683d6488f7f8ab20a372ca`) descends from PR #22460 (`169b28d334b41`); all 10 native TLS default-runtime cases executed with 0 skipped and 0 failed. Satisfies `crit_1610_native_tls_spec` and clears `blk_1610_selfhosted_with_22396`.

### 1.2 TODO `#1584` (`Result<char, text>` char payload decode on Stage-2 LLVM native)
- **Commands & Results:**
  1. Direct Stage-2 LLVM native probe (`build/s2_todo_probes/probe_1584.spl`, testing `Ok('A')`, `Ok('a')`, `Ok('Z')`, `Err("bad")`, `.unwrap()`, `==`/`!=`, `match Ok(ch)`, and `b04_char` `Ok(65 as char)`):
     ```bash
     SIMPLE_LIB=src SIMPLE_BINARY="$S2" SIMPLE_NATIVE_COMPILER="$S2" \
       "$S2" native-build --backend llvm --source build/s2_todo_probes \
       --entry build/s2_todo_probes/probe_1584.spl -o build/s2_todo_probes/probe_1584.bin
     ./build/s2_todo_probes/probe_1584.bin
     ```
     - **Build Exit Code:** `0` (`[native-build] Artifact published: build/s2_todo_probes/probe_1584.bin`)
     - **Run Exit Code:** `0`
     - **Stdout:**
       ```text
       plain=A
       char=A,a,Z
       cmp=true,true,false,true
       match_ok=A eq=true
       match_a=a eq=true
       match_Z=Z eq=true
       match_err=bad
       b04=65,65,A
       ```
  2. Reproducer spec with `SIMPLE_NATIVE_COMPILER="$S2"`:
     ```bash
     SIMPLE_NATIVE_COMPILER="$S2" SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/50.mir/result_char_unwrap_repro_spec.spl --mode=interpreter
     ```
     - **Exit Code:** `0` (`executed=1 passed=1 failed=0 skipped=0`)
  3. Prevention spec with `SIMPLE_NATIVE_COMPILER="$S2"`:
     ```bash
     SIMPLE_NATIVE_COMPILER="$S2" SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/50.mir/result_char_unwrap_prevention_spec.spl --mode=interpreter
     ```
     - **Exit Code:** `0` (`executed=1 passed=1 failed=0 skipped=0`)
- **Closure Basis:** Satisfies `crit_native_reproducer` on admitted Stage-2 LLVM (`stage=stage2, execution=native, backend=llvm`) and clears `blk_1584_stage2_llvm_replay`.

### 1.3 TODO `#1450` (Tuple OR payload + guarded tuple OR bindings on Stage-2 LLVM & `$S2 run`)
- **Commands & Results:**
  Probe `build/s2_todo_probes/probe_1450.spl` exercising `PayloadSide.Factor`/`Many` (`tuple_or_payload_runtime_spec.spl`), `(1, 2) | (3, 4)` literal tuple OR, `unify2_repro` guarded tuple OR, `combine` multi-binding disjoint guarded tuple OR, and `pick_big` overlapping guarded tuple OR (`guarded_tuple_or_pattern_bindings_spec.spl`):
  1. Stage-2 LLVM native build & run:
     ```bash
     SIMPLE_LIB=src SIMPLE_BINARY="$S2" SIMPLE_NATIVE_COMPILER="$S2" \
       "$S2" native-build --backend llvm --source build/s2_todo_probes \
       --entry build/s2_todo_probes/probe_1450.spl -o build/s2_todo_probes/probe_1450.bin
     ./build/s2_todo_probes/probe_1450.bin
     ```
     - **Build Exit Code:** `0`; **Native Run Exit Code:** `0`
  2. Stage-2 interpreter run:
     ```bash
     SIMPLE_LIB=src "$S2" run build/s2_todo_probes/probe_1450.spl
     ```
     - **Run Exit Code:** `0`
  - **Identical Stdout (both native LLVM and `$S2 run`):**
    ```text
    score=21,22,-1 lit=100,100,0
    unify2=true,true,false,false
    combine=408,408,0 pick_big=9,7,0
    ALL_1450_PASS
    ```
- **Closure Basis:** Satisfies Stage-2 native + interpreter replay alongside prior passing seed specs (`tuple_or_binding_spec.spl` 2/2, `tuple_or_payload_runtime_spec.spl` 3/3, `guarded_tuple_or_pattern_bindings_spec.spl` 4/4) and clears `blk_1450_stage2_native_replay`.

### 1.4 TODO `#1373` (Hosted LLVM `simple-core` typed capturing nullary closure on Stage-2 `$S2`)
- **Commands & Results:**
  1. Default (`core-c-bootstrap`) build & run:
     ```bash
     SIMPLE_LIB=src SIMPLE_BINARY="$S2" SIMPLE_NATIVE_COMPILER="$S2" \
       "$S2" native-build --backend llvm \
       --source test/02_integration/compiler/hosted_simple_core_typed_closure \
       --entry test/02_integration/compiler/hosted_simple_core_typed_closure/main.spl \
       -o build/s2_todo_probes/probe_1373_default.bin
     ./build/s2_todo_probes/probe_1373_default.bin
     ```
     - **Build Exit Code:** `0`; **Run Exit Code:** `42`
  2. Pure `simple-core` build, run & symbol check:
     ```bash
     SIMPLE_LIB=src SIMPLE_BINARY="$S2" SIMPLE_NATIVE_COMPILER="$S2" \
       "$S2" native-build --backend llvm --runtime-bundle simple-core \
       --source test/02_integration/compiler/hosted_simple_core_typed_closure \
       --entry test/02_integration/compiler/hosted_simple_core_typed_closure/main.spl \
       -o build/s2_todo_probes/probe_1373_simple_core.bin
     ./build/s2_todo_probes/probe_1373_simple_core.bin
     nm -u build/s2_todo_probes/probe_1373_simple_core.bin | grep -i rt_pool || echo NO_RT_POOL_UNDEF
     nm build/s2_todo_probes/probe_1373_simple_core.bin | grep -i rt_pool || echo NO_RT_POOL_SYM
     ```
     - **Build Exit Code:** `0`; **Run Exit Code:** `42`; **Symbols:** `NO_RT_POOL_UNDEF`, `NO_RT_POOL_SYM` (zero C pool dependency)
  3. Prevention spec re-verified on `$SEED`:
     ```bash
     SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/50.mir/typed_nullary_closure_pool_abi_prevention_spec.spl --mode=interpreter
     ```
     - **Exit Code:** `0` (`declared>=4 executed=4 passed=4 failed=0 skipped=0`)
- **Closure Basis:** Satisfies `crit_nullary_closure_stage2_simple_core` on admitted Stage-2 `$S2` (`stage2-provenance: pure-simple`, `stage2-sanity: pass`) alongside `crit_nullary_closure_seed_specs`, clearing `blk_1373_stage2_matrix_and_smoke`.

### 1.5 TODO `#1271` (Bounded focused entry default & explicit `--whole-source` opt-in on Stage-2 `$S2`)
- **Commands & Results:**
  1. `native-build --whole-source --entry-closure` conflict:
     - **Exit Code:** `1`; stderr: `--entry-closure conflicts with --whole-source`
  2. `native-build --whole-source --emit-object` conflict:
     - **Exit Code:** `1`; stderr: `--whole-source is incompatible with focused object and library outputs`
  3. `native-build` default focused entry (`p1271_b/main.spl` with broken sibling `p1271_b/unrelated_bad.spl`):
     - **Build Exit Code:** `0` (`[parse-closure] parent_walks=1 selected=1`); **Run Exit Code:** `0`, stdout: `focused_ok`
  4. `native-build --whole-source` explicit opt-in (`p1271/main.spl`):
     - **Build Exit Code:** `0` (bypasses focused worker pool); **Run Exit Code:** `0`, stdout: `p1271_ok`
  5. `compile --native --whole-source --entry-closure` conflict:
     - **Exit Code:** `1`; stderr: `Error: --entry-closure and --whole-source cannot be combined`
  6. `compile --native` default focused entry (`p1271_b/main.spl`):
     - **Build Exit Code:** `0`; **Run Exit Code:** `0`, stdout: `focused_ok`
- **Closure Basis:** Satisfies `s1_w2_l2c_1271_rebuilt_native` across both `native-build` and `compile` branches alongside `s1_w2_l2c_1271_unit_limits` (`native_build_closure_limits_spec.spl` 3/3 + `native_build_whole_source_routing_spec.spl` 2/2); historic 2026-12-18 `rcpt_l2c_1271_rc74_fail_20261218` marked `stale`; clears `blk_1271_rebuilt_native_whole_source`.

---

## 2. Ready-to-Close Stage-2 PASS Evidence for Coordinator Bug Shard (`#751`)

Commit `25fd71de14` superseded TODO `#751` in `todo_db.sdn` into `doc/08_tracking/bug/db/todo751_qualify_full_native_crossmodule_result_u8_2026-12-31.sdn`. Because bug shards are owned by the coordinator lane, Lane 16 did not touch `doc/08_tracking/bug/**`, and records the full Stage-2 LLVM + Cranelift PASS evidence here for direct closure:

1. **Stage-2 LLVM (`$S2 native-build --backend llvm` on `test/fixtures/native_crossmodule_result_u8/main.spl`):**
   - **Build Exit Code:** `0` (`5` objects linked); **Binary SHA-256:** `6c6669fca6d921bc22bfd0ae90b83ec0b7d89eb98c5f58a680826816d6378b34`
   - **Run Exit Code:** `0`; **Stdout:** `result-u8-ok`
2. **Stage-2 Cranelift (`$S2 native-build --backend cranelift` on `test/fixtures/native_crossmodule_result_u8/main.spl`):**
   - **Build Exit Code:** `0` (all non-facade modules compiled via `[NATIVE] codegen-module: ... (backend=cranelift)` across 2 workers `owner=0/6`, `owner=1/6`, `sealed_failed=0`; `5` objects linked)
   - **Binary SHA-256:** `4dbaf82e01f3ebdd351ef87cdd405797edcf1e5b12f7660ed303a1b71e4d462a`
   - **Run Exit Code:** `0`; **Stdout:** `result-u8-ok`
3. **Binary64 float parser spec (`$SEED`):**
   - `test/01_unit/compiler/frontend/negative_float_literal_parser_utils_spec.spl`: `declared>=7 executed=7 passed=7 failed=0 skipped=0` (`293ms`, exit `0`).

---

## 3. Honestly Held Stage-2 Probes (Kept `verification_pending`)

| TODO | Prio | Live `$S2` Probe Result | Honest Hold Reason |
|------|------|-------------------------|--------------------|
| `#1428` | P3 | `$S2 native-build --backend llvm` on `bogus_extern.spl`: `rc=1` (`error: LLVM native linking failed: unimplemented extern function(s)` — zero silent weak return-0 stub). `$S2 run` on `bogus_extern.spl`: `rc=1` (`unbound extern function: rt_nonexistent_bogus_1428_probe`). | C1 hosted Stage-2 refusal passes (receipt recorded), but C3 SimpleOS still retains `220` rows in `config/simpleos_fabricated_rt_baseline.sdn` + `33` rows in `config/simpleos_fabricated_lib_baseline.sdn` and Stage-4 promotion remains pending (`blk_1428_c3_simpleos_stage4_redeploy`). |
| `#1507` | P3 | `$S2 run build/s2_todo_probes/probe_1507_alias.spl` (`n=30000` mut-param fill + alias check): `rc=0`, stdout `alias: b=[1, 2, 3] c=[1, 2, 3, 5]`, `e1_len=30000 first=0 last=29999`, `ALL_1507_PASS`. Wall `15.00s` (`13.50s` user / `1.51s` sys), Max RSS `6,311,428 kB` (`6.02 GiB`). | Functional value semantics & `n=30000` fill pass, but wall (`15.00s`) and RSS (`6.02 GiB`) do not meet `#1507`'s perf recovery target (`7.5-8.9s` / `1.84-1.93 GB`) over `xfer_plan`/callsite slot bookkeeping (`blk_1507_stage2_e1_perf_profile`). |
| `#731` | P1 | `$S2 native-build --emit-entry-object` on fresh caches across all 4 rows (`llvm` rel/abs, `cranelift` rel/abs): ALL 4 failed with `rc=1`, `error: entry-object-original-receipt-changed` and emitted no `.o` file. | Entry-object publication still fails on admitted Stage-2 `$S2` (`blk_731_w4_producer_or_env`). |
| `#1468` | P1 | `$S2 run` on `test/fixtures/stage2_interp_retention/scalar_loop_32000.spl`: `240,752 KiB` (`1.59s`, `rc=0`) vs `call_32000.spl`: `4,674,156 KiB` (`10.91s`, `rc=0`) -> **`141,868 B/call` (`~138.5 KB/call`)**. | Exceeds `<= 2 KB/call` target (`blk_1468_stage2_rss_slope`). |
| `#1352` | P2 | Cold two-owner Stage-2 Cranelift build of `src/app/mcp/main.spl` (`--backend cranelift --threads 2 --clean --no-incremental`): reached `640/963` MIR and `16/963` Cranelift objects with zero worker exit-1 failures before hitting 240s timeout (`rc=124`). | Full 963-module cold two-owner build + forced-failure diagnostic check not yet completed (`blk_1352_stage2_cranelift_two_owner`). |
| `#1259` | P2 | `$S2 test ...` returned `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`. | Slim-core `$S2` lacks `simple test`; requires deployed test-runner (`blk_1259_deployed_stage2_test_runner`). |
| `#1216` *(superseded by `25fd71de14`)* | P1 | `sh scripts/check/check-library-activation-memory.shs "$ADMISSION" ...` failed replay (`rc=1`): `stage2-sanity-error: frontend-status role=p2_add failure=bounded-session-contract`. | Left untouched in `todo_db.sdn` (`superseded` -> `todo1216_run_library_unit_partition_sources_v1_2026-12-31.sdn`). |

### Other Audited `verification_pending` TODOs (Held Honestly)
- **Stage-3 / Stage-4 full CLI / matrix / long-cap / GGUF / cross-OS / hardware gated:** `#44`, `#65`, `#66`, `#191`, `#341`, `#342`, `#344`, `#347`, `#360`, `#365`, `#370`, `#377`, `#441`–`#449`, `#455`, `#488`–`#492`, `#504`, `#505`, `#581`, `#583`, `#588`, `#662`, `#716`, `#719`, `#720`, `#726`, `#728`–`#730`, `#735`, `#739`–`#746`, `#752`–`#795`, `#862`, `#919`, `#929`, `#936`, `#941`, `#948`, `#958`–`#961`, `#1098`, `#1103`, `#1136`, `#1137`, `#1160`, `#1162`, `#1223`, `#1246`, `#1251`, `#1253`, `#1266`, `#1267`, `#1288`, `#1292`, `#1294`, `#1296`, `#1297`, `#1306`, `#1307`, `#1309`, `#1315`, `#1322`, `#1330`, `#1335`, `#1337`, `#1343`, `#1347`, `#1363`, `#1367`, `#1392`, `#1394`, `#1397`, `#1398`, `#1413`, `#1418`, `#1431`, `#1436`, `#1439`, `#1440`, `#1493`, `#1505`, `#1506`, `#1513`, `#1521`, `#1532`, `#1534`, `#1568`, `#1571`, `#1572`, `#1579`, `#1598`, `#1607`, `#1609`.
