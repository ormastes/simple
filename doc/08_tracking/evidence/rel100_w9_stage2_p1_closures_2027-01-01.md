# Wave 9 Lane 2 — Post-`#22867` Stage-2 LLVM Verification & P1 Closures (2027-01-01)

## 1. Stage-2 LLVM Binaries & Tip Bootstrap Audit (`linux_aarch64`)

All builds and probes followed strict `file -> obj` compilation (`--mode=dynload` / `--backend=llvm`, zero phased/sharded flags) inside isolated `/tmp/w9-stage2-tip` (removed completely upon completion, `0 B` temp retained).

| Role | Source SHA | Binary SHA-256 | Build & Sanity Status | Coverage |
|---|---|---|---|---|
| **Admitted Stage-2 LLVM** (`/home/yoon/.cache/adv-loop-stage2-2aPsa5YT/candidate-bootstrap/stage2/aarch64-unknown-linux-gnu/simple`) | `4f6d7d8dc06690ecc5081f4a2834cb228919074b` | `c2defb59b2c2a6d529675a6ea93105d9d8c34ccc751264794034e5367e8897a7` | `2,062` rebuilt, `0` failed; `stage2-provenance: pure-simple`, `stage2-sanity: pass` (`0` tombstone refs, `7/7` forms, `phase2-runtime-capsules` PASS) | Post-`afbf4bc1b782` (`list_in_list_index`), post-Open-3 (`native_struct_assignment_shares_value`); pre-`#22867` (`c4ce9080a459`) |
| **Rebuilt Post-`#22867` Stage-2 LLVM** (`/tmp/w9-stage2-tip/out/stage2/aarch64-unknown-linux-gnu/simple.rejected`) | `a65b0c0e065cd80bf5b56f8f3ea0b79565dbc710` | `65cf3dbf21090b830fe25a9fad2ce4e83f2792ea200e482070945cb0e3025a1e` | `2,062` compiled, `0` cached, `0` failed (`1457.0s` compile + `13.4s` link, `178,287 KB`); `0` tombstone refs, `7/7` forms PASS, `p2_add` native sanity PASS (`5`, `rc=0`), warm-HIR `stage2_module_path_naming` PASS (`rc=0`). Wrapper held `.rejected` on cold-HIR `stage2_module_path_naming` (`E-LANE-VACUOUS`, §4). | Post-`#22867` (`c4ce9080a459`), post-`BASE_TIP` (`69a8847290c0`), post-`#22904` (`8f1f757e89016`), pre-`#22895` (`f63558f164df7`) |

---

## 2. Closed P1 Bug (`verification_pending -> closed`, `allowed_common_global`)

### `struct_read_from_list_shares_with_its_place_2026-12-31` (P1 — PR `#22867`)

All 12 standalone native executables covering forms `(a)`–`(e)`, all 4 Pass 1–4 single-module prevention suites, the 2-module cross-module same-named recursive-struct prevention suite, and all 5 `#22756` recursive build-cost bounds were compiled natively by the rebuilt post-`#22867` pure-Simple Stage-2 LLVM compiler (`a65b0c0e065cd80bf5b56f8f3ea0b79565dbc710`, `sha256:65cf3dbf21090b830fe25a9fad2ce4e83f2792ea200e482070945cb0e3025a1e`) and executed on `linux_aarch64` under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 /usr/bin/time -v`:

| Probe | Spec Coverage | Build Command | `BUILD_RC` / `RUN_RC` | Exact Output | Max RSS | Wall Time |
|---|---|---|---|---|---|---|
| `t1_repro_abcd` | `struct_read_from_list_shares_repro_spec.spl` (forms `a`, `a_ret`, `a_p`/`list_part`, `b`, `c`, `d`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_repro_abcd.spl` | `0` / `0` | `a=0,1,2,3,4,` / `a_ret=0,1,2,3,4,` / `a_p=1,2,3` / `b=0,1,2,3,4,` / `c=21,1,2,\|src=0,1,2,3,4,` / `d=1` | `1,260 kB` | `0:00.00` |
| `t1_form_e_all` | `struct_recursive_copy_shares_inner_nodes_spec.spl` (form `e` `push_node`, 3-level `Node` + `Some/None` link, mutual recursion `TreeA <-> TreeB`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_form_e_all.spl` | `0` / `0` | `e=1,2\|res=50,51` / `tree3=1,2,3,4\|copy=90,91,92,93` / `mutual=10,11,12\|res=80,81,82` | `1,280 kB` | `0:00.00` |
| `t1_prev_main` | `struct_read_from_list_shares_prevention_spec.spl` (empty recursive `Node`, optional ctor, class sharing, compound `+=`/`-=`, single-eval index side effects, `push`/`clear`/index-replace, optional child nested list, class holding recursive struct, `Dict<text, DNode>`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_prev_main.spl` | `0` / `0` | `empty=7\|copy=90` / `opt_ctor=6\|hold=77` / `class_ref=55` / `compound=20,30\|mut=25,27` / `sidefx=2,4,5\|orig=20,1\|mut=80,2` / `listops=1,1,20,30\|out3=2,2\|out4=0\|out5=222\|out6=333` / `opt_nested=41\|mut=94` / `class_rec=555\|orig=20` / `dict_rec=7\|mut=70` | `1,256 kB` | `0:00.00` |
| `t1_prev_pass2` | `struct_read_from_list_shares_prevention_spec.spl` Pass 2 (generic `Box<T>`/`Many<T>`, direct flow-narrowed `Option` writes, tuple & array-of-tuple paths) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_prev_pass2.spl` | `0` / `0` | `gen_basic=2,9,3,99,88` / `gen_rec=2,99\|2,97` / `opt_direct=40,41\|93,94` / `tup_rec=1,2\|99,98\|tarr=2,3` | `1,240 kB` | `0:00.00` |
| `t1_prev_xmod` | `struct_read_from_list_shares_prevention_spec.spl` 2-module (`xmod_provider` + `xmod_consumer`, unimported recursive `Inner` + same-named 4-field consumer `Inner`) | `"$S2_POST" compile build/w9_probes/t1_prev_xmod/xmod_consumer.spl --format=native --backend=llvm` | `0` / `0` | `xmod=2\|55\|local=10,40` *(pre-`#22867` Stage-2 `4f6d7d8dc066` printed `xmod=55\|55\|local=10,40`, proving live fix)* | `1,064 kB` | `0:00.00` |
| `t1_prev_pass3` | `struct_read_from_list_shares_prevention_spec.spl` Pass 3 (cross-fn `Option<Class>` `+=` after path-COW, flow-narrowed `Option<Node>` `+=`, `Box<[i64]>` / nested `[[i64]]` `+=`, `Dict` `+=`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_prev_pass3.spl` | `0` / `0` | `cls=4,10\|alias=4,10\|cf=99,2` / `opt_ext=1\|5,72` / `gen_mat_ext=2,4,4\|2,4,40` / `dict_ext=2,4,4` | `1,240 kB` | `0:00.00` |
| `t1_prev_pass4` | `struct_read_from_list_shares_prevention_spec.spl` Pass 4 (Step-3 refill guard on shallow-cloned receiver, mid-expr payload-enum `==` thunk synthesis in deferred `.push(...)`, nested `Class` crossing) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_prev_pass4.spl` | `0` / `0` | `refill_guard=10,20\|99,88` / `thunk_push=1\|2,55` / `class_cross=3,9\|3,3` | `1,276 kB` | `0:00.00` |
| `t1_cost_chain` | `struct_recursive_build_cost_spec.spl` `CHAIN` (`1,500` nodes, limit `< 20,000 kB`; `#22756` regression was `738 MB`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_cost_chain.spl` | `0` / `0` | `1501` | **`2,364 kB`** (`< 20,000 kB`) | `0:00.00` |
| `t1_cost_links` | `struct_recursive_build_cost_spec.spl` `LINKS` (`20,000` optional links, limit `< 40,000 kB`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_cost_links.spl` | `0` / `0` | `19999` | **`5,496 kB`** (`< 40,000 kB`) | `0:00.02` |
| `t1_cost_tree` | `struct_recursive_build_cost_spec.spl` `SEARCH_TREE` (`3,000` BST inserts, limit `< 60,000 kB`; `#22756` regression was `648 MB`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_cost_tree.spl` | `0` / `0` | `3000` | **`12,468 kB`** (`< 60,000 kB`) | `0:00.04` |
| `t1_cost_option_pair` | `struct_recursive_build_cost_spec.spl` `OPTION_PAIR` (`3,000` mutually recursive option pairs, limit `< 200,000 kB`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_cost_option_pair.spl` | `0` / `0` | `2999` | **`3,772 kB`** (`< 200,000 kB`) | `0:00.01` |
| `t1_cost_list_pair` | `struct_recursive_build_cost_spec.spl` `LIST_PAIR` (`3,000` mutually recursive list pairs, limit `< 100,000 kB`) | `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t1_cost_list_pair.spl` | `0` / `0` | `2999` | **`4,740 kB`** (`< 100,000 kB`) | `0:00.01` |

---

## 3. Open 3 Stage-2 LLVM Verification (`open`, Honest Scope Preserved)

### `native_struct_assignment_shares_value_2026-12-30` (P1 — Open 3 Verified on Stage-2 LLVM; Open 2 & Open 4 Honestly Held `open`)

Standalone native executable `t3_open3_all` covering all four Open 3 option-field forms (`h.s = e`, `h.s = Some(e)`, `Opt(s: g)`, `Opt(s: Some(g))`), nested `Inner` struct copy isolation, `Option` local `o: B?` assigned into `h.s` and `Opt(s: o)`, holder struct copy `var h5 = h3`, `None`/`nil` absence preservation, `RefBox` class reference sharing inside `OptClass`, recursive `Node?`, and generic `Wrap<B>` was compiled and executed under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 /usr/bin/time -v` on **both** Stage-2 LLVM compilers on `linux_aarch64`:

1. **Admitted Stage-2 LLVM (`source_sha=4f6d7d8dc06690ecc5081f4a2834cb228919074b`, `candidate_sha256=c2defb59b2c2a6d529675a6ea93105d9d8c34ccc751264794034e5367e8897a7`):**
   - Command: `"$S2_ADM" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t3_open3_all.spl`
   - `BUILD_RC=0`, `RUN_RC=0`, **Max RSS `1,248 kB`**, **Wall Time `0:00.00`**
   - Output:
     ```text
     open3_assign=field:4 opt_field:4:10 opt_some:4:10 opt_local:4
     open3_ctor=opt_lit:5:20 opt_some_lit:5:20
     open3_prev=6:6:6 true:true:true:true 9:9:9 11 7
     ```
2. **Rebuilt Post-`#22867` Stage-2 LLVM (`source_sha=a65b0c0e065cd80bf5b56f8f3ea0b79565dbc710`, `sha256=65cf3dbf21090b830fe25a9fad2ce4e83f2792ea200e482070945cb0e3025a1e`):**
   - Command: `"$S2_POST" native-build --backend llvm --source build/w9_probes --entry-closure --entry build/w9_probes/t3_open3_all.spl`
   - `BUILD_RC=0`, `RUN_RC=0`, **Max RSS `1,260 kB`**, **Wall Time `0:00.00`**
   - Output: identical 3 lines above.

**Honest Scope Decision:** Kept `status = open` with Tracking v2 tables and passing Open 1 + Open 3 Stage-2 LLVM receipts (`rcpt_w6a6b_open1_s2_llvm_20261230`, `rcpt_w9_l2_open3_s2_adm_20270101`, `rcpt_w9_l2_open3_s2_post22867_20270101`) while leaving `crit_open2_non_aot_lanes` open for:
- **Baremetal** (`bm_rt`/`bm_rt32` lack `rt_alloc`/`rt_free`/`rt_array_*`/`rt_dict_*`/`rt_rc_*`);
- **WASM** (`wasm_codegen_adapter.spl` is a stub pending linear-memory allocator ABI);
- **HIR-JIT** (`CompilerBackendImpl.process_module` allocates aggregates in stack slots where a stored copy would dangle) and unknown Cranelift triples;
- **Hosted Cranelift JIT** container-field deep-cloning and copy deallocation, plus Open 4 (`var q = r` on `Rec?` and 2nd-level `Option<Self>` assignment without mutation-site path-COW).

*(Note: `native_index_of_unknown_value_unchecked_2026-12-31` was also independently replayed on both `4f6d7d8dc066` and `a65b0c0e065cd` — `t2_repro_prev_ok` `BUILD_RC=0, RUN_RC=0, 1,640 kB, 0:00.00`, positive/negative/empty OOB traps `RUN_RC=1` `array index out of bounds`, and untyped `p[1][1].x` refused fail-closed with `BUILD_RC=1` `E-FIELD-UNKNOWN-RECEIVER` — and omitted from shard edits here because peer PR `#22911`/`#22912` already closed that shard on `origin/release/1.0.0`.)*

---

## 4. Independent Tip Stage-2 Bootstrap Findings Recorded During Build Audit

1. **At `BASE_TIP=69a8847290c0c4dccd97c0367067a2ec9939378a` (resolved upstream by PR `#22904` `a65b0c0e065cd`):** Stage-2 compiled `2,062/2,062` modules (`0` failed) but failed `p2_add.spl` sanity (`rc=70`, `Runtime error: str.clear was called on a receiver that is not text` inside `expr_reset()` on `expr_i_val` freed by `driver_end_transient_parse_scope()` after `flat_expr_pools_restore`). Resolved at `a65b0c0e065cd`.
2. **Post-`#22852` (`939746de85379`) Stage-2 cold-HIR `stage2_module_path_naming` vacuity & `Option<Struct>` param-snapshot crash:**
   - At `a65b0c0e065cd`, cold HIR lowering of `stage2_module_path_naming.spl` stores a valid HIR cache entry (`stores=1`) that compiles and runs cleanly on warm replay (`adopted=1 lowered=0`, `MPN_RUN_RC=0`), but the cold pass itself sees `functions_emitted=0` (`E-LANE-VACUOUS`).
   - Multi-module `native-build` coordinator worker (`app.cli.native_build_selected_compiler_v1.native_build_closure_compiler_digest_v1`) faults at `0x1ea2d80` (`ldr x9, [x8]` with `x8=0x40`, `x22=0x41`) when Rust-seed `#22852` snapshots `selected: NativeBuildSelectedCompilerV1?` and treats a scalar `0x41` inside nested `HeldFileDigestV1` as a `TAG_HEAP=1` pointer (`compile --format=native --backend=llvm` is unaffected and passes 2-module `t1_prev_xmod` `RC=0`).
3. **Post-`#22895` (`f63558f164df7`) `origin/release/1.0.0` (`2a9f368e8b027`) Stage-2 compile refusal:** Rust seed rejects `src/lib/nogc_sync_mut/sffi/descriptor_write.spl:23` (`error[E1003] type mismatch: _io_file_write_checked is declared to return i64 but returns nil`, `compiled=2061 failed=1`).
