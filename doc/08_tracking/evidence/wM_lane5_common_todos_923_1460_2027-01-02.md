# Wave M Lane 5 — Common P2 TODOs `#923` & `#1460` Implementation & Live Stage-2 Verification (2027-01-02)

- **Host:** `linux_x86_64`
- **Worktree / Branch:** `/home/yoon/dev/wt-rel100-wA-coord` (`work/rel100-wM-lane5-common-todos-923-1460`)
- **Binaries Verified:**
  - **Rust seed (`SEED`):** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple`
    - `sha256`: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`
  - **Admitted Pure-Simple Stage-2 LLVM (`S2_WI`):** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple`
    - `source_sha`: `6082bb045e6572be1eb6aca7aac008ec0be2198d`
    - `candidate_sha256`: `8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`
    - `admission_receipt_sha256`: `8c2eb59398b5957752ff581716155a01b40251d7570284da815f6aa200903672`

---

## Summary Table

| TODO ID | Area | Prior Status | New Status | Pure-Simple Fixes Landed | Verification Summary | Remaining Blocker |
|---|---|---|---|---|---|---|
| `#923` | `resource` (`compiler.semantic`) | `open` | `verification_pending` | Surface declaration intent fix (`declaration_intent_v1.spl`), call-edge & loop must-closed dataflow (`mir_data.spl`), `resource_sffi_lowering_spec.spl` (7/9 -> 9/9), reproducer + prevention specs | 12/12 resource unit specs **84/84 PASS** + `declaration_intent_index_v1_spec.spl` **3/3 PASS** on seed; pre-fix `$S2_WI` live probe caught Phase 2 surface mismatch | `blk_wm_l5_923_stage2_rebuild_20270102`: rebuilt Stage-2/3 compiler carrying fixes + runtime wrapper RC hooks (`rt_resource_rc_*`/`rt_resource_arc_*`) for live native pilot execution & refcount proof |
| `#1460` | `compiler` (`compiler.semantic`) | `open` | `verification_pending` | None needed in pure-Simple (`SafetyChecker` E1052 + Stage-2 LLVM native receiver isolation already present and live-verified) | 5/5 semantic/lint/backend specs **37/37 PASS** on seed; live `$S2_WI` `check`/`run`/`native-build --backend llvm` verified E1052 + `caller_len=1` native isolation vs seed `caller_len=2` | `blk_wm_l5_1460_seed_parity_20270102`: Rust seed `memory_check.rs:327` lenient flip/redeploy (`todo:1453`/`todo:1454`, `src/compiler_rust/**`) and owner semantic ruling on bare `self.xs.push` interpreter vs native visibility |

---

## 1. TODO `#923` — Resource SFFI Call Edges, Loops, Surface Intents & Pilot Verification

### 1.1 Pre-Fix Live `$S2_WI` Probe Diagnosis

Probing all four SFFI pilot families (`p1_double_close.spl` / `File`, `p2_use_after_close.spl` / `Image`, `p3_foreign_rc.spl` / `CudaPrimaryContext`, `p4_wrapper_rc.spl` / `AtomicCounter`) via `$S2_WI native-build --backend llvm` failed identically in Phase 2 (`surface_build`):

```
[ERROR] phase 2 FAILED (1 recorded error(s))
[ERROR]   entry-closure module surface error: source declaration typed target name mismatches its original node
```

**Root Cause:** `parse_resource_decl` (`src/compiler/10.frontend/core/_ParserDecls/enum_module_body.spl:594`) emits a `DECL_VAL` named `"_expr_resource_<loop_index>"` wrapping `__resource_decl(resource_name, meta_csv)`, while `module_assembly.spl:1395` projects `declaration_target_ids["struct:" + resource_name] = idx`. Consequently `flat_declaration_intents_v1()` emitted `decl_name = "_expr_resource_0"` paired with `projection_key = "struct:File"`, tripping `parser_declaration_intent_index_v1`'s exact target-name check on every real source file containing `resource Name`.

### 1.2 Pure-Simple Compiler & Spec Fixes Landed

1. **Surface declaration intent projection (`src/compiler/10.frontend/_FlatAstBridge/declaration_intent_v1.spl`):**
   - Added `_flat_declaration_intent_name_v1(source_id)` mirroring `module_assembly.spl:1369`: when a raw decl's name starts with `"_expr_resource_"` and its body is an `EXPR_CALL` to `EXPR_IDENT("__resource_decl")` with `>= 2` arguments, report `args[0]` (`resource_name`) as `ParserDeclarationIntentV1.decl_name`.
   - Preserves `pub resource` / `pri resource` / omitted visibility modifiers and satisfies `parser_declaration_intent_index_v1`.
2. **Call edges and loops in MIR closure proving (`src/compiler/50.mir/mir_data.spl`):**
   - Added `MirBuilder.resource_call_edge_kills_v1(block, target, local)` to check whether a `CallTerminator` overwrites `local` via `dest` (on the `normal` edge) or `unwind_payload_dest`/`unwind_type_tag_dest` (on the `unwind` edge).
   - Upgraded `MirBuilder.resource_closed_in_block_v1(local)` from an acyclic-only backward walk (which unconditionally rejected `CallTerminator` and `block.id.id >= target`) to a reachable-CFG greatest-fixed-point must-closed dataflow solver:
     - Preserves proven closure across `CallTerminator` edges targeting unrelated locals (and across unwind edges unless unwind dests overwrite `local`), while clearing closure when a call overwrites `local`.
     - Preserves pre-loop closure across loop backedges when the loop body does not replace `local`, clears definite closure when the loop body replaces `local` along the backedge, and avoids falsely claiming definite closure on loop entry when `local` is open on entry and closed inside the loop body (allowing `BorrowChecker`'s `OwnershipFlow` to report the iteration-2 double close).
3. **Lowering & BorrowChecker spec alignment (`test/01_unit/compiler/resource/resource_sffi_lowering_spec.spl`):**
   - Previously `7/9` (`2` failures) because `method_calls_literals.spl:244` rejects straight-line double-close and use-after-close with a fatal MIR error before emitting the second `Drop`/call (locked by `resource_sffi_synth_spec.spl`).
   - Updated those 2 examples to verify **both** layers: fatal `"after close"` MIR lowering diagnostic on definite straight-line misuse **and** `BorrowChecker` rejection on conditional-branch misuse (`if cond: a.close(); a.close()` / `if cond: img.close(); img.width()`). Result: **9/9 PASS**.
4. **Distinct Reproducer & Prevention Specs:**
   - Reproducer: `test/01_unit/compiler/resource/resource_call_loop_surface_repro_spec.spl` (**3/3 PASS**) — tests `@sffi(...) resource` & `pub resource` intent projection, `CallTerminator` closure preservation, and loop backedge closure preservation.
   - Prevention: `test/01_unit/compiler/resource/resource_call_loop_surface_prevention_spec.spl` (**4/4 PASS**) — tests `CallTerminator` normal-dest kill vs unwind preservation and `unwind_payload_dest` kill, loop backedge replacement kill, loop-body double-close `BorrowChecker` rejection, and end-to-end `parse_full_frontend -> parser_declaration_intent_index_v1 -> HirLowering -> MirLowering -> BorrowChecker` for all 4 SFFI pilot families (`File`, `Image`, `CudaPrimaryContext` foreign RC `retain=1, release=2`, `AtomicCounter` wrapper RC `rt_resource_rc_retain=1, rt_resource_rc_release=1, rt_atomic_int_close=1`).

### 1.3 Seed Unit Spec Results (`linux_x86_64`, `SEED`)

| Spec | Result |
|---|---|
| `test/01_unit/compiler/resource/resource_call_loop_surface_repro_spec.spl` | **3/3 PASS** |
| `test/01_unit/compiler/resource/resource_call_loop_surface_prevention_spec.spl` | **4/4 PASS** |
| `test/01_unit/compiler/resource/resource_sffi_lowering_spec.spl` | **9/9 PASS** |
| `test/01_unit/compiler/resource/resource_sffi_synth_spec.spl` | **15/15 PASS** |
| `test/01_unit/compiler/resource/resource_closed_paths_spec.spl` | **3/3 PASS** |
| `test/01_unit/compiler/resource/resource_closed_receiver_spec.spl` | **3/3 PASS** |
| `test/01_unit/compiler/resource/resource_decl_spec.spl` | **19/19 PASS** |
| `test/01_unit/compiler/resource/resource_hir_metadata_spec.spl` | **10/10 PASS** |
| `test/01_unit/compiler/resource/resource_ownership_sigil_spec.spl` | **6/6 PASS** |
| `test/01_unit/compiler/resource/resource_wrapper_gen_spec.spl` | **7/7 PASS** |
| `test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl` | **3/3 PASS** |
| `test/01_unit/compiler/resource/resource_borrow_pinning_prevention_spec.spl` | **2/2 PASS** |
| `test/01_unit/compiler/frontend/declaration_intent_index_v1_spec.spl` | **3/3 PASS** |
| `test/01_unit/compiler/resource/resource_sffi_pilot_spec.spl` (`@tag:in-development`) | **0/4 FAIL** (Rust seed interpreter lacks pure-Simple `resource` synthesis: `unknown static method open`) |

**Honest disposition (`#923`):** Advanced `open -> verification_pending` with blocker `blk_wm_l5_923_stage2_rebuild_20270102` (needs a rebuilt Stage-2/3 compiler carrying the `declaration_intent_v1.spl` and `mir_data.spl` fixes plus runtime wrapper RC hooks `rt_resource_rc_retain`/`rt_resource_rc_release`/`rt_resource_arc_retain`/`rt_resource_arc_release` to execute all 4 pilot cases natively and prove live foreign + wrapper refcounts).

---

## 2. TODO `#1460` — Struct `fn` Receiver Isolation & Direct `self` Store Diagnostics

### 2.1 Seed Unit Spec Results (`linux_x86_64`, `SEED`)

| Spec | Result |
|---|---|
| `test/01_unit/compiler/semantics/fn_method_self_mutation_e1052_spec.spl` | **5/5 PASS** |
| `test/01_unit/compiler/lint/fn_self_mutation_spec.spl` | **19/19 PASS** |
| `test/01_unit/compiler/backend/backend_options_builder_value_spec.spl` | **6/6 PASS** |
| `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_reproducer_spec.spl` | **1/1 PASS** |
| `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_prevention_spec.spl` | **6/6 PASS** |

Total: **37/37 PASS**.

### 2.2 Live 3-Lane Comparison (`SEED` vs `$S2_WI run` vs `$S2_WI check` vs `$S2_WI native-build --backend llvm`)

Probes tested:
- **`probe_1460.spl`** (canonical bug doc probe: `fn scratch()` doing `self.xs.clear(); self.xs.push(1); self.xs.push(2); self.xs.len()` + `fn set(v: i64): self.x = v`, called on `var p = P(x: 1, xs: [7])`)
- **`probe_1460_push.spl`** (bare `fn push_only()` doing `self.xs.push(99); self.xs.len()` without `clear()` + `fn set(v: i64): self.x = v`)

| Lane / Command | Safety Profile | `probe_1460.spl` Output / Exit | `probe_1460_push.spl` Output / Exit | Direct `self.x = v` Diagnostic |
|---|---|---|---|---|
| **Admitted Stage-2 `check` (`$S2_WI`)** | default (`Advisory`) | `✓ Semantic check passed` (`rc=0`) | — | Advisory (log-only) |
| **Admitted Stage-2 `check` (`$S2_WI`)** | `critical` (`Deny`) | **`✗ 1 error(s)` (`rc=1`)** | — | **`E1052: cannot modify self in immutable fn method 'set'. Use \`me\` instead of \`fn\` to allow self mutation at 11:9`** |
| **Admitted Stage-2 `native-build --backend llvm` (`$S2_WI`)** | default (`Advisory`) | **`RESULT n=2 caller_len=1 x=1`** (`rc=0`, isolated!) | **`PUSH_ONLY n=2 caller_len=1 x=1`** (`rc=0`, isolated!) | Advisory (log-only) |
| **Admitted Stage-2 `native-build --backend llvm` (`$S2_WI`)** | `critical` (`Deny`) | **Compile error (`rc=1`)** | — | **`E1052` hard error** |
| **Admitted Stage-2 `run` (`$S2_WI`)** | default (`Advisory`) | **`RESULT n=2 caller_len=1 x=1`** (`rc=0`) | `PUSH_ONLY n=2 caller_len=2 x=1` (`rc=0`, pinned by `selfhost_plain_fn_receiver_prevention_spec.spl`) | Advisory |
| **Admitted Stage-2 `run` (`$S2_WI`)** | `robust` (`Warn`) | `[WARN] ... E1052` + `RESULT n=2 caller_len=1 x=1` (`rc=0`) | — | **`E1052` warning** |
| **Admitted Stage-2 `run` (`$S2_WI`)** | `critical` (`Deny`) | **`[ERROR] phase 3 FAILED`** (refused to execute) | — | **`E1052` hard error** |
| **Rust seed `run` (`SEED`)** | default | `RESULT n=2 caller_len=2 x=1` (`rc=0`, leaks!) | `PUSH_ONLY n=2 caller_len=2 x=1` (`rc=0`, leaks!) | **None** (`memory_check.rs:327` `lenient_types` exemption) |

**Honest disposition (`#1460`):** Advanced `open -> verification_pending` with passing Stage-2 native/frontend receipt (`rcpt_wm_l5_1460_s2_native_e1052_20270102`), fresh Rust seed comparison receipt (`rcpt_wm_l5_1460_seed_compare_20270102`, `fail`), and blocker `blk_wm_l5_1460_seed_parity_20270102`. All pure-Simple frontend E1052 diagnostics and Stage-2 LLVM native struct `fn` receiver isolation are live-verified on `$S2_WI`; cross-lane `seed_and_native` (`all_required_routes`) closure awaits Rust seed E1052 flip/redeploy (`todo:1453`, `todo:1454`, `src/compiler_rust/**`) and an owner semantic ruling reconciling bare `self.xs.push(...)` shallow container visibility in the interpreter (`caller_len=2`, pinned by `selfhost_plain_fn_receiver_prevention_spec.spl`) with native LLVM (`caller_len=1`).
