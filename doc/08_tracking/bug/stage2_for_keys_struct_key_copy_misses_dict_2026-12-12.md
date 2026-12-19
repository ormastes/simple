# Stage 2 frontend smoke SIGSEGV: `for k in d.keys()` copies a struct key, `d[k]` misses

- Status: CLOSED — verified on `c1f6d40415a5` (`SEED_TIP` proxy specs 6/6, Rust `for_dict_keys_struct_key_no_copy` 4/4, and `STAGE2_TIP` `p2_add` native-build PASS).
- Date: 2026-12-12 (closed 2026-12-19). Lane: release/1.0.0 full bootstrap, macOS 26.5 arm64 (M4),
  pinned source ee8137482e8e. Phase 1 PASS; Phase 2 built Stage 2 (1836
  modules, Rust seed compiler, llvm backend). Sanity:
  `frontend smoke exited 139` on `native-build --entry src/compiler/bootstrap_admission/p2_add.spl`.
- Status: fix in PR #16319 (seed MIR lowering); takes effect only after the seed is rebuilt from a pin containing it; Stage 2 re-run pending.

## Evidence (lldb, Stage 2 candidate sha256 6620ead5e716...)

```
stop reason = EXC_BAD_ACCESS (code=1, address=0x20)
#0 compiler__mir__mir_instruction_graph__mir_unproven_call_origin_sites_v1 + 1348   ldr x0, [x26, #0x20] -> rt_for_iterable
#1 compiler__driver__driver_aot_native_output___compile_selected_module
#2 ..._compile_frozen_module_capsule_prefetched_v1
#3 CompilerDriver._compile_to_native_with_backend_session
#5 CompilerDriver.compile_to_native  #6 stage_emit_object  #9 CompilerDriver.compile
```

Source: `for key in module.functions.keys(): val function = module.functions[key]; for block in function.blocks`.
At the fault: loop index 0 of 5 keys; x20 = 3 (nil) = `rt_index_get(functions, copy)`.
Probing in the crashed process: `rt_index_get(functions, K)` with the ORIGINAL key
`K` from `rt_dict_keys` (a SymbolId block, id=1) HITS; the seed-emitted code
first `rt_alloc(8)`-copied `K` (+336) and looked up the copy, which misses
because `rt_core_dict_hash` hashes a raw struct block by address.

## Root cause

87396e4489d (2026-12-11, "seed loop struct copy elision") made the seed's `for`
lowering copy every value-struct element per iteration unless the loop variable
is only read through scalar field chains. Before it, the element was bound in
place. `d[k]` is not a scalar field read, so `k` got a fresh block and every
struct-keyed lookup in a `keys()` loop of seed-compiled code reads nil. Not
darwin-specific in mechanism (likely any Stage 2 built by a seed containing 87396e4489d; only darwin arm64 observed).
Not fixed at origin/release/1.0.0 tip (d8ca16bcbed) before this change.

## Fix

`lowering_stmt.rs` binds a value-struct loop element in place unless the body
assigns through the variable or calls a method on it or its fields. For
`<Dict>.keys()`, this preserves the dict's own key block and its address-based
lookup identity. PR #16317 landed the generic rule while this PR was in review;
the merged change keeps its method-call protection and this PR's regression:
`src/compiler_rust/compiler/tests/for_dict_keys_struct_key_no_copy.rs`.
Local and derived key arrays use the same generic gate.

## 2026-12-19 Verification Update (`p1-vp-mir-core`, Linux ARM64)

- **Binaries (`source_sha=c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`, post-`9fe81537442`):**
  - `SEED_TIP` (`sha256=59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`)
  - `STAGE2_TIP` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`, built by `SEED_TIP`)
- **Proxy SSpecs (`SEED_TIP --mode=interpreter`):**
  - `test/01_unit/compiler/50.mir/for_dict_keys_struct_key_no_copy_source_spec.spl`: `3/3` PASS (`0.97s`).
  - `test/01_unit/compiler/50.mir/for_dict_keys_struct_key_write_keeps_copy_source_spec.spl`: `3/3` PASS (`0.80s`).
- **Rust MIR test:** `cargo test -p simple-compiler --test for_dict_keys_struct_key_no_copy`: `4/4` PASS.
- **Stage 2 native smoke (`STAGE2_TIP`):** `native-build --entry src/compiler/bootstrap_admission/p2_add.spl --backend llvm`: PASS (`exit 0`, binary printed `5`, zero `SIGSEGV` in `mir_unproven_call_origin_sites_v1`).
- **Disposition:** Closed (`closed`).
