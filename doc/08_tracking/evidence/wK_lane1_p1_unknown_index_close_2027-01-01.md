# Wave K Lane 1 — P1 Closure: `native_index_of_unknown_value_unchecked_2026-12-31` (2027-01-01)

- **Host:** `linux_x86_64`
- **Admitted Pure-Simple Stage-2 LLVM Binary:**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `source_sha`: `6082bb045e6572be1eb6aca7aac008ec0be2198d` (confirmed ancestor of fix commit `afbf4bc1b7`: `fix(mir): an index on a value of unknown type is checked`)
  - `sha256`: `8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`
- **Branch base:** `release/1.0.0` (`a354eafc77a162aeb4df97f8724f51cc1d8cb444`)

## Verification Summary (`CLOSED`, `allowed_common_global`)

1. **Reproducer spec (`test/01_unit/compiler/mir/list_in_list_index_spec.spl`):**
   - `SIMPLE_LIB=src simple test test/01_unit/compiler/mir/list_in_list_index_spec.spl --mode=interpreter`
   - Result: **7/7 PASS, 0 failed** (75.3s).
2. **Distinct prevention spec (`test/01_unit/compiler/mir/list_in_list_index_prevention_spec.spl`):**
   - Covers 3D generic list chains with negative indices, list values read from a generic-returned `Dict<text, [i64]>`, nested generic struct element decoding, and out-of-bounds negative index rejection.
   - `SIMPLE_LIB=src simple test test/01_unit/compiler/mir/list_in_list_index_prevention_spec.spl --mode=interpreter`
   - Result: **4/4 PASS, 0 failed**.
3. **Live Admitted Stage-2 LLVM Self-Hosted Replay (`$S2 compile --format=native --backend=llvm`):**
   - **Repro binaries (`ll_all`, `ll_past_end`, `ll_pointer`):** `B_ALL=0`, `B_PAST=0`, `B_PTR=0`.
   - Under BOTH `SIMPLE_MEM_HARDEN=0` and `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`:
     - `N1:4 6 6 5 5`, `N2:3.5 4.5`, `N3:200`, `N4:3`
     - `H1:cd 2`, `H2:true false`, `H3:2 2.5`
     - `B1:f`, `B2:5`, `B3:forty`
     - `W1:77 9 3`, `K1:4.0`, `K2:3 1` (`R_ALL_0=0`, `R_ALL_1=0`)
     - `ll_past_end`: `error: semantic: array index out of bounds: index is 3 but length is 3` (`R_PAST_0=1`, `R_PAST_1=1`, `after` not printed)
     - `ll_pointer`: `PTR:72340172838076673 72340172838076673` (`R_PTR_0=0`, `R_PTR_1=0`)
   - **Prevention binaries (`ll_prev`, `ll_prev_oob`):** `B_PREV=0`, `B_OOB=0`.
   - Under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`:
     - `P1:40 70 60`, `P2:11 33 3`, `P3:7 1.25 9 2.75` (`R_PREV=0`)
     - `ll_prev_oob`: `error: semantic: array index out of bounds: index is -5 but length is 2` (`R_OOB=1`, `unreachable` not printed).
