# Lane W6A (`W6A-BOUND-U8-FREESTANDING-P1`) Audit, Fix & Verification Evidence (2026-12-27)

- **Branch:** `work/rel100-w6a-bound-u8-p1-20261227`
- **Base SHA:** `e1fa8349f8` (`origin/release/1.0.0`)
- **Environment:** Linux (`x86_64` / low-RAM constrained while P3b bootstrap active)
- **Test Runner:** `SIMPLE_LIB=src /home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test <spec> --mode=interpreter --no-db`
- **Seed Binary SHA-256:** `448cdc015a510559143c5cf2b158169f9565f58f58348996dc62a5721fe2f4e4`
- **Frozen `src/os/**` / `examples/09_embedded/simple_os/**` edits:** none
- **Canonical bug DB edits:** none (single-writer rule; dispositions recorded below)

---

## 1. `bound_u8_copy_unpacked_on_freestanding_and_wasm_2026-12-25` (P1)

### Recommended Disposition: `STAYS BLOCKED` (narrowed — 64-bit SimpleOS userspace repaired)

### Audit Findings
- Prior state (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:2520`): `freestanding_byte_copy_fn_v1()` only enabled packed `[u8]` copying (`rt_array_clone`) for `x86_64` `baremetal`/`none` kernels. All `simpleos` userspace targets, non-`x86_64` baremetal targets, and `wasm*` targets fell back to the 8x-memory word-per-byte loop (`rt_bytes_u8_at` + `rt_value_int_wide` + `rt_array_push`).
- Audited all SimpleOS userspace linkers and runtimes (`src/compiler/70.backend/backend/simpleos_native_symbols.spl`, `src/compiler/70.backend/backend/simpleos_native_linkers.spl`, `src/os/port/llvm/sysroot.shs`, `scripts/os/simpleos-sysroot-aarch64.shs`, `scripts/os/simpleos-sysroot-riscv64.shs`, `scripts/os/simpleos-sysroot-32.shs`):
  - **`x86_64-unknown-simpleos` userspace** links `libsimple_runtime.a` (= `libsimple_runtime_native.a`, cross-compiled from `src/runtime/runtime_native.c`) or `build/os/simple-core-simpleos/libsimple_runtime.a` (`src/runtime/simple_core/`).
  - **`aarch64-unknown-simpleos` userspace** links `libsimpleos_all.a` (cross-compiled `src/runtime/runtime_native.c` + optional `src/runtime/simple_core/`).
  - **`riscv64-unknown-simpleos` / `riscv64gc-unknown-simpleos` userspace** links `libsimpleos_all.a` (cross-compiled `src/runtime/runtime_native.c` + optional `src/runtime/simple_core/`).
  - **Contract verification against all 4 `freestanding_byte_copy_fn_v1()` invariants** in both `src/runtime/runtime_native.c` (`rt_array_copy` L14767, `rt_byte_array_new_len` L13331, `rt_array_set` L14421, `rt_array_push` L14444, `rt_bytes_u8_at` L15204) and `src/runtime/simple_core/` (`core_array_ops.spl:415`, `core_array.spl:647,942,1048,1707`):
    1. Defines `rt_array_copy` and growable `rt_byte_array_new_len` (no `__simpleos__` disable guards).
    2. Copies 1 byte per element when byte-packed (`RT_CORE_ARRAY_FLAG_BYTES` / `(flags & 8) != 0`) and 8 bytes per element when unpacked.
    3. No `2^20` element size cap (unlike x86_64 baremetal `rt_array_copy`).
    4. `rt_bytes_u8_at`, `rt_array_set`, and `rt_array_push` all read/write packed bytes cleanly; empty/nil sources are guarded by `freestanding_byte_copy_v1()` (`rt_array_len(source) > 0 ? rt_array_copy(source) : rt_byte_array_new_len(0)`), returning a fresh growable empty packed `[u8]`.
- **Remaining unactionable blockers in this repo (why bug `STAYS BLOCKED`):**
  1. **Frozen `ormastes/simple-os` baremetal kernel runtimes** (`examples/09_embedded/simple_os/arch/*/boot/` and `src/os/kernel/arch/*/` are `phase1_frozen` in `config/check/frozen_migrated_sources.sdn`): `arm64` copies slot-by-slot, `riscv64` stubs `rt_array_is_byte_packed` to `0`, `arm32`/`x86` stub `rt_array_clone` to trap, and `riscv32` lacks it. Must be fixed upstream in `ormastes/simple-os`.
  2. **32-bit SimpleOS userspace sysroots** (`scripts/os/simpleos-sysroot-32.shs` for `i686`/`arm32`/`riscv32`) currently ship libc-only `libsimpleos_all.a` and do not cross-compile `runtime_native.c` yet.
  3. **WASM targets** (`wasm32-*`, `wasm64-*`) have no `src/runtime` list/array runtime.
  4. **Post-bootstrap runtime execution**: booting an x86_64/aarch64/riscv64 SimpleOS userspace binary or kernel built by a self-hosted compiler containing this lowering change remains pending post-bootstrap QEMU qualification.

### Actionable Fix Landed
- `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`: enabled `"rt_array_copy"` in `freestanding_byte_copy_fn_v1()` for 64-bit SimpleOS userspace targets (`target_os == "simpleos"` and `target_arch` in `["x86_64", "aarch64", "riscv64"]`).
- `test/01_unit/compiler/mir/typed_u8_array_copy_lowering_spec.spl`: added lowering verification for `x86_64-unknown-simpleos`, `aarch64-unknown-simpleos`, `riscv64-unknown-simpleos`, and `riscv64gc-unknown-simpleos` (`rt_array_copy` + `rt_array_len` + `rt_byte_array_new_len`, no `rt_array_push` / `rt_array_clone`), added negative checks for 32-bit SimpleOS (`i686-unknown-simpleos`, `arm32-unknown-simpleos`, `riscv32-unknown-simpleos`), and verified non-`[u8]` element types (`[i64]`, `[u64]`, `[text]`) still use the loop on `x86_64-unknown-simpleos`.

### Passing Test Evidence (`>= 2` distinct existing `_spec.spl` paths)
1. `test/01_unit/compiler/mir/typed_u8_array_copy_lowering_spec.spl`: **7/7 PASS** (`outcome=OK`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`)
2. `test/01_unit/compiler/backend/u8_copy_widening_spec.spl`: **7/7 PASS** (`outcome=OK`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`)
3. `test/01_unit/compiler/mir/mir_target_context_spec.spl`: **1/1 PASS** (`outcome=OK`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`)

---

## 2. `text_index_char_compiler_codegen_switch_held_2026-11-03` (P1)

### Recommended Disposition: `STAYS BLOCKED` (hold valid per Fable Decision 2026-12-23; rule-neutral `eval_builtins.spl` prep landed)

### Audit Findings & Gate Criteria Status
Audited all 4 sequential prerequisite gates from Fable Decision 2026-12-23 (`doc/08_tracking/evidence/rel100_c21f_open_row_decisions_2026-12-23.md` §2 and blocker `blk_switch_not_written_20261225`):

| Gate | Requirement | Live Status at `e1fa8349f8` |
|------|-------------|----------------------------|
| **Gate 1** | Implement `rt_string_index_char` (returning `TAG_SPECIAL` char, aborting on OOB) in C runtime, pure-Simple `simple_core`, Rust runtime, and frozen SimpleOS runtimes (upstream `ormastes/simple-os` PR); wire the `50.mir` switch behind an opt-in env flag (default OFF). | **UNMET**: `git grep -l rt_string_index_char -- src/` = **0 files**; `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:9454-9462` still unconditionally emits `rt_index_get` -> `MirTypeKind.Opaque("str")` (intentionally pinned by `text_index_char_switch_readiness_spec.spl`). |
| **Gate 2** | Convert compiler build closure + acceptance apps + stdlib `text[i]` call sites to rule-neutral `char_at(i)` / `byte_at(i)` / `char_code_at(i)`. | **IN PROGRESS (partial)**: lexical guard `scripts/check/check-string-index-char-to-i64.shs` passes (**947 sites scanned, 0 string-indexed hits**), `lexer_struct.spl` and `hir_definitions.spl` are clean, and `eval_builtins.spl` is now converted in this PR. Upper-bound text-pattern census across `src/` still shows raw indexing comparisons (`src/compiler/`: 976 `[...] ==/!= "..."` lines, 222 `[...].to_i64/to_int/ord(` lines; `src/lib/`: 1068; `src/app/`: 1807 — includes array-of-text indexing, requiring typed check-only census in Gate 3). |
| **Gate 3** | Run check-only compilation of the build closure with the opt-in env flag ON and char-vs-text / `E-CHAR-INT-CONTEXT` / `E-CHAR-CONDITION` at error level; must report **0 errors**. | **UNMET**: depends on Gate 1 env flag + Gate 2 closure conversion. |
| **Gate 4** | Flip default in `50.mir` (invert readiness spec assertion), run `test/01_unit/language/text_index_ruby_semantics_spec.spl` natively on a switched Stage 3 binary (removing `@tag:in-development`), and pass Stage 4 fixpoint. | **UNMET**: must not flip global breaking codegen switch while Gates 1–3 are unmet (flipping early breaks Stage 3 -> Stage 4 self-hosting fixpoint). |

### Self-Contained Rule-Neutral Prep Landed
- `src/compiler/10.frontend/core/interpreter/eval_builtins.spl`:
  - `eval_int_parse_lenient` (formerly lines 57, 66): replaced `val sign_ch = t[i]` (`sign_ch == "-"` / `"+"`) and `val code = t[i].char_code_at(0)` with rule-neutral `t.char_code_at(i)` (`45` / `43` / `48..57`), eliminating 1-char text dependency and allocation while keeping identical behavior under both old and new `text[i]` rules.
  - `eval_builtin_call` (formerly line 93): replaced `val first = name[0]` with rule-neutral `name.char_at(0)`.
- `test/01_unit/compiler/held_verify/text_index_char_switch_readiness_spec.spl`: extended the regression guard test to pin `eval_builtins.spl` free of `t[i].char_code_at(0)`, `val sign_ch = t[i]`, and `val first = name[0]`.

### Passing Test Evidence (`>= 2` distinct existing `_spec.spl` paths)
1. `test/01_unit/compiler/held_verify/text_index_char_switch_readiness_spec.spl`: **6/6 PASS** (`outcome=OK`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`)
2. `test/01_unit/language/text_index_ruby_semantics_spec.spl`: **13/13 PASS** (`outcome=OK`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`)
3. `test/01_unit/compiler/hir/char_int_context_spec.spl`: **19/19 PASS** (`outcome=OK`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`)
4. `test/01_unit/compiler/interpreter/todo_builtin_spec.spl`: **1/1 PASS** (`outcome=OK`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`)
5. `test/01_unit/compiler/interpreter/cast_numeric_parity_spec.spl`: **4/4 PASS** (`outcome=OK`, `failed=0`, `skipped=0`, `blocked=0`, `dropped=0`)
6. `scripts/check/check-string-index-char-to-i64.shs`: **PASS** (`947 site(s) scanned, 0 string-indexed hits, control hit OK`)

---

## Summary Table

| Bug ID | Severity | Action Taken | Recommended Disposition | Passing Specs |
|--------|----------|--------------|-------------------------|---------------|
| `bound_u8_copy_unpacked_on_freestanding_and_wasm_2026-12-25` | P1 | Verified 64-bit SimpleOS userspace runtimes (`runtime_native.c` + `simple_core`); enabled packed `rt_array_copy` in `freestanding_byte_copy_fn_v1()` for `x86_64`/`aarch64`/`riscv64-unknown-simpleos`; added lowering tests | `STAYS BLOCKED` (narrowed to frozen `simple-os` baremetal runtimes, 32-bit SimpleOS sysroot, WASM runtime) | 3 specs (15/15 PASS) |
| `text_index_char_compiler_codegen_switch_held_2026-11-03` | P1 | Audited all 4 Fable Decision 2026-12-23 gates + live census; converted `eval_builtins.spl` (`eval_int_parse_lenient` & `eval_builtin_call`) to rule-neutral `char_code_at`/`char_at` + pinned in readiness spec | `STAYS BLOCKED` (Gates 1–4 unmet; do not flip global codegen switch) | 5 specs (43/43 PASS) + lexical guard PASS |
