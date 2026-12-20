# `[u64].first() ?? d` returns `d` when the real element is 3 — JIT only

- **Filed:** 2026-11-03
- **Status:** FIXED (`e6225c96435`; bug_db row `fixed`). Was: silent wrong result on the Cranelift JIT.
- **Severity:** P3 (single value, easy to miss)
- **Class:** same as `coalesce_optional_accessor_sentinel_value_eaten_jit_2026-08-17` (fixed for i8..i64/u8..u32).

`optionalize_array_accessor` (`src/compiler_rust/compiler/src/hir/lower/expr/helpers.rs`) excludes `u64`
elements because u64 boxing differs from the BoxInt family. `var us: [u64] = [3, 7]; (us.first() ?? 9)`
gives 9 on the JIT (interpreter: 3); identical on the deployed seed before the fix.
Fix: give u64 a tagged `T?` path (rt_value_u64 box/unbox) in the same helper.
Probe note: `test/01_unit/compiler/codegen/probe_coalesce_sentinel_collision_jit.spl` (comment, unasserted).

## Triage 2026-12-06 (lane p3d) — header synced with bug_db

`e6225c96435` "fix(seed): preserve u64 optional array accessors on JIT" adds the
u64 path to `optionalize_array_accessor` (`helpers.rs:333-365` at
`fe9d5e01b9c`: `$optional_u64_accessor` temp, `rt_value_as_u64` /
`rt_value_u64`). `bug_db.sdn` already records this id as `fixed`; only this
header was stale.
