# A damaged flat pool with a wrong index crashes while its module is rebuilt

- **Id:** damaged_flat_pool_index_crashes_rebuild_2026-12-31
- **Severity:** P3
- **Status:** fixed

`build_module_from_flat_pool_blob` promises None for a blob it cannot use. A blob with all its lines, but with one number
changed, stops the process instead: "array index out of bounds: index is 11 but length is 2".

A cache cell is checked by digest before this, so it needs a cell that was written damaged.

Measured 2026-12-31 on linux aarch64 in the interpreter: the same crash before PR #22538 (59f854e162e) and after it
(b3735a59c72). Which pool holds the number is not known. Native code was not run.

## Reproduce

Save as `build/damaged_index.spl` and run `bin/simple run build/damaged_index.spl`. It prints "calling" and then the error;
after a repair it prints "refused=true". Line 696 belongs to codec `spl-flatpool-v21-join-point-names-v1`.

```simple
use compiler.frontend.core.flat_pool_codec.{FLAT_POOL_CODEC_VERSION}
use compiler.frontend.flat_ast_bridge.{parse_and_build_module_scoped, flat_pool_capture_arm, flat_pool_capture_take, build_module_from_flat_pool_blob, flat_pools_restore_all}

fn dump_of(src: text, path: text) -> text:
    flat_pool_capture_arm()
    val _m = parse_and_build_module_scoped(src, path, false)
    flat_pool_capture_take()

val A = "@lock_level(3)\nfn locked() -> i64:\n    1\n\nstruct P:\n    x: i64\n    y: text\n\nenum Colour:\n    Red\n    Blue(i64)\n\nimpl P:\n    fn sum(k: i64) -> i64:\n        self.x + k\n\nfn alpha(a: i64, b: text) -> i64:\n    var s = 0\n    for i in 0..a:\n        s = s + i\n    match a:\n        case 1: return 2\n        case _: return s\n"
val B = "struct Q:\n    z: f64\n\nfn beta(n: i64) -> i64:\n    if n > 2:\n        return n * 3\n    n\n"

fn main():
    val ls = dump_of(A, "src/a.spl").split("\n")
    var out: [text] = []
    var j = 0
    for l in ls:
        if j == 696: out.push("0")
        else: out.push(l)
        j = j + 1
    print "calling"
    val r = build_module_from_flat_pool_blob(out.join("\n"), A, "src/a.spl")
    print "refused={r.is_none()}"
```

Repair: check the indexes of the restored pools before `flat_ast_to_module` uses them, and refuse the blob if one is outside
its pool.

## Resolution (2026-12-31)

- **Root cause:** Line 696 of `spl-flatpool-v21-join-point-names-v1` is `stmt_body_offsets[7]` (value `2`, mutated to `0`), which redirected `STMT_MATCH` to slice `[11, 3]` from `stmt_body_flat` instead of `[0, 1]` and index `arm_pattern` (length `2`) at `11`.
- **Fix (commit `bf9b578a99438ba27a0d4d37b0afa78dac5eaa62`):** Added O(N) per-family validation across all 8 flat-pool families (decl/arm/elif, expr/asm_arm with all non-match `expr_args`, empty `expr_stmts` on non-container tags, `expr_tag` upper bound, and `EXPR_SLICE` `extra >= 0`, stmt, type/span/token/symbol/unit/wrapper with non-colliding `#oob_named_` sentinel preserving `struct named_0`, parser, extend, pending, lock_level), tag-aware cross-pool validation with `arm_pattern` reachability rejecting `EXPR_MATCH`/`EXPR_ASM_MATCH` and unified 3-color DFS cycle detection in `flat_pools_restore_reader_v1`, defense-in-depth guards in `expr_get`/`cw_declare_pattern`/accessors, and full 8-family pool reset on every refusal path including codec version mismatch.
- **Verification:** Reproducer prints `refused=true` with exit 0; `test/01_unit/compiler/frontend/damaged_flat_pool_index_repro_spec.spl` (2/2) and `test/01_unit/compiler/frontend/flat_pool_index_bounds_prevention_spec.spl` (9/9) pass in both interpreter and JIT modes on `simple.837e5e97`, existing flat-pool/bridge specs pass, and Carbon library pack check reports `version_bump_required: 0`.
