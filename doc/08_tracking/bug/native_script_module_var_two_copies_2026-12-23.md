# Native: a script's top-level code and its functions use two copies of a module var

Status: VERIFICATION PENDING (fixed in source by `16cc103ecc3` / `edcf277f526`; awaiting rebuilt Stage 2 / RC `native-build` verification).

```simple
var counter = 0
var log: [i64] = []

fn show() -> text:
    "fn:{counter},{log.len()}"

fn bump():
    counter = counter + 5
    log.push(1)

counter = counter + 1
log.push(4)
print "top={counter},{log.len()} {show()}"
bump()
print "after bump top={counter},{log.len()} {show()}"
```

Measured on 2026-12-23 (linux_aarch64, seed `471f3e4839dc`, rc.78):

| Lane | first line | second line |
|---|---|---|
| seed interpreter, rc.78 `run` | `top=1,1 fn:1,1` | `top=6,2 fn:6,2` |
| rc.78 native-build (LLVM) | `top=1,1 fn:0,0` | `top=1,1 fn:5,1` |

With `fn main` around the top-level code, native is right.

Probable cause, from reading: a file without `fn main` gets a synthetic `main`,
and `module_assembly.spl` replays each top-level `var` in it as a local, beside
the module constant. The interpreter sends the replay to the module variable
(`stage2_spec_closure_module_global_write_lost_2026-12-15.md`); that repair left
the native lanes as they were.

Every spec is such a file, so this blocks the module variable as the replacement
for a write from a colon block in native code
(`colon_block_write_to_enclosing_local_differs_by_lane_2026-12-23.md`).

## Verification (2026-12-23, Lane A10, linux_aarch64, `267ba128d6a`)

Already fixed in source by `16cc103ecc3` (with `edcf277f526`):
- `test/01_unit/compiler/mir/script_module_var_one_copy_spec.spl`: 16/16 PASS (tip seed `471f3e48...`, HIR interpreter + LLVM IR compiled with clang and executed).
- Exact reproducer above via tip seed `-c`: `top=1,1 fn:1,1` / `after bump top=6,2 fn:6,2` (rc 0).
- Remaining gate: rerun the exact reproducer with a rebuilt Stage 2 / RC `native-build` binary containing `16cc103ecc3`.
