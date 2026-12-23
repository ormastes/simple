# A register name in inline assembly reaches LLVM as the text `{name}`

**Status:** OPEN (P2), found 2026-12-23.

`{{` in a text literal is one brace and starts no interpolation, so `"{{name}}"` prints `{name}`, not `{eax}`. The seed and rc.78 (native) print
the same. A search over `src`, `scripts`, `examples`, `tools` and `test` found these places where the value is meant:

| place | gives | meant |
|---|---|---|
| `src/compiler/70.backend/backend/mir_to_llvm_helpers.spl:100` | `{name}` | `{eax}` (**repaired** in Lane C35 via `r"{" + name + r"}"`) |
| `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl:1232` | `{name}` | `{eax}` (**repaired** in Lane C35 via `r"{" + name + r"}"`) |
| `src/compiler/70.backend/arch_rules.spl:158` | `pc{pred_str}` | `pc{` + predicate + `}` (**repaired** in Lane C35 via `"pc" + r"{" + pred_str + r"}"`) |
| `src/app/ffi_gen.specs/*.spl`, 13 files, 138 lines | `{NL}` in generated Rust | a brace and a new line (**repaired** in Lane C33 via `" + r"{" + "{NL}` with `test/01_unit/app/ffi_gen/specs_brace_newline_spec.spl`) |

`AsmLocation.RegSpec` is what the front end makes of a named register (`_FlatAstBridge/convert_nodes.spl:873`). The results were read and
rendered in a small program. No inline assembly was compiled, and `ffi-gen --gen-intern` was not run.

Repair: `"{" + "{name}" + "}"` (or `r"{"` + `"{...}"` to avoid `W-STR-BRACE-001`), with a spec that reads the constraint text of a named register. Verified by `test/01_unit/compiler/backend/backend_brace_interpolation_spec.spl`.

Remaining open follow-up found during the Lane C35 scan (kept `OPEN`):
- `src/compiler/70.backend/backend/arm_asm.spl:89`: `line.replace("{{i}}", regs[i])`
- `src/compiler/70.backend/backend/riscv32_asm.spl:102`: `line.replace("{{i}}", regs[i])`
- `src/compiler/70.backend/backend/riscv_asm.spl:123`: `line.replace("{{i}}", regs[i])`
- `src/compiler/70.backend/backend/x86_asm.spl:134,136`: `line.replace("{{i}}", input_regs[i])` / `output_regs[i]` (also collides input and output numbering)
