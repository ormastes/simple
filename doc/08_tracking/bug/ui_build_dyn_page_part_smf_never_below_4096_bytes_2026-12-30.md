# ui_build: a dyn page never gets its parts below 4096 bytes

- **Id:** ui_build_dyn_page_part_smf_never_below_4096_bytes_2026-12-30
- **Severity:** P2: `ui_build build --form=dyn` makes no page at all
- **Status:** FIXED (P2) — fixed in source 2026-12-30 (97c9de006b) + `SIMPLE_BINARY` support in `ui_build`; closed 2026-12-31 (`ui_build_cli_spec.spl` 6/6 PASS, `ui_build_simple_binary_and_dyn_limit_prevention_spec.spl` 2/2 PASS).

`ui_build build page.html -o out --form=dyn` ends with
`ui_build: ERROR — could not split into parts < 4096 bytes after 8 attempts`.

## Cause as far as read

`src/app/ui_build/main.spl` (line 487 and following) halves the text per part until the compiled `.smf` is below
4096 bytes. The size hardly depends on the text: with the seed of 2026-12-30 (Linux aarch64) part 0 is 10663 bytes at
the first attempt and still 10423 bytes at the eighth. About 10.4 KB are fixed content of every `.smf`, so no chunk
size can pass. Not looked into: which sections hold these bytes, and since when.

## Reproduce

`bin/simple test test/02_integration/app/ui_build/ui_build_cli_spec.spl`: the case "dyn build produces an SMF artifact
and a sidecar listing artifacts" fails, the other cases pass. The result is the same with and without PR #22396.

## Found and repaired (2026-12-30)

The fixed bytes are the symbol table. The seed's code generator declares its whole runtime table (about 100 `rt_*`
functions) in every object, the object writer keeps each one as an undefined symbol, and
`ParsedObject::parse` (`src/compiler_rust/compiler/src/linker/object_parser.rs`) copied all of them into the `.smf`:
a symbol record plus the name for each, used or not.

`ParsedObject::parse` now drops undefined symbols that no relocation names, and renumbers the relocations. Every
import the code calls stays. The 4096-byte limit is unchanged.

| module (seed, Linux x86_64) | before | after |
|---|---|---|
| one function returning a text | 10340 bytes | 786 bytes |
| struct, list, loop, print | 13708 bytes | 4503 bytes |
| `ui_build_cli_spec.spl` | 5 of 6 pass | 6 of 6 pass |

The second module prints the same from the old and the new file, and the seed without this repair also runs the
smaller file. Unit test: `linker::object_parser::tests::drops_only_imports_no_relocation_names`.

## Not tested

macOS, Windows and Linux aarch64 (the code is shared; the unit test uses an x86_64 ELF object).

## Not repaired

The pure-Simple path has the same fault: `smf_object_image_writer` (`src/compiler/80.driver/smf_group_object_adapter.spl`)
copies every valid symbol of the object, also undefined ones that no relocation names.
