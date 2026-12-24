# `compile -o x.smf` drops relocations and data: the file cannot run

**Status:** VERIFICATION PENDING (P1)

- Severity: P1 (blocks the SDK: `simple smf-run hello.smf` must print)
- Found: 2026-12-24, lane rel100-smf-run
- Evidence: `rel100-sdk-out-20261222/baseline-20261223/smf-run-crash/`

## Cause

`collect_smf_bytes` (`src/compiler/80.driver/driver_aot_smf_output.spl`) took
the default mode `code_only` (`src/compiler/00.common/driver_compile_options.spl`),
and `generate_smf_with_options` wrote the bytes of `.text` with one symbol
`main` at offset 0. The object's relocations, `.rodata` and `.data` were
dropped without a word. Any call, string constant or global was left as zero
displacement, so the program crashed or ran the wrong code. Several modules
were concatenated the same way.

A second gap made even a complete file unrunnable: the pure-Simple loader
resolved symbols only among those the SMF defines, so no `rt_*` call could
ever bind (`module_loader_compat.spl`, "Unresolved symbol at index").

## Fix

- Default mode `object_image`: `smf_object_image_from_bytes_v1`
  (`src/compiler/80.driver/smf_group_object_adapter.spl`) carries every
  allocated section, symbol and relocation of the ELF64/COFF object through
  the canonical `SmfWriter`, with `note.deps`, `.simple_meta`, the driver
  manifest, launch metadata and the header source hash. What SMF cannot carry
  is a compile error naming the module and the symbol.
- `code_only` stays for explicit callers and refuses an object whose code has
  relocations.
- Loader: `src/compiler/99.loader/smf_image_exec.spl` maps one image (code and
  call veneers RX, GOT and read-only data R, data RW), relocates it in a byte
  array with bounds checks, and resolves undefined symbols only through the
  generated table `src/runtime/runtime_alloc_observer.c`
  (`scripts/check/check-smf-host-symbol-table.shs`).

- Several modules: the writer links the module objects (one definition per
  global name, a weak one yields to a strong one, two strong definitions are
  an error naming the symbol and both modules). The loader runs the
  `__module_init*` functions in name order before `main`, as the native entry
  does.
- Jump tables: read-only relocations against a code section symbol are kept
  (ELF; a COFF code section anchor is still an error).
- The image carries a `note.image` section. The loader refuses an SMF without
  it ("this SMF holds code only"), so a file written by an older compiler is
  an error and never runs with its relocations missing.
- The Both-output cache copy of a multi-module native build is not written
  (it would hold every object in memory on each build).

## Open

- Mach-O hosts keep the code-only payload (a warning says it cannot be run).
- aarch64, COFF/Windows: see the header of `smf_image_exec.spl`.
- No dependency order between module initializers (same as the native entry).
- Program arguments are not forwarded to a loaded `main`.

## After review of 98db7ccfbc3

a module without main is written as an image without an entry (library module) instead of being refused, and simple_smf_run refuses to RUN it (the file defines no main). Library readers tried with the same module in both layouts (pub fn three, pub fn four): native-build --emit-shared and native-build -o on the .smf stop at SCV-E-ADMISSION extra-root-admitted-nothing for both, before any SMF reader runs, so that path tests nothing. The dynsmf reader (src/os/smf/smf_dynlib.spl, smf_dlopen_admitted under the seed) refuses both: the old code-only file with smf target mismatch: platform 17 arch 97, the new one with section 0 escapes admitted bytes (smf_dynlib_validate_sections refuses a section of size 0 or out of range; which of the two was not analysed). smf_artifact_has_export is false for three, four and main in both. So no library reader loaded the old layout, and none loads the new one yet; making the object image acceptable to the dynsmf validator is open. The loader now checks the architecture always and the platform before a run. Harness: PASS, 23 checks, 14 programs (new: sha256 through std, rt_any_lt, library module, wrong-architecture file).
