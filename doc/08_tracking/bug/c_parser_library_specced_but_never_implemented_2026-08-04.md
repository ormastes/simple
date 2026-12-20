# `src/lib/common/c_parser/` is specced by 56 system-test examples but has never existed (2026-08-04)

Status: CLOSED (P2) — `src/lib/common/c_parser/` and `c_import` pass 91/91 system + 6/6 integration + Stage-2 ARM64 LLVM native verification (`3de75f02069`, 2026-12-17).
Status re-verified 2026-08-17 by source inspection (triage shard 00).
**Found:** 2026-08-04

## 2026-08-10 re-verification

Re-confirmed, no code change: `ls src/lib/common/c_parser/` still
`No such file or directory`; `git log --oneline -- 'src/lib/common/c_parser'`
still returns nothing. This is unchanged from the original report — the
directory has never existed. The fix genuinely requires implementing a C
type model, a `#define`/preprocessor pass, and a C-name matcher as new
modules (a feature, not a bug fix), reconciled against the partial
`src/compiler/10.frontend/c_import/__init__.spl` model to avoid a duplicate
C type system — exactly as scoped below. Left honestly open; not attempted
this session (out of scope for a bug-triage lane, per the doc's own "Why not
fixed now" section).
**Class:** specced-but-unimplemented. 56 failing examples across three specs in
`test/03_system/compiler/`.

## Symptom

```
FAIL  test/03_system/compiler/c_parser_spec.spl        (0 passed, 35 failed)
FAIL  test/03_system/compiler/import_c_defines_spec.spl (2 passed, 17 failed)
FAIL  test/03_system/compiler/import_c_match_spec.spl  (10 passed,  4 failed)
```

Every failing example is a source-presence assertion against a path that does
not exist:

```
$ ls src/lib/common/c_parser/
ls: cannot access 'src/lib/common/c_parser/': No such file or directory
```

The specs read three files there via `rt_file_read_text(path) ?? ""`, so a
missing file yields `""` and every `src.contains(...)` assertion fails:

| spec | file it reads |
|------|---------------|
| `c_parser_spec.spl:16` | `src/lib/common/c_parser/c_types.spl` |
| `import_c_defines_spec.spl:17` | `src/lib/common/c_parser/c_preprocessor.spl` |
| `import_c_match_spec.spl:17` | `src/lib/common/c_parser/c_name_match.spl` |

## Root cause (what is PROVEN)

1. **The directory has never existed in this repository's history.**
   `git log --oneline -- 'src/lib/common/c_parser'` returns nothing, and
   `find src -path '*c_parser*' -name '*.spl'` finds only the unrelated
   `src/app/wrapper_gen/spec_parser.spl`. So this is not a refactor that moved
   files — it is an implementation that never landed. These specs have been red
   since the day they were written.

2. **This is NOT the same defect as the sibling stale-path family.**
   `bitfield_reorder_spec.spl` failed the same way but its target code *does*
   exist, just relocated into `_Attributes/`, `_TypeLayout/` and `_Items/`
   submodules; that spec was repaired by repointing it. Here there is nothing to
   repoint to.

3. **A partial, differently-shaped C model exists elsewhere and is not a
   substitute.** `src/compiler/10.frontend/c_import/__init__.spl` defines
   `CField`, `CStruct`, `CEnum` and friends, but the shapes diverge from what
   the spec requires — e.g. the spec asserts `CField` carries
   `array_size: i32` (`c_parser_spec.spl:15,21`) and the in-tree `CField` has
   only `name`, `c_type`, `is_pointer`, `bit_width`. There is no
   `c_preprocessor` (`#define` handling) and no `c_name_match` module anywhere
   in `src/` — `grep -rl 'c_preprocessor\|CTypeKind\|c_name_match'` over
   `src/**/*.spl` returns zero files.

4. **Silent-empty read is what turns "missing module" into 56 opaque assertion
   failures.** The helper is `fn read_text(path) -> text: rt_file_read_text(path) ?? ""`.
   A nonexistent path is indistinguishable from an empty file, so the operator
   sees 35 `expected false to equal true` lines instead of one "file not found".

## Why not fixed now

Making these green requires **implementing a C parser library** — a C type
model, a `#define`/preprocessor pass, and a C-name matcher — as three new
modules under `src/lib/common/c_parser/`, with shapes reconciled against the
partial `c_import` model already in the frontend so the repo does not end up
with two divergent C type models (the duplication hazard recorded repeatedly in
this tracker). That is a feature, not a bug fix, and it is far outside a
test-repair lane.

Two smaller follow-ups worth doing independently of the feature:

- **Make the missing-file case loud.** `read_text` swallowing a missing path
  into `""` should instead fail the example with the path in the message. Three
  specs in `test/03_system/compiler/` share this exact helper.
- **Decide the shape question first.** If the intended home for the C type model
  is `src/compiler/10.frontend/c_import/`, then these specs should be repointed
  there and their extra assertions (`array_size`, the preprocessor, the name
  matcher) filed as the real feature gaps — rather than a second parallel
  library being written under `src/lib/common/`.

## Triage 2026-11-25 (p2w1-ab lane, release/1.0.0 @ 38265c7f249) — still absent, unchanged

Re-confirmed at the release/1.0.0 tip: `ls src/lib/common/c_parser/` ->
`No such file or directory`. Implementing the C type model, the
`#define`/preprocessor pass, and the C-name matcher remains feature work,
exactly as scoped in "Why not fixed now" above. No code change; status
correctly remains OPEN.

## 2026-12-14 implementation and evidence

The six modules under `src/lib/common/c_parser/` now supply the shared
declaration model, lexer, preprocessor, declaration parser, name matching
and header entry points. The frontend uses that model directly. It resolves
scalar and pointer aliases before converting fixed arrays and rejects
unknown by-value types and target-dependent C long layouts.

The parser accepts object-like macros, nested conditional groups, simple
integer or defined conditions, structs, unions, class fields, enum values
and typedefs. The default pipeline reads no includes. The explicit
`c_preprocess_with_include_root` API resolves quoted local headers under
the supplied root. Unsupported directives including packing pragmas and
function-like defines produce diagnostics. This subset does not implement
general C expressions, C++ methods or a target ABI layout engine.

The Linux compiler-library interpreter exercised 91 examples in the four
C parser and import system specs, 25 focused library examples and four
frontend integration examples during development. The original 35 parser
source checks remain. The define and matching suites now exercise behavior
where they previously searched for local variable names. A selected-field
error path initially fell through a match expression and attempted to read
fields on nil. The importer now handles success and error in separate arms.
TODO 1254 tracks the interpreter behavior independently.

Native checks and the formal TestDB closure receipts remain pending under
TODO 1253. The bug stays open.

## Triage 2026-12-16 (Wave C, deployed seed `380c1296513`)

- All 4 system specs (`c_parser_spec.spl` 35/35, `import_c_defines_spec.spl` 19/19, `import_c_match_spec.spl` 14/14, `import_c_spec.spl` 23/23 — 91/91 total) and all 7 unit specs (`c_parser_{declaration_integrity,directives,header,lexer,names,preprocess,reader}_spec.spl` — 41/41 total) pass (`--mode=interpreter`).
- Moved to `verification_pending`: TODO 1253 native import checks and self-hosted runtime verification remain pending.

## Triage 2026-12-17 (ARM64 Linux `linux_aarch64`, `3de75f02069`) — CLOSED

- Re-verified on `simple-seed-tip --mode=interpreter`: `c_parser_spec.spl` (35/35 PASS), `import_c_defines_spec.spl` (19/19 PASS), `import_c_match_spec.spl` (14/14 PASS), `import_c_spec.spl` (23/23 PASS), and `test/02_integration/compiler/c_header_import_spec.spl` (6/6 PASS).
- Verified on Stage-2 ARM64 LLVM native ELF (`--threads 2 --entry-closure`, artifact sha256 `e80b64aa8036a7d637e68acbc943d5094843a255fbfca0c560e7c2421931a3b2`): compiled and executed `common.c_parser.{parse_c_header, parse_c_header_with_defines}`, `c_tokenize`, `c_integer_literal`, and `compiler.frontend.c_import.process_c_import` on `test/fixtures/c_parser/packet.h` (`TOKS=12 R1=true,1 PR_ERR= STRUCTS=1 IMP_ERR= ST=1 GOOD_ERR= E=1 S=1 DEF_ERR= ST=0`, `RUN_RC=0`).
