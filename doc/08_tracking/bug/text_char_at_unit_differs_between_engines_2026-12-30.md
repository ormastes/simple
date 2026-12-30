# text.char_at(i): the engines disagree on the unit, and so do the documents

- Status: verification_pending (code, seed specs, and C-runtime selfcheck verified; pure-Simple native stage-2 end-to-end verification pending fresh stage-2 binary). Severity: P1. Date: 2026-12-30.

## Owner Decision (2026-12-30)

`text.char_at(i)` counts **Unicode characters (code points)** across ALL engines,
matching `len()`, `s[i]`, `s[a:b]`, the Rust seed/JIT, and both contract specs
(`"h\u{e9}llo".char_at(1) == "\u{e9}"`, `"h\u{e9}llo".char_at(4) == "o"`).
Negative and out-of-range indices return `""` (never `nil`, never a panic).
Non-text receivers stay `nil` in `rt_string_char_at`.

## Fix Applied

- Self-hosted native MIR (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`, `try_lower_text_char_at_v1`): routes both hosted and freestanding/SimpleOS targets through `rt_string_char_at` with tagged receiver normalization (`ensure_tagged_str`), removing hosted `spl_str_slice`.
- C runtime (`src/runtime/runtime_native.c`), freestanding C runtime (`src/os/kernel/arch/riscv64/boot/freestanding_runtime.c`), and Simple twin (`src/runtime/simple_core/core_string.spl`): switched `rt_string_char_at` to code-point indexing matching `rt_string_chars`, with ASCII fast path (`spl_core_string_is_ascii` / `text_bytes_ascii`), returning `""` on negative/OOB and `nil` only for non-text receivers.
- Both self-hosted interpreters (`src/compiler/10.frontend/core/interpreter/_EvalOps/access_literal_assign_eval.spl`, `src/compiler/70.backend/backend/interpreter_control.spl`): replaced byte-indexed `s.substring(idx, idx + 1)` with explicit UTF-8 code-point stepping returning `""` on negative/OOB.
- Updated `src/runtime/test/rt_freestanding_utf8_raw_index_qemu_probe.c` and `test/01_unit/compiler/50.mir/freestanding_text_char_at_and_split_lines_spec.spl`.
- Audited byte-offset `.char_at(` callers in `src/` (all 12 `byte_len()`-only files + 126 mixed files); migrated 14 files pairing `.char_at(byte_idx)` with `byte_len()`/`index_of()`/`find()` to byte-space `substring(i, i + 1)` / `byte_at(i)` (or `s.len()` for the code-point loop in `erp_bridge.spl`).
- Updated `doc/04_architecture/adr/ADR-005-text-index-yields-char.md` and `doc/05_design/language/text/text_len_counts_characters_2026-11-07.md`.
- Note on Rust seed `rt_string_char_at` (`src/compiler_rust/runtime/src/value/collections.rs:7622`): already code-point indexed with `""` on forward OOB and `NIL` on non-text; still uses Python-style negative indexing returning `NIL` below `-char_count`. Seed interpreter (`interpreter_method/string.rs`) already returns `""` on both negative and OOB.

## Follow-up (2026-12-30)

- C `rt_at` on text gives nil out of range again (Rust `rt_at` still gives `""`), and `text.at(i)` in the self-hosted interpreter counts characters.
- Four callers were still wrong after a non-ASCII character: editor JSON strings, the svim word under the cursor, columns in the Simple language extension, and the Outlook form encoder, which wrote decimal escapes.
- Specs with non-ASCII text for the migrated callers: `test/01_unit/lib/common/text_char_at_byte_offset_callers_spec.spl`, `test/01_unit/app/text_char_at_byte_offset_app_callers_spec.spl`.

## Remaining Verification

- Pure-Simple native stage-2 end-to-end verification of `text.char_at(i)` on multi-byte UTF-8 and negative/OOB requires a fresh stage-2 binary built from this change.
