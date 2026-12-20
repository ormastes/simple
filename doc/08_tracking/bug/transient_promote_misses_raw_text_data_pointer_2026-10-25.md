# Transient promotion misses texts held by their untagged data pointer (2026-10-25)

**Status:** FIXED — projected from `bug_db.sdn` status `verified` on 2026-12-11; this record had no Status line.

## Symptom
Phase 3 Stage 3 (`S/r27/stage3/simple.pu6`), hello world, worker AND in-process
route: `phase 3 FAILED ... HIR lowering error in src/app/zz_r27_t/h.spl:
unresolved name: =0 task_done=1 task_total=6 elapsed_ms= at :0:0`. The
identifier text is bytes of a later `[build]` progress line.

## Root cause
1. **Real bug (compiler/codegen):** `expr_get_str` (`src/compiler/10.frontend/core/_AstExpr/accessors.spl:207`)
   returns an UNTAGGED `char*` into a transient `RtCoreString`'s data
   (Stage-2-compiled text decode via `rt_interp_cstr`): gdb at its `ret`
   showed x0 = `0x...d700`, x2 = `0x...d6f0` (the string header, magic
   `STR1`, reserved=2 TRANSIENT, len 5, "print"). ParserModule fields store that
   raw pointer.
2. **Why it frees:** `rt_core_transient_classify` (runtime_native.c) only knows
   tagged heap values and raw allocation bases, so the word classifies as "not
   heap" and promotion silently skips it (no refusal, so
   `SIMPLE_TRANSIENT_PROMOTE_DEBUG` prints nothing). A hardware watchpoint on
   the "print" string header fired in `free()` from
   `rt_transient_array_scope_end <- driver_end_transient_parse_scope <-
   parse_full_frontend_selected_v1`.

## Workaround (this change, runtime C)
`rt_core_transient_classify`: an untagged word `w` whose `w - offsetof(RtCoreString, data)`
is a REGISTERED transient, non-shared `RtCoreString` classifies as that
string. Membership (`rt_core_is_registered_immortal_ptr`, a pointer-only hash
lookup) is checked before any dereference, so an arbitrary aligned word is never
read. Tagged with `@workaround`.

Evidence: `src/runtime/test/rt_transient_heap_scope_selfcheck.c`
`check_raw_text_data_pointer_promotes` fails on the unpatched runtime
("text reached only by its data pointer survives") and passes patched. Evidence build: the capsule flag set incl. `-DSIMPLE_RUNTIME_MEMORY_OWNER=1 -DSIMPLE_CORE_C_STANDALONE=1` (S/r27/bp/rt/flags.txt); the non-OWNER `#else` arm is structurally covered but not run. Stage 3
hello world then passes HIR lowering (post-lowering count=0) and stops at the
next blocker (hc_enc_hir_module SEGV).

## Open
- Compiler fix: text values read from arrays/dicts must stay tagged handles
  (no raw `char*` in stored struct fields). Takes effect once Phase 3 rebuilds itself.
- Rust runtime twin (`src/compiler_rust/runtime/src/value/collections.rs`
  `rt_transient_heap_promote` walker) has no equivalent rule. No new `rt_*`
  symbol is added, so the dual-implementation ratchet does not change; parity
  for the Rust lane is a follow-up.
- Perf cost (review P1, recorded not fixed): every untagged word above
  0x10010 reached by the classifier (tagged ints and raw pointer words) now
  takes `rt_core_immortal_registry_acquire` plus a hash probe where it used
  to return 0 in O(1). Classification runs per word of every promoted graph at
  each parse-scope end, and registry contention is already a named cost on
  release (c2270c8068f). Follow-up: a cheap pre-filter (registry non-empty /
  string address range) before the probe, or remove the workaround once the
  compiler fix lands. Not measured here.
- Selfcheck gap (review P2): the negative case does not exercise an int whose
  bits equal a live string's data address, nor the shared/non-transient
  `return 0` arm.

## Update 2026-11-03 (comp-transtext): recognizer, not workaround
The inline `@workaround` block in `rt_core_transient_classify` is replaced by a
named recognizer `rt_core_transient_text_data_pointer` (runtime_native.c) with
cheap rejects first (tag/size/alignment, empty-and-unfrozen registry) which also
addresses the recorded perf follow-up; registry membership is still checked
before any header read. The Simple twin (`transient_classify` in
`src/runtime/simple_core/core_memory.spl`) now has the same rule. Spec:
`test/01_unit/runtime/transient_text_data_pointer_twin_spec.spl` (3/3 pass).

## Verification update, 2026-12-01

The canonical Linux x86-64 core-C capsule passed all 76 checks in [#13283](https://github.com/ormastes/simple/pull/13283).
`rt_transient_heap_scope_selfcheck.c` completed with zero failures using the
capsule flags. In `check_raw_text_data_pointer_promotes`, a raw holder
promoted an untagged text data pointer and the text survived scope release
with its bytes intact. The owner-identity assertions also passed.
The capsule manifest SHA-256 is `b3f327d19dfa4127a3d2743030f39b69e10445addcd1431c026be04ded8d3677`.

Stage 3 Hello after a Phase 3 rebuild remains pending. The codegen root
cause (untagged `char*` stored in fields) and the Rust runtime twin remain
open follow-ups.
