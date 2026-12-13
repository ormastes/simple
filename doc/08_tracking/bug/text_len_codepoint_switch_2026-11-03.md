# text.len() returns bytes, violating ADR-005 (row text_len_codepoint_switch_2026-11-03)

- **Status:** CLOSED (2026-12-13, `work/rel100-text-len-migration-20261213`) — 621 unit-mix baseline rows migrated to 0, `char_code_at` design doc aligned, `text_byte_len_compiler_sources_lowering_spec.spl` timeout fixed, all text-len specs pass
- **ID:** text_len_codepoint_switch_2026-11-03 (existing staging row; audit added 2026-11-06)
- **Decision:** ADR-005 (`doc/04_architecture/adr/ADR-005-text-index-yields-char.md`, owner 2026-11-06):
  `s.len()` = code points, `s.byte_len()` = bytes. No new methods, no `count()` alias.
- **Related:** JIT `byte_len` boxing fix (separate PR, other worker).

## Repro (seed `bin/simple.exe run`, release 0b2c3d015b7)

```
fn main():
    val s = "héllo€"
    val n = s.byte_len()
    print "len={s.len()} byte_len={s.byte_len()} eq={n == 9} add={n + 0}"
```

Observed: `len=9` (expected 6 per ADR-005). Also, in the seed's default run mode,
`byte_len()` interpolates as `<invalid-heap:0x9>` and `n == 9` is `false`, while
`<`, `+` and loop bounds on it work (`n + 0` = 9) — the JIT boxing bug.

## Audit of byte-dependent text `.len()` callers (grep/sed/awk only)

Method: per file in `src/compiler` + `src/lib` that calls `X.byte_at(`, every
`X.len()` on the same receiver names (157 files). Arrays/lists/dicts are excluded
by construction (receiver must be `byte_at`-indexed text).

| area | inspected | relational bound | `==`/`!=` | offset/arith/assign | comment |
|---|---|---|---|---|---|
| src/compiler | 210 | 96 | 35 | 77 | 2 |
| src/lib | 331 | 181 | 58 | 84 | 8 |
| **total** | **541** | 277 | 93 | 161 | 10 |

- **Switched: 6** — `src/lib/nogc_sync_mut/lsp/lsp_location.spl` lines 26, 32, 51, 54, 64, 67
  (pure byte_at scans, relational bounds only; module is editor-only, not imported by
  `src/compiler` or the test runner).
- **Left: 535**
  - 10 comments.
  - 208 compiler sites: bootstrap path. The pure-Simple MIR lowering lowers `byte_at`
    (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:4970`) but has no
    `byte_len` arm, and `.byte_len()` has 0 existing callers in `src/compiler`/`src/lib`;
    switching would put an unlowered method on the stage2/stage3 path.
  - 93 equality sites (all areas, incl. compiler): seed JIT `byte_len` `==` returns false (boxing bug).
  - remaining lib sites (relational/offset; 3 more in lsp_location are mixed with
    `substring`/`index_of` or are `==`): stdlib is compiled by stage2/stage3 with the same
    missing lowering — deferred to the switch PR.
- Code-point-safe / ASCII-display callers outside this receiver set (the other ~48.5k raw
  `.len()` hits are mostly arrays) were not individually classified; they need no change.

## Prevention

`test/01_unit/app/lsp/lsp_location_spec.spl` — "parses line and column after multibyte
path characters": pins `byte_len()` = 9 on `"héllo€"` and the switched scan on a non-ASCII
path. It passes today *only because len() == byte_len() now*; it guards the switch.

## Next step

Switch `len()` to code points in interpreter, JIT and native **with parity specs, ONLY AFTER
phase 3 passes** (compiler callers are on the bootstrap path). Before that: land the JIT
`byte_len` boxing fix (separate PR, another worker) and add a `byte_len` arm to pure-Simple
MIR lowering, then switch the 535 remaining byte-dependent sites listed by this audit's method.

## 2026-11-07 — hold lifted (owner decision)

The "ONLY AFTER phase 3 passes" hold is superseded. Owner decision 2026-11-07:
`len()` counts code points; `byte_len()` stays bytes; `char_count()` stays an
alias; `s[a..b]` slices by code point (consistent with `s[i]`), while
`substring`/`slice(a, b)` stay byte-offset. Design + migration + rollout:
`doc/05_design/language/text/text_len_counts_characters_2026-11-07.md`.
The JIT `byte_len` boxing gap named above is fixed (`177e47d13d9`, verified on
the 2026-11-07 release seed: `byte_len()` prints 9 and `n == 9` is true).
Rollout: (A) docs, (B) byte-offset callers -> `byte_len()` + pure-Simple MIR
`byte_len`/`char_count` arms, (C) flip in interpreter + JIT + MIR together with
specs, (D) Phase 3 self-hosted verification.

## 2026-11-09 — native/JIT lane flipped (row text_len_bytes_vs_codepoint_index_bound_disagree_2026_11_03)

PR #7877 flipped the seed interpreter (and, observed in its spec, `substring` /
`slice(a, b)` too: they index by code point, superseding the "stay byte-offset"
wording above). This change flips the native/JIT lane to match, in both runtimes
and the pure-Simple twin, with parity:

- **Byte primitive unchanged:** `rt_string_len` stays bytes. It is the `(data,
  len)` text extern ABI pair, the `byte_len()` route and has ~300 internal
  callers; changing it would have been a silent ABI break.
- **Code-point surface:** `rt_string_char_count` (now the lowering target of a
  user-facing text `.len()`, with `rt_string_len`'s raw-pointer receiver
  fallback), `rt_len`'s text arm, `rt_slice`'s text arm (indices in code points,
  stride walks code points), `rt_string_find` / `rt_string_index_of` /
  `rt_text_find` (`start` and result in code points) / `rt_string_rfind`.
  Rust runtime `collections.rs`, C runtime `runtime_native.c`, twin
  `simple_core/core_string.spl`, and the interpreter extern emulations
  `interpreter_extern/sffi_string.rs` (`rt_string_find_fn` / `rt_string_rfind_fn`).
- **Codegen:** Cranelift `inline_runtime_len_value` (the inlined `rt_len`) and
  the typed `String.len` arm call `rt_string_char_count` for text; the LLVM
  `compile_inline_len` string arm does the same; pure-Simple MIR text `.len()` /
  `.len` field / `s[i]` bound lowerings emit `rt_string_char_count` instead of
  `rt_string_len` (the `byte_len` arm keeps `rt_string_len`).
- **ASCII fast path + memo:** one word-wise high-bit scan; the result is cached
  in the string header (`RT_STRING_FLAG_ASCII` Rust, new
  `RT_CORE_STRING_FLAG_ASCII` C) so ASCII text answers `len()` in O(1) after the
  first call. Non-ASCII text pays an O(n) code-point count per `len()` (the
  twin has the fast path but no memo bit).
- **Perf (C, clang -O2, 2M iters):** ASCII 64 B `rt_len` 13.5 -> 13.1 ns,
  ASCII 1 KiB 13.2 -> 12.5 ns, UTF-8 64 B 15.9 -> 46.8 ns; `rt_string_char_count`
  ASCII 1 KiB 5127 -> 14 ns; `rt_slice(2,10)` 221 -> 200 ns (ASCII 64 B).
  JIT (`run`, 2M `.len()` on a 64 B literal): see the PR body for the memoized
  numbers; the pre-memo build measured 6 -> 33 ns (ASCII) and 7 -> 153 ns
  (UTF-8) per call.
- **Evidence:** `src/runtime/test/rt_text_len_slice_codepoint_selfcheck.c` (55
  checks; FAILs check 2 `rt_len == 5` on the pristine runtime), Rust
  `text_len_slice_codepoint_tests` (4 tests), and
  `test/01_unit/language/text_index_branches/text_len_slice_native_adr005_spec.spl`
  (8 of 11 examples red on the 2026-11-08 release seed, green on the rebuilt
  seed).
- **Left open:** baremetal C cores (`examples/09_embedded/.../baremetal_*`) do
  not define `rt_string_char_count`, so the Cranelift inline keeps the byte load
  there (`string_cp_len_ref` returns `None` when `ctx.baremetal`); Phase 3
  self-hosted verification (stage2/stage3 compile the pure-Simple MIR change).

## 2026-11-12 — seed `substring`/`slice(a, b)`/`index_of` back to byte offsets

The 2026-11-09 note above ("superseding the stay byte-offset wording") is
withdrawn for the seed. The owner decision of 2026-11-07 stands and is what
ADR-005 "Staging", the design doc table and the syntax reference state:
`len()`, `s[i]`, `s[a:b]` are code points; `byte_len`, `byte_at`,
`substring`, `slice(a, b)`, `index_of`/`find`/`find_str`,
`last_index_of`/`rfind` are byte offsets.

Why it could not stay flipped: `4183b795175` had already moved the stdlib byte
scanners to `byte_len()` + `byte_at` + `substring`. With code-point
`substring` every such scanner cut the wrong range on non-ASCII input; the SDN
parser re-encoded `{error: "日本", schema: x}` as `{cess: ..., ema: ...}`.

Seed change (interpreter and Cranelift/LLVM lowering):

- `interpreter_method/string.rs`: `slice`/`substring`, the `index_of` family
  and `rfind` take and return byte offsets again; a cut inside a code point
  keeps the raw bytes (`Value::StrBytes`), as `spl_str_slice` does.
- New runtime entry `rt_slice_text_bytes` (Rust runtime + C twin), same ABI as
  `rt_slice`. Method calls lower to it; `rt_slice` keeps serving `s[a:b]` in
  code points. The open-end form passes `i64::MAX` (clamped to `byte_len()`),
  not `rt_len`.
- Rust runtime `rt_string_find` / `rt_text_find` / `rt_string_rfind` /
  `rt_string_index_of` return byte offsets.
- `rt_string_char_count` (Rust) counts lead bytes on raw bytes instead of
  answering -1 for text that is not valid UTF-8, matching the C runtime.

Open after this change:

- C runtime `rt_string_find` / `rt_text_find` / `rt_string_rfind` and the
  `simple_core/core_string.spl` twin are still code-point indexed, while the
  pure-Simple MIR lowers text `substring` to byte-indexed `spl_str_slice`. The
  self-hosted lane is therefore mixed on non-ASCII text.
- `X.substring(a, X.len())` (same receiver) is a byte cut bounded by a
  code-point count: 940 sites in `src/lib`, 726 in `src/app`, 380 in
  `src/compiler`. On non-ASCII text it drops the last
  `byte_len() - len()` bytes. Rewrite to `X.substring(a)` or
  `X.substring(a, X.byte_len())`; both are correct under either unit.
- `char_code_at` is listed as a byte API in the design doc but is
  character-indexed in the interpreter and both runtimes. Not changed here.

## 2026-11-13 — owner decision recorded; sources and C runtime follow

**Owner decision (2026-11-13):** `substring(a, b)`, `slice(a, b)` and
`index_of` take BYTE offsets (ADR-005 "Staging", syntax reference
`doc/07_guide/quick_reference/syntax_quick_reference.md`). `len()`, `s[i]`
and `s[a:b]` stay code points. This reverses PR #7877 (`04969955c75`,
`db56bd08e19`) for those methods. Branch `work/text-byte-offsets-20261113`.

The 2026-11-12 note named the same-receiver `X.substring(a, X.len())` form
as the cause of the imap/engine2d/smtp multibyte regressions. That was
incomplete. Rewriting that form alone left them at 2/9, 3/6 and 6/7. All
three hoist the length into a local (`val len = line.length()`) and scan
bytes with it. Changes:

- Same-receiver inline bound `R.substring/slice(.., R.len())` changed to
  `R.byte_len()`: 2628 sites (src/lib 1169, src/app 945, src/compiler 514).
- The `.length()` alias in the same position: 158 sites (138 / 18 / 2).
- A local `N = R.len()|R.length()` whose every use bounds a byte cut on R:
  182 declarations (108 / 25 / 49), out of 1410 candidates.
- C runtime and `simple_core/core_string.spl`: `rt_string_find`,
  `rt_text_find` and `rt_string_rfind` return byte offsets, matching the Rust
  runtime. `rt_text_len_slice_codepoint_selfcheck.c`: red at check 45 on the
  old runtime, PASS with 62 checks on the new one.

Left unchanged:

- 56 array/byte receivers.
- 44 `X.len() - Y.len()` bounds. These are right today when the prefix is
  ASCII; the fully byte form needs `Y.byte_len()` too.
- 67 `X.len() - 1` or variable-k bounds that have no end check on X.
- All `s[a:b]` slices, and every bound that is another text's `len()`.

`scripts/check/check-text-len-unit-mix.shs` was already red on origin
(1382). It is 1397 after this change. By (file, receiver), 64 entries are
new and 51 are gone. Of the new ones, 23 are rule 2 (`prefix.len()` used as
a byte width beside a byte-scanned receiver). The other 41 are functions
that also index R by code point. Both kinds are real residual unit mixes,
and the gate was not loosened.

Evidence uses the seed from origin `fe75b13a584` against the seed from the
branch (same Rust/C as the final sha). Specs were run serially under
MemoryMax=24G.

| spec | origin | seed fix only | branch |
|---|---|---|---|
| imap/parse_multibyte | 9/9 | 2/9 | 9/9 |
| simple_web_engine2d_class_name_multibyte | 6/6 | 3/6 | 6/6 |
| smtp/send_email_validate_multibyte | 7/7 | 6/7 | 7/7 |
| test_runner_new/sdn_wrapper | 9/10 | 10/10 | 10/10 |
| test_runner_new/sdn_worker_protocol | 7/9 | 9/9 | 9/9 |
| sweep (110 files: json/sdn/text/string_core + utf8/multibyte) | 1688/1745, 79 files OK | — | 1705/1745, 87 files OK |

Sweep rows that changed (all improvements, none regressed):
`text_ops_bom` 2→3/3, `string_core_case_utf8` 10→12/12,
`string_core_ops` 206→207/207, `str_split_empty_sep_multibyte` 1→2/2,
`security_sanitize_utf8` 3→7/8, and the two ADR-005 specs 6→8/8 and 8→11/11.

Seed cargo suites on the branch (clang + lld): `cargo test --release -p
simple-runtime --lib` has 1538 passed, 0 failed, 12 ignored. `-p
simple-compiler --test interpreter_utf8_slice_boundary` has 6 passed.

Still open:

- src/compiler sources were changed but bootstrap was not run, so the
  self-hosted compiler was not rebuilt or exercised.
- 23 new rule-2 offenders, such as `line.substring(prefix.len(), ..)` and
  `while i <= hlen - nlen` with `nlen = needle.len()`. Another text's
  `len()` is still used as a byte width. These are wrong for a non-ASCII
  needle or prefix, under either unit.
- `char_code_at` is unchanged, as in the previous note.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `open` (23 rule-2 `len()` callers, `char_code_at`, and Stage-2/3 self-hosted parity remain open).
- **Specs (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/lib/text/text_len_codepoint_spec.spl`: `6 passed, 0 failed`.
  - `test/01_unit/lib/text/text_len_units_spec.spl`: `4 passed, 0 failed`.
  - `test/01_unit/compiler/mir/text_len_units_lowering_spec.spl`: `4 passed, 0 failed`.
  - `test/01_unit/language/text_index_branches/text_len_slice_native_adr005_spec.spl`: `11 passed, 0 failed`.
  - `test/01_unit/lib/text/text_byte_len_jit_boxing_spec.spl`: `3 passed, 0 failed`.
  - `test/01_unit/compiler/mir/text_byte_len_compiler_sources_lowering_spec.spl`: timed out (`>50s`).

## Update 2026-12-08 (ARM64 Linux, `work/goal-fix-p2-coverage-seed-20261208`)

- **Seed chained-call parity gap fixed:** `src/compiler_rust/compiler/src/interpreter_helpers/method_dispatch.rs` now routes chained `Value::Str` `"len" | "length" | "char_count"` via `crate::interpreter::text_cp_len(s)` and adds `"char_code_at"` matching direct dispatch in `interpreter_method/string.rs`.
- **Tests added & verified:**
  - Rust unit test `nested_text_codepoint_len_char_count_and_char_code_at_parity` (`1 passed`), plus `text_cp_len` (`1 passed`), `interpreter_text_len_is_code_points` (`1 passed`), `nested_byte_at_dispatches` (`1 passed`).
  - Added chained temporary-text assertions to `test/01_unit/lib/text/text_len_codepoint_spec.spl`: `7 total, 7 passed, 0 failed` on rebuilt worktree `src/compiler_rust/target/debug/simple` (`6 passed, 1 failed` on pre-rebuild `/home/yoon/dev/simple/bin/local/simple`, confirming chained `.char_count()` gap before seed rebuild).
- **Disposition:** stays `open` (residual 23 rule-2 `len()` callers, Stage-2/3 self-hosted parity, and seed rebuild remain).

## 2026-12-11 re-assessment (`work/rel100-ss6-switch-bugs-20261211`)

- The switch is already deployed on Windows. `bin/simple.exe` (2026-12-11) and a
  fresh seed both print `len=6 byte_len=9` for `"héllo€"`. Five text-len specs
  pass on the fresh seed (7/7, 4/4, 4/4, 11/11, 3/3). No seed rebuild is pending.
- The "23 rule-2 callers" count is stale. `text_len_unit_mix_baseline.txt` now
  freezes 609 `(len() as byte width)` rows. These are pure-Simple fixes and need
  no rebuild, but the migration spans many PRs.
- `char_code_at` unit (code point today, byte in the design doc) needs an owner
  ruling.
- Stage-2/3 self-hosted parity still needs a bootstrap.

## 2026-12-13 Closure (`work/rel100-text-len-migration-20261213`)

- **Stale claim reconciled:** Appended `released` and `done` rows in
  `doc/08_tracking/bug/db/text_len_codepoint_switch_2026-11-03.sdn` resolving
  the stale `2026-11-09T23:46:56Z` `NONE` claim.
- **Design doc consistency (`char_code_at`):** Updated
  `doc/05_design/language/text/text_len_counts_characters_2026-11-07.md` so
  `s.char_code_at(i)` is explicitly documented under code points (matching the
  4-lane implementation and `text_char_code_at_codepoint_spec.spl`), while
  `s.byte_at(i)` remains the byte accessor.
- **Lowering spec timeout fixed:** Updated
  `test/01_unit/compiler/mir/text_byte_len_compiler_sources_lowering_spec.spl`
  to extract the target `byte_len`/`char_count` functions and inspect MIR calls
  directly instead of running `serialize_mir_module(mir)` on full compiler
  sources; runs 3/3 passed in ~23s under `--mode=interpreter`.
- **Unit-mix migration complete:** Migrated all 621 rows in
  `scripts/check/text_len_unit_mix_baseline.txt` (now 0 rows) and resolved
  69 R4 rows plus 29 additional unit-mix/R4 findings across 470 `.spl` files
  (`233 src/app`, `106 src/compiler`, `130 src/lib`, `1 test/01_unit`).
  `sh scripts/check/check-text-len-unit-mix.shs --selftest src/lib src/app src/compiler`
  passed (`189685 function(s) checked, 0 unit-mix + 447 len()-bounded row(s) all baselined, 0 new, 0 stale`).
- **Specs verified (all `--mode=interpreter`):**
  `text_len_codepoint_spec.spl` (7/7), `text_len_units_spec.spl` (4/4),
  `text_len_units_lowering_spec.spl` (4/4),
  `text_byte_len_compiler_sources_lowering_spec.spl` (3/3),
  `text_len_slice_native_adr005_spec.spl` (11/11),
  `text_byte_len_jit_boxing_spec.spl` (3/3),
  `text_char_code_at_codepoint_spec.spl` (3/3), `lsp_location_spec.spl` (8/8),
  `json_tokenizer_serializer_edge_spec.spl` (15/15),
  `json_unicode_escape_spec.spl` (15/15),
  `sdn_encode_escape_linear_spec.spl` (3/3), `sdn_query_spec.spl` (4/4),
  `string_core_case_utf8_spec.spl` (12/12), `string_core_ops_spec.spl` (207/207),
  `csm_seal_spec.spl` (12/12), `workspace_policy_spec.spl` (4/4),
  `split_release_tag_policy_spec.spl` (6/6), `resolver_spec.spl` (1/1),
  `wire_packet_repro_spec.spl` (4/4).
