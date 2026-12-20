# JIT Method-Dispatch Worklist — remaining gaps after 2026-07-29 sweeps

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.

## Closed as fix target 2026-11-25 (release/1.0.0, worktree wt-p3-baf) — SUPERSEDED per the 2026-11-11 section below

The "Open 2026-09-16 — needs owner triage" banner under the title was a stale
normalization-pass header: the 2026-11-11 section at the bottom of this file
already records the worklist's actionable scope (the CLEAN-LOWERING batches)
as fully landed and verified. Re-confirmed cheaply on the tracked
`bin/simple.exe` (interpreter) with a throwaway probe spec covering
`text.appended`/`prepended`/`take`/`substr`/`char_count`/`sorted` and
`array.sort_desc` (return-value form): **4/4 passed**, matching the 2026-11-11
differential-probe result. One probe-authoring note: `sort_desc` must be
checked via its returned array (the interpreter does not mutate the receiver
in place — consistent with this file's own verifier note about `fill`).

The remaining NEEDS-CODEGEN / NEEDS-F64-BOX / NEEDS-RUNTIME classes stay
tracked below as backlog for scoped follow-up lanes; they were never the
"ready now" scope of this worklist.

## Open 2026-09-16 — needs owner triage (superseded; see banner above)

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Derived from `doc/08_tracking/bug/jit_method_dispatch_audit_2026-07-29.md`.
Already-landed methods are NOT relisted: `count`/`drop`/`entries`/`insert`/
`max`/`min`/`skip`/`sum`/`take` (array insert/max/min/skip/sum/take, dict
entries, text count/drop); array `copy`/`unique`/`sorted`/`reversed`/
`flatten`/`all_truthy`/`any_truthy`/`count_of`; `text.is_empty`; Option/Result
`is_some`/`is_none`/`is_ok`/`is_err`.

Runtime symbol inventory used below: full `rt_array_*`/`rt_dict_*`/
`rt_string_*` export list grepped from
`src/compiler_rust/runtime/src/value/` at analysis time (142 total; no build
run, no probes executed — this is a static read of the audit doc + a symbol
grep + existing dispatch-arm shapes in
`src/compiler_rust/compiler/src/codegen` / `mir/lower/lowering_expr_method.rs`).

## CLEAN-LOWERING — priority backlog (9 methods, 2 batches)

### Batch 1 — array (3 methods)

| method | receiver | runtime symbol | result type | fix class | notes |
|---|---|---|---|---|---|
| `sort_desc` | array | `rt_array_sort_desc` (exists) | array (in-place, mirrors `sort`) | CLEAN-LOWERING | Same shape as already-fixed `array.sort`/`array.sorted`; just needs the dispatch arm + result-type entry. |
| `fill` | array | `rt_array_fill` (exists) | array (in-place) | CLEAN-LOWERING | Direct 1:1 symbol match, same pattern as the landed batch. |
| `zip` | array | `rt_array_zip` (exists) | array<tuple> | CLEAN-LOWERING | Dispatch arm is clean, but result is an array of tuples — verify against the still-open `array.enumerate` nested-tuple print gap (NEEDS-CODEGEN below) before declaring this one fully done; the dispatch fix itself is still one-line. |

### Batch 2 — text (6 methods)

| method | receiver | runtime symbol | result type | fix class | notes |
|---|---|---|---|---|---|
| `appended` | text | `rt_string_concat` (exists) | text | CLEAN-LOWERING | `appended(x)` = `concat(self, x)`; no new symbol, reuse existing concat call. |
| `prepended` | text | `rt_string_concat` (exists) | text | CLEAN-LOWERING | `prepended(x)` = `concat(x, self)`; reversed operand order on the same existing call. |
| `substr` | text | `rt_string_*` used by `substring` (exists, already OK) | text | CLEAN-LOWERING | Alias to the already-working `substring`/`slice` codegen path — same runtime call, just a second dispatch-table entry name. |
| `take` | text | same as `substring` (exists) | text | CLEAN-LOWERING | `take(n)` = `substring(0, n)`; reuse existing substring codegen, no new symbol. |
| `char_count` | text | `rt_string_chars` + `rt_array_len` (both exist) | int | CLEAN-LOWERING | Compose two existing calls (`chars().len()`); more than one runtime call but zero new Rust. Note: don't use for hot loops — see `char_code_at` O(n) pitfall in memory notes. |
| `sorted` | text | `rt_string_chars` + `rt_array_sorted` + `rt_string_join` (all exist) | text | CLEAN-LOWERING | Compose: `join(sorted(chars(s)), "")`. All three symbols already exist and are already used by other landed fixes (`chars`, `array.sorted`, `join`) — no new runtime needed, just glue in lowering. |

## NEEDS-CODEGEN (16 methods) — dispatch arm exists, output is wrong; root-cause each, no copy-paste fix

| method | receiver | runtime symbol | result type | fix class | notes |
|---|---|---|---|---|---|
| `remove` | array | none named `rt_array_remove` found — likely built from existing get/set/shift primitives already wired in an arm | array | NEEDS-CODEGEN | Compiles (`[jit-addr]`), returns blank — "nil/garbage on a non-place receiver" per audit; needs a receiver-mutation root cause, not a new dispatch arm. |
| `join` | array | `rt_array_join` (exists) | text | NEEDS-CODEGEN | Elements read as empty strings (`,,,,`) — same family as the prior "array-to-string" bug, may be only partially fixed. |
| `enumerate` | array | `rt_array_enumerate` (exists) | array<tuple> | NEEDS-CODEGEN | Already compiles; nested-tuple Display/print gap under JIT (`<tuple@0x..>`) — blocks `zip` above too. |
| `reverse` | text | none (`rt_string_reverse` does not exist) but arm already present as a no-op | text | NEEDS-CODEGEN / NEEDS-RUNTIME (blended) | Existing arm is wired to nothing (silent no-op), so it's a wrong-wiring bug on top of a missing symbol. See `reversed` below for the real runtime gap. |
| `clear` | text | none dedicated; arm already present as a no-op | text | NEEDS-CODEGEN | Same shape as `text.reverse` — arm exists, wired wrong (no-op instead of returning empty text). Could resolve cheaply via `rt_string_new_literal("")` once the wiring bug is found. |
| `push` | text | unclear — arm present, returns garbage int `0` | text/unit | NEEDS-CODEGEN | Needs its own root-cause per audit; receiver semantics (mutable buffer vs immutable Text) unclear from static read. |
| `pop` | text | unclear — arm present, returns blank instead of `Option::Some(d)` | Option<char> | NEEDS-CODEGEN | Likely shares the Option-wrapping bug seen in `parse_int`/`parse_float` below. |
| `join` | text | unclear semantics (Text.join?) — arm present, returns blank | text | NEEDS-CODEGEN | Audit groups this with `push`/`pop`; needs its own probe to even confirm the intended receiver/signature. |
| `parse_int` | text | `rt_string_to_int` / `rt_string_to_int_lenient` (exist) | Option<int> | NEEDS-CODEGEN | Arm exists and calls the right runtime function, but JIT returns the unwrapped int instead of `Option::Some(n)` — semantic Option-wrapping bug, breaks `?? default`/`.?` callers. |
| `parse_float` | text | `rt_string_to_float` (exists) | Option<float> | NEEDS-CODEGEN | Same Option-unwrap bug as `parse_int`; also intersects the F64-boxing gap below once Option wrapping is fixed. |
| `set` | dict | `rt_dict_set` (exists) | dict | NEEDS-CODEGEN | Write path compiles but the returned dict value is lost (`nil`) — return-value plumbing bug, not a missing arm. |
| `insert` | dict | `rt_dict_set` (exists, likely same arm as `set`) | dict | NEEDS-CODEGEN | Grouped with `dict.set` in the audit — same lost-return-value bug. |
| `remove` | dict | `rt_dict_remove` (exists) | dict | NEEDS-CODEGEN | Returns garbage int (`8`) instead of the reduced dict — wrong return type/ABI on an existing call. |
| `clear` | dict | `rt_dict_clear` (exists) | dict | NEEDS-CODEGEN | Returns raw pointer (`<dict@0x..>`) — empty-dict Display/print gap under JIT, same family as `array.enumerate`'s tuple-print gap. |
| `keys` (ordering) | dict | `rt_dict_keys` (exists, unsorted) | array<text/any> | NEEDS-CODEGEN | Values correct as a set, order violates interpreter's documented `dict_entries_sorted` contract. May need a new `rt_dict_keys_sorted` export if sorting can't be done cheaply in lowering — flag for a build-time check before assuming pure codegen fix. |
| `values` (ordering) | dict | `rt_dict_values` (exists, unsorted) | array<any> | NEEDS-CODEGEN | Same ordering-contract gap as `keys`, same caveat about a possible new sorted-export need. |

## NEEDS-F64-BOX (1 method) — blocked on in-flight float-boxing codegen fix

| method | receiver | runtime symbol | result type | fix class | notes |
|---|---|---|---|---|---|
| `to_float` | text | `rt_string_to_float` (exists) | float | NEEDS-F64-BOX | HIR result-type entry is already F64; the raw f64 bit pattern isn't heap-boxed (`rt_value_float`) before flowing into `.to_string()`/print. In flight per audit's 2026-07-29 root-cause note — likely systemic to every float-returning method, needs a Cranelift codegen lane not a lowering arm. |

## NEEDS-RUNTIME (37 methods) — no backing rt_* symbol, needs new Rust + bootstrap

| method | receiver | runtime symbol | result type | fix class | notes |
|---|---|---|---|---|---|
| `ndim` | array | NONE | int | NEEDS-RUNTIME | No 2-D shape introspection symbol exists. |
| `chunk` | array | NONE | array<array> | NEEDS-RUNTIME | Needs a new grouping runtime fn. |
| `compact` | array | NONE | array | NEEDS-RUNTIME | Filter-nil-out semantics; no existing symbol. |
| `rotate` | array | NONE | array | NEEDS-RUNTIME | No rotate-by-n symbol. |
| `fetch` | array | NONE | any (with default) | NEEDS-RUNTIME | Ruby-`Hash#fetch`-style default/raise semantics; distinct from plain `get`. |
| `transpose` | array | NONE | array<array> | NEEDS-RUNTIME | 2-D case, audit's other special case besides `flatten` (which is already fixed). |
| `merge` | dict | NONE | dict | NEEDS-RUNTIME | High owned-code usage (53) — prioritize within this class. |
| `clone` | dict | NONE | dict | NEEDS-RUNTIME | No `rt_dict_copy`/`rt_dict_clone` equivalent to `rt_array_copy`. |
| `compact` | dict | NONE | dict | NEEDS-RUNTIME | Filter-nil-values semantics. |
| `fetch` | dict | NONE | any (with default) | NEEDS-RUNTIME | Same default/raise semantics as array's `fetch`. |
| `setdefault` | dict | NONE | dict/any | NEEDS-RUNTIME | Needs insert-if-absent runtime fn. |
| `dig` | dict | NONE | any | NEEDS-RUNTIME | Nested-path lookup, no existing symbol. |
| `capitalize` | text | NONE | text | NEEDS-RUNTIME | |
| `swapcase` | text | NONE | text | NEEDS-RUNTIME | |
| `title` | text | NONE | text | NEEDS-RUNTIME | Owned-code usage 4. |
| `trim_start_matches` | text | NONE | text | NEEDS-RUNTIME | Pattern-arg variant of existing `trim_start`. |
| `trim_end_matches` | text | NONE | text | NEEDS-RUNTIME | Pattern-arg variant of existing `trim_end`. |
| `removeprefix` | text | NONE | text | NEEDS-RUNTIME | |
| `removesuffix` | text | NONE | text | NEEDS-RUNTIME | |
| `chomp` | text | NONE | text | NEEDS-RUNTIME | |
| `squeeze` | text | NONE | text | NEEDS-RUNTIME | |
| `reversed` | text | NONE (`rt_string_reverse`/`rt_string_reversed` do not exist; only `rt_array_reversed`) | text | NEEDS-RUNTIME | Guide-flagged known-hard. A compose-from-existing-symbols path (`join(reversed(chars(s)), "")` using `rt_string_chars`+`rt_array_reversed`+`rt_string_join`, mirroring the `sorted` CLEAN-LOWERING entry above) may make this cheaper than a brand-new Rust symbol — worth a build-time spot-check before committing to the NEEDS-RUNTIME path, but keeping the guide's classification here since it was explicitly called out as needing a new symbol. |
| `push_str` | text | NONE | text/unit | NEEDS-RUNTIME | In-place mutation on a value the rest of the audit shows is otherwise immutable under JIT (`clear`/`push`/`pop` also broken) — likely needs a mutable-text/StringBuilder-backed runtime path, not just a new pure fn. |
| `partition` | text | NONE | tuple<text,text,text> | NEEDS-RUNTIME | Also inherits the tuple-print gap once a symbol exists. |
| `rpartition` | text | NONE | tuple<text,text,text> | NEEDS-RUNTIME | Same as `partition`. |
| `replace_first` | text | NONE | text | NEEDS-RUNTIME | Single-occurrence variant of existing `replace`. |
| `repeat` | text | NONE | text | NEEDS-RUNTIME | Owned-code usage 35 — high priority within this class. |
| `pad_start` | text | NONE | text | NEEDS-RUNTIME | |
| `pad_end` | text | NONE | text | NEEDS-RUNTIME | |
| `center` | text | NONE | text | NEEDS-RUNTIME | |
| `zfill` | text | NONE | text | NEEDS-RUNTIME | |
| `is_numeric` | text | NONE | bool | NEEDS-RUNTIME | Per-char predicate scan; needs a Rust loop fn, not just a dispatch arm (no cheap single-call composition available). |
| `is_alpha` | text | NONE | bool | NEEDS-RUNTIME | Same as `is_numeric`. |
| `is_digit` | text | NONE | bool | NEEDS-RUNTIME | Same as `is_numeric`; owned-code usage 4. |
| `is_alphanumeric` | text | NONE | bool | NEEDS-RUNTIME | Same as `is_numeric`; owned-code usage 4. |
| `is_whitespace` | text | NONE | bool | NEEDS-RUNTIME | Same as `is_numeric`. |
| `find_all` | text | NONE | array<int> | NEEDS-RUNTIME | Only single-match `find`/`index_of` exist; multi-occurrence scan needs new Rust. Owned-code usage 3. |

## Summary

- **CLEAN-LOWERING: 9** (array: `sort_desc`, `fill`, `zip`; text: `appended`, `prepended`, `substr`, `take`, `char_count`, `sorted`) — 2 batches, ready to implement now.
- **NEEDS-CODEGEN: 16**, **NEEDS-F64-BOX: 1** (`text.to_float`, in flight), **NEEDS-RUNTIME: 37** (6 array + 6 dict + 25 text).
- Total distinct still-open methods covered: 63 (matches the audit's 63 not-found + 16 wrong-value + 2 ordering-contract minus the already-swept overlaps).

## Verifier notes (parent lane, 2026-07-29)
- `array.fill` is NOT clean 1:1: `rt_array_fill` mutates in place but the
  interpreter's `fill` returns a NEW array. DISPATCH2 already skipped it for this
  reason. Reclassify as NEEDS-RUNTIME (a non-mutating `rt_array_filled`) or drop.
- Batch-2 `char_count`/`sorted` are COMPOSED (multiple runtime calls), not a
  single dispatch arm — more than the landed pattern; verify the composition
  boxes correctly and JIT-compiles before trusting them. `appended`/`prepended`
  (→rt_string_concat) and `substr`/`take` (→substring path) are the clean ones.
- Every candidate MUST be re-confirmed on a `fn main()`-wrapped probe on the
  freshly-built seed (JIT==interp, [jit-addr]) before landing — the worklist was
  inferred from grep, not run.


## 2026-11-11 — SUPERSEDED at tip (lane seedB, worktree simple-p3-seedB-20261111, base 79d5af6723f6)

The worklist's actionable scope — the CLEAN-LOWERING batches ("ready to
implement now") — is fully landed and verified live on the tracked seed
`bin/simple.exe` (2026-11-11); no re-fix needed.

**Verified JIT == interpreter (differential probes, default/jit/interpret):**

- Array batch: `sort_desc`, `zip` → probe R=11111 includes both (plus
  `appended`/`prepended`/`take`).
- Text batch: `appended`, `prepended`, `take`, `substr`, `char_count`,
  `sorted` → probe T=255 (all eight arms incl. former NEEDS-RUNTIME
  `capitalize`/`repeat`/`pad_start`/`is_numeric`, which gained runtime
  symbols `rt_string_substr`/`rt_string_char_count`/etc.).
- NEEDS-CODEGEN spot checks: `parse_int`/`parse_float` Option-wrapping under
  `??` → probe C=3 (JIT == interp).

**Landed wiring (all pre-existing at this base):** dispatch arms in
`compiler/src/mir/lower/lowering_expr_method.rs` (`sort_desc` :1313,
`take`/`skip`/`drop` :894, `appended`/`prepended` :1016, `zip` :1362,
`substring` :1510) and `compiler/src/codegen/instr/calls.rs`
(`substr`→`rt_string_substr[_from]` :4536, `char_count`→
`rt_string_char_count` :4500), with HIR result types in
`compiler/src/hir/lower/expr/mod.rs` :2047-2062. The verifier-note
reclassifications hold: `fill` was correctly NOT wired (mutates in place;
would need a non-mutating `rt_array_filled`), and `substr` took the
char-aware-runtime-symbol route rather than a naive substring alias (its
second argument is a LENGTH, not an end index — an alias would have
miscompiled multi-character extractions).

**Disposition:** SUPERSEDED as a fix target. The remaining classes
(NEEDS-CODEGEN receiver-mutation/return-plumbing items, NEEDS-RUNTIME
methods without backing symbols, the F64-BOX item) were never the
"ready now" scope and stay tracked in this doc as a backlog for scoped
follow-up lanes.

## JIT Verification (2026-11-26, BF-3)

- `cargo test -p simple-compiler -j 2 --test jit_text_and_worklist_parity`: `bug5_dispatch_worklist_clean_lowering_methods_in_jit` passed via `lower_to_mir_jit` + `JitCompiler::new_static()`, verifying `[3, 1, 2].sort_desc()` (non-mutating), `sorted()`, `[1, 2].zip([10, 20, 30])`, `take(2)` / clamped `take(-1)`, `skip(1)`, `drop(1)`, `appended`, `prepended`, `substr(1, 3)`, `substring(1, 4)`, and `char_count()`.

## Tip Re-verification (2026-11-29, p3-sweep2o)

- Confirmed stale/fixed at tip (`ded8ea49b58`):
  - `text.reverse()` / `text.reversed()` are wired in `src/compiler_rust/compiler/src/codegen/instr/methods.rs:750-760` and `calls.rs:4927,5016` to `rt_reverse` / `rt_reverse_mut` (`src/compiler_rust/runtime/src/value/collections.rs:5317,5357`).
  - `cargo test --release -p simple-compiler -j 2 --test jit_text_and_worklist_parity`: `4 passed; 0 failed`.
  - Differential probe under `SIMPLE_JIT_STRICT=1` vs `SIMPLE_EXECUTION_MODE=interpret` (`p3-wb-target/release/simple.exe`): `reverse=cba`, `reversed=cba`, `clear=`, `to_float=3.5`, `parse_int=42`, `parse_float=2.5`, `pop=c`, `push=abc`, `join=1,2,3`, `d_keys=[a, b]`, `d_clear={}` — exact parity, zero demotion.
