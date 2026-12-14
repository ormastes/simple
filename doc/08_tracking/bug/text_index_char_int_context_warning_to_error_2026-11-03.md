# text_index_char_int_context_warning_to_error_2026-11-03

- Severity: P2
- Status: FIXED (2026-12-14 — `ci_default_mode()` flipped `"warn" -> "error"` in PR `#17095` after `BG3` Phase 3 PASS; `P4a` `1,742/1,742` modules compiled with `0` `W/E-CHAR-INT-CONTEXT` hits; see `doc/09_report/release/rel100_carbon_p3_p4_build_2026-12-14.md`)
- Switch point: `src/compiler/20.hir/exhaustiveness/char_int_context.spl:26` (`ci_default_mode()`)
- Verify TC: `test/01_unit/compiler/hir/char_int_context_spec.spl` (18/18 passed on bootstrap seed)
- Acceptance SSpec: `test/03_system/app/compiler/feature/char_int_context_spec.spl` (5/5 passed on bootstrap seed)
- Scenario Manual: `doc/06_spec/03_system/app/compiler/feature/char_int_context_spec.md`

## Summary

`text[i]` yields a `char`. Using it as an integer (`s[i].to_i64()`,
`h * 31 + s[i]`, `c + 1`) is the silent-zero family. The diagnostic
`W-CHAR-INT-CONTEXT` / `E-CHAR-INT-CONTEXT` landed 2026-11-10 (commit
2e3cc23af5b) with the default mode `warn`; `SIMPLE_CHAR_INT_CONTEXT=error`
and the critical/verified safety profiles already make it fatal. This record
tracks flipping the default to `error`.

## 2026-12-13 status (lane work/rel100-char-int-error)

### Gate check: NOT met

ADR-005 promotion trigger = Phase 3 (stage3 self-build) PASS with admitted
self-hosted binaries. Evidence on 2026-12-13:

- `doc/03_plan/release/1.0.0/plan5_windows_two_lane_execution_2026-12-12.md`:
  TODO 862 "Qualify Windows Phase 3a/3b" is `blocked`.
- The only rc.72 -> Phase 3 build is owned by the release builder lane
  (coordinator policy 2026-12-13); its `p3a-fix1-qualified` run was still in
  progress during this lane. No Phase 3 PASS receipt exists yet.

### Warning sites in src/: 3 found, 3 fixed

Census (lexical pre-filter + per-site type check of the receiver, owned code
only, vendor excluded, 20,617 `.spl` files):

| Shape | Candidates | Real (text receiver) |
|-------|-----------:|---------------------:|
| `recv[i].to_i64/to_int/to_i32/to_u8/to_u32/to_u64/to_f64()` | 2,444 lexical, 142 with a text decl in-file | 3 |
| `recv[i] (- * / %) ...` / `char - 'x'` | 1 (false positive, raw string) | 0 |
| declared `x: char` in arithmetic / int conversion | 0 | 0 |
| `+` against int with char operand | 0 (all `+` hits are text concatenation) | 0 |

Fixed (each was also a real silent-zero bug, not just a warning):

1. `src/app/io/string_helpers.spl` `char_code`: `c[0].to_i64()` -> `c.char_code_at(0)`.
2. `src/os/apps/servers_user/web_h2_response_owner_v1.spl` `_valid_status`:
   `value[0].to_u8()` -> `value.byte_at(0)` (status lead digit 2..5).
3. `src/os/tools/pkg/pkg_builder.spl` `_compute_checksum`: FNV-1a over
   `content[j].to_u64()` -> `content.byte_at(j).to_u64()` over `byte_len()`.

Spec extended with a "src warning sites cleared before the default flip"
group pinning the old shapes (flagged) and the replacements (silent in error
mode).

Limitation: the census types receivers lexically (in-file declaration). A
text-valued receiver whose type only resolves cross-module would not be
seen; the flip run below is the authoritative count.

### Prepared flip (apply when the gate opens)

One-line change plus the pinned spec expectations:

```diff
 pub fn ci_default_mode() -> text:
-    "warn"
+    "error"
```

In `char_int_context_spec.spl`: "warns by default when the mode is unset"
-> expect `count_err(..., "")` = 1; staging-mode `ci_mode_resolve("", "")` /
`("bogus", "")` -> `"error"`; promotion-gate example
`ci_default_mode()` -> `"error"`; "no error by default" -> drop. Then run
`SIMPLE_CHAR_INT_CONTEXT=error <cli> check src/compiler src/lib src/app src/os`
(heavy lock) to confirm 0 `E-CHAR-INT-CONTEXT`.

### Resume condition

Resume when the release builder's rc.72 -> Phase 3 receipt is PASS (Windows
Phase 3a/3b qualified, TODO 862 closed) and Linux/macOS self-hosted binaries
are admitted per ADR-005. Recommendation: apply the prepared flip in the same
PR that records that receipt, so the default switches on the first qualified
producer.
