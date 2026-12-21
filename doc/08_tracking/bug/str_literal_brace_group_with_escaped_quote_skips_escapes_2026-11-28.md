# Escapes after a literal `{...}` group holding `\"` are kept undecoded

Status: CLOSED (P3) (2026-12-21: verified on rebuilt tip seed; frontend lexer). Found 2026-11-28 on the Rust seed
`/home/yoon/.cache/cargo-target-wr-seed1126b/release/simple` while writing
AC-6 of `test/01_unit/browser_engine/css_rule_body_comment_chrome159_spec.spl`.

## Repro (whole literal; a minimal one is not found yet)

```
val SHEET: text = "body{margin:0;font:16px/1.5 sans-serif}.s{position:relative;width:400px;height:600px;overflow:hidden}\n#a{/* background-color:#d04060;width:40px;height:20px */}\n#b{height:10px;/* width:40px;height:20px */}\n#c{width:50px;/* width:40px;height:20px */ height:12px}\n/* #d{height:30px} */\n/* lead */ #e{height:14px}\n#f{height:16px}/* #f{height:31px;width:32px} */\n#g /* mid */ {height:18px}\n#h{width:/* x */60px;height:22px}\n#i{font-family:\"x/*y\";height:26px}\n#j{height:28px}/* c */\n#k{font-family:'a*/b/*';height:30px}\n#l{height:32px}\n#m{font-family:\"x\\\"/*y\";height:34px}\n#n{height:36px}/* c */\n#o{background:url(x/*a.png);height:38px}\n#p{height:40px}/* c2 */\n#q{font-family:\"x/*k\n;height:42px}\n#r{height:44px}/* z */ #s{height:46px}\n#t{content:\"\\\"\";height:48px}/* q */\n#u{height:50px}\n"
```

`print SHEET.substring(SHEET.index_of("#l"), SHEET.byte_len())` gives:

```
#l{height:32px}
#m{font-family:"x\"/*y";height:34px}\n#n{height:36px}/* c */\n#o{background:url(x/*a.png);height:38px}\n#p{height:40px}/* c2 */\n#q{font-family:"x/*k\n;height:42px}
#r{height:44px}/* z */ #s{height:46px}
```

From the `#m` group to the end of the `#q` group, every `\n` stays as the
two bytes `\` `n`. `W-STR-BRACE-001` is printed for the groups, and they
are kept as literal text as documented. The escapes are lost silently. The
`#m` and `#q` groups cut out alone into short strings decode correctly,
with or without `/*` and `/* c */` (tried 6 shapes). So the trigger needs
more of the context; the earlier `#i` (`"x/*y"`) or `#k` (`'a*/b/*'`)
groups are the next suspects.

## Expected

Escapes decode the same inside, between and after literal brace groups.

## Workaround in use

The spec writes `#m` and `#q` as `{{ ... }}` pieces joined with `+`.

## Root cause and fix (2026-12-08, goal-a3-4)

- **Minimal reproducer:** `"#m{font-family:\"x\\\"/*y\";height:34px}\n#q{font-family:\"x/*k\n;height:42px}\n"`
  (reproduced on `/home/yoon/dev/simple/bin/local/simple`: `len=74` with literal `\n`;
  pure-Simple `CoreLexer` + `parse_string_interpolation_regions` already decodes
  `\n` cleanly, `len=72`).
- **Root cause:** In `src/compiler_rust/parser/src/lexer/strings.rs` (`scan_fstring_impl`),
  handling `\"` inside `{...}` set `in_string = Some('"')` unconditionally
  without checking `nested_string_may_open(&expr)` when `paren_depth == 0`,
  without setting `opened_nested_quote = true`, and without checking odd
  preceding backslashes when closing `in_string`. Thus `#m`'s second `\"`
  swallowed `\n` and `#n..#p` until `#q`'s `\"` closed `in_string` and `#q`'s
  `}` closed `brace_depth`, skipping the expression sub-parser check and emitting
  an unbacktracked `FStringToken::Expr` with undecoded `\n`.
- **Fix:** Guarded `\"` at `paren_depth == 0` with `nested_string_may_open(&expr)`
  (mirroring unescaped `"`), tracked preceding backslashes when closing `in_string`,
  and set `opened_nested_quote = true` on `\"`/`\'` openers in
  `src/compiler_rust/parser/src/lexer/strings.rs`.
- **Verification:**
  - `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-parser --lib`:
    `496 passed; 0 failed; 1 ignored` (includes new tests
    `test_literal_brace_group_with_escaped_quote_decodes_escapes` and
    `test_escaped_quote_in_operand_interpolation_still_works` in
    `src/compiler_rust/parser/src/fstring_bug_tests.rs`).
  - `test/01_unit/compiler/lexer/lexer_interp_literal_brace_spec.spl` (`--mode=interpreter`):
    `8 total, 8 passed, 0 failed` (includes new `CoreLexer` regression case).
  - Status set to `fix-implemented-verification-pending` (`wait-verify`) pending
    Rust seed rebuild and end-to-end seed binary verification.

## Update 2026-12-08 (ARM64 Linux, `work/goal-fix-p2-coverage-seed-20261208`)

- Re-verified `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-parser --lib`: `496 passed; 0 failed; 1 ignored`.
- Re-verified `test/01_unit/compiler/lexer/lexer_interp_literal_brace_spec.spl --mode=interpreter`: `8 total, 8 passed, 0 failed`.
- Verified the minimal `#m`/`#q` reproducer on rebuilt worktree `src/compiler_rust/target/debug/simple`: prints `72` (escapes decoded cleanly).
- Cleanly transitioned shard status out of `fix-implemented-verification-pending` -> `wait-verify` (pending `bin/local/simple` seed rebuild).

## Update 2026-12-21 (Wave H2, `linux_aarch64`)

- Verified on `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`) at `0c85b401ff89d60236981a5f0caab5b2d4fdec65`:
  - Minimal `#m`/`#q` reproducer prints `len=72`, `has_lit_bn=false` (`RC=0`) under both strict Cranelift JIT and `interpret`.
  - Full CSS `SHEET` literal prints `has_lit_bn=false` with decoded newlines (`RC=0`).
  - `test/01_unit/compiler/lexer/lexer_interp_literal_brace_spec.spl --mode=interpreter` -> `8 total, 8 passed, 0 failed` (`RC=0`).
  - Added CU-015 probe spec `test/01_unit/compiler/lexer/str_literal_brace_escaped_quote_probe_spec.spl` -> `2 total, 2 passed, 0 failed` (`RC=0`).
- Status: CLOSED (P3). Evidence: `doc/08_tracking/evidence/wave_h2_p3_seed_jit_vp_2026-12-21.md`.
