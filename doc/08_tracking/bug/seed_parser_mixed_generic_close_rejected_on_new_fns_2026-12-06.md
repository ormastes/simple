# Seed parser rejects mixed `<...]` generic close on new top-level fns; established files parse

- **Status:** CLOSED (2026-12-16, VP Wave B) — Verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12`
- **Severity:** P2 (repo-convention `Result<...]` signatures fail on the
  bootstrap seed when written in new code; hit by PR #14880, which had to
  switch helpers to the `-> [u8]?` idiom)
- **Filed:** 2026-12-06, small-fixes lane (Windows x86_64, seed
  `simple-local-20261205-lazyjit-beta.exe`, seed rev `97777aa6234`)
- **Flagged by:** PR #14880 (`ssh_auth.spl` public-key auth), which reported
  "the bootstrap seed's parser rejects `-> Result<[u8], text]:` on new
  top-level fns in some file contexts while identical signatures in
  long-established files parse"

## Symptom

A new top-level fn whose return type uses the mixed legacy generic close —
angle-open, bracket-close, as written across `src/os` — fails to parse on the
seed:

```
parse: Unexpected token: expected Comma, found RBracket at line 1, column 38
```

Both lanes report it (JIT `module load error: parse:` demotion, then the
interpreter fallback's `error: compile failed: parse:`), so plain `run` and
`test --mode=interpreter` both fail. Identical signatures in long-established
files — e.g. `fn _file_bytes_or_error(path: text) -> Result<[u8], text]:` at
`src/os/apps/sshd/host_key_loader.spl:20` — parse fine on the same seed.

## Minimal repro

`probe_fail.spl` (new file, 6 lines):

```
fn f(path: text) -> Result<[u8], text]:
    if path.len() == 0:
        return Err("empty")
    Ok([1u8])

fn main() -> i32:
    0
```

`simple run probe_fail.spl` -> the parse error above (column 38 is the `]`).

`probe_pass.spl`: lines 1-31 of `src/os/apps/sshd/host_key_loader.spl`
verbatim (header, imports, `@unsafe` extern, and the real
`_file_bytes_or_error` with the SAME `-> Result<[u8], text]:` signature),
plus `fn main() -> i32:\n    0`. Run outside the repo it gets PAST parsing and
fails only at import resolution (`cannot resolve import
os.apps.sshd.ssh_identification`), proving the mixed-close signature parsed.

## Bisection evidence (all on seed `97777aa6234`)

- **Not the type arguments:** `-> Result<text, text]:` fails identically in a
  fresh file; `-> Result<[u8], text]:` is just the common repo shape.
- **Not the declaration context:** a class method
  `fn finish() -> Result<[u8], text]:` fails too.
- **Not file headers:** `#![allow(unnamed_duplicate_typed_args)]`, `use`
  lines, and an `@unsafe(...)` + `extern fn ... -> [u8]?` prefix each leave
  the failure in place (tested individually and combined).
- **Angle close works:** the same probe with `-> Result<text, text>:` parses
  and runs.
- **The fn BODY decides whether its own signature parses.** Two probe files
  with byte-identical first 20 lines (header + extern + the
  `-> Result<[u8], text]:` signature line) diverge only in the body that
  follows: the full 11-line `_file_bytes_or_error` body (`if not
  file_exists(path):` + `{path}` interpolation + `val r =
  unsafe(capabilities: [ffi]):` block + `val raw = match r:` with
  `Some(value): value` / `nil: return Err(...)` arms + trailing
  `if raw.len() == 0:` + `Ok(raw)`) PARSES, while a 3-line
  `if/return Err("empty")/Ok([1u8, 2u8])` body FAILS at the signature.
  Partial bodies (match-only, unsafe-block-only, if+interpolation-only) all
  FAIL, so the rescue needs the full combination or something else later in
  the file. A sequential parse cannot produce this; the working theory is a
  backtracking/second-chance parse whose retry succeeds or fails based on
  content AFTER the signature.
- **Error site in the seed source:** `src/compiler_rust/parser/src/parser_types.rs:411-437`
  picks `closing_token = Gt` whenever the generic list opens with `<`, so the
  comma loop (`self.expect(&TokenKind::Comma)?`, ~line 504) can never accept
  the mixed `]` — exactly the reported error. Whatever rescues the
  established bodies never fires for new/simple bodies. (Parser source is
  identical between seed rev `97777aa6234` and `release/1.0.0` HEAD.)

## Workaround

- Use the angle close: `-> Result<[u8], text>:` (parses everywhere), or
- use the `-> [u8]?` + nil-guard idiom (what PR #14880 did in
  `src/os/apps/sshd/ssh_auth.spl`).

## Notes for the fixer

- The mixed `]` close is the house style in `src/os`: 13 sites in
  `src/os/apps/sshd` alone (`host_key_loader.spl:20,115`,
  `ssh_cipher.spl:109,155`, `ssh_cipher_live.spl:213,271`,
  `ssh_kex.spl:136`, `ssh_kex_buffer.spl:72,77`,
  `ssh_kex_crypto.spl:354`, `ssh_mac.spl:77`, `ssh_packet.spl:314`,
  `ssh_sftp_namespace_v3.spl:185`). Any edit that ADDS a Result-typed fn to
  one of these files can trip the failure even though the file's existing
  fns parse.
- The parser already deprecates square-bracket generics (`Result[T]`) with a
  migration hint (`parser_types.rs:417-429`, `simple migrate
  --fix-generics`); the mixed form presumably rides that migration, but until
  the seed rejects it uniformly (or accepts it uniformly) new code written to
  match its neighbors breaks.
- The seed fix itself is intentionally NOT attempted here (small-fixes
  bundle scope).

## Verification (2026-12-16, VP Wave B)

- Verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12` (`linux-aarch64-seed-deployed`):
  - `test/01_unit/compiler/parser_mixed_generic_close_repro_spec.spl` (`--mode=interpreter`): `2/2` PASS (`RC=0`)
  - `test/01_unit/compiler/parser_mixed_generic_close_prevention_spec.spl` (`--mode=interpreter`): `2/2` PASS (`RC=0`)
  - Live mixed-close probe emits `Unexpected token: expected Gt, found RBracket at line 1, column 38` (`7398076e89b` live)
  - `cargo test -p simple-parser --test functions`: `24/24` PASS
