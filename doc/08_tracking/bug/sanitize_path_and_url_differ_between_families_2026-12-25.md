# `sanitize_path` and `sanitize_url` gave different answers in different library families

**Status:** FIXED (P2, verified 2026-12-27 wave1a-vp-verify)

`std.security.sanitize` had three copies. An import from an application, a spec
or an asynchronous module found the loose one, a module of `nogc_sync_mut` the
strict one.

| Input | Loose copies before | Strict copy before | Now, everywhere |
|---|---|---|---|
| `sanitize_path("/etc/passwd")` | `Ok` | `Err` | `Err` |
| `sanitize_path("C:\x")` | `Ok` | `Ok` (the comparison never matched) | `Err`, also for `C:x` |
| `sanitize_url("ftp:x")`, `"file:/x"`, `"gopher:x"`, `"mailto:a@b"`, `"page.html"` | `Ok` | `Err` | `Err` |
| `sanitize_url("//host")`, `"/\host"`, a tab, a line break or DEL inside | `Ok` | `Ok` | `Err` |

- One source, `src/lib/nogc_sync_mut/security/sanitize.spl`; the other families forward to it.
- New `sanitize_url_path` for the path of a request: one slash first (`//` and
  `/%2f` name a host), no backslash, no control character, no `..`, no null byte. Its result is not a file path.
- No code in `src` or `examples` used the loose copies of these two functions.

Tests: `test/01_unit/lib/security/sanitize_spec.spl`, through all four families.

## Open

- Run in the interpreter and compiled by the seed JIT; not in a native program.
