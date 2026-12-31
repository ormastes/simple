# A union return type on a method loses the method body

`parse_class_body_method_typed` (`src/compiler/10.frontend/core/parser_decls_use.spl:680`)
reads the return type with `parser_parse_type()`, which stops before `|`. The
next token is then not `:`, so the method is taken as a signature without a
body. Free functions use `parser_parse_type_with_union()`.

Measured 2026-12-31 on linux_aarch64 with `src/app/check/main.spl` built
natively from release dc0e2d5e8b4 (before #22786). The method is
`fn g(k: i64) -> i64 | CErr:`.

| place and body | reported |
|---|---|
| class body | 3 `E0002`, the first at the bar |
| struct body | 3 `E0002` (built from release 5455f1b143e) |
| `impl P:`, `val a = k + self.n` / `a` | `E1003: expected i64, found ()`: the body is gone |
| `impl P:`, an `if` with `return` before that | `E1001: unresolved name: k` and `self`: the rest is read outside the method |
| `impl P:` with `Result<i64, CErr>` instead | nothing |
| free function | the bar is accepted; `E1003` because the value is `i64` |

## In the module resolver

The methods are in `impl ModuleResolver:`, so the bar itself is not reported.
Lines on that release:

```
manifest.spl:85:28: error[E1001]: unresolved name: init_path
manifest.spl:94:24: error[E1001]: unresolved name: self
manifest.spl:94:52: error[E1001]: unresolved name: dir_path
manifest.spl:111:24: error[E1001]: unresolved name: self
manifest.spl:140:24: error[E1001]: unresolved name: self
manifest.spl: function 'main' returns a value but declares no return type
resolution.spl:50:13: error[E0002]: unexpected token
```

Lines 85 to 97 are the body of `load_manifest`; `resolution.spl:50` is a tuple
binding in the body of `resolve`. #22786 declares `Result` in both files, and
these errors are gone. (`manifest.spl` also shows `E1011` for
`SymbolComponents` in the per-file checker, with and without #22786.)

Status: open. The parser is not repaired.
