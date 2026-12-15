# Self-hosted parser rejects `pub me` at module level

- **Severity:** P3
- **Found:** 2026-12-15 while fixing `backend_interp_free_me_fn_self_not_copied_back_2026-12-14`
- **Component:** `src/compiler/10.frontend/core/_ParserDecls/enum_module_body.spl`
  `parse_module_decl_with_visibility`
- **Status:** verification_pending: fixed in source on `work/selfhost-receiver-diag-20261215`; Stage 2 parse proof pending

## Reproduction

```simple
struct C:
    n: i64

pub me reset(self: C):
    self.n = 0
```

Through `parse_and_build_module` on the seed:
`[parser_error] line 4:5: expected declaration after visibility modifier` (`kind 34 text 'me'`).
Error recovery still yields `reset` with `is_mutable=true`.

## Cause

`parse_module_decl_with_visibility` has arms for `async fn`, `fn`, `extern`, `struct`,
`enum`, `class`, ... but none for `me` (token 34). The Rust seed accepts `pub me`
(`parser/src/parser_impl/items.rs`, `TokenKind::Me` after `pub`). No source in `src/` uses it yet.

## Fix (2026-12-15, `work/selfhost-receiver-diag-20261215`)

fixed on work/selfhost-receiver-diag-20261215: parse_module_decl_with_visibility routes token 34 (me) to parse_fn_decl(0) like fn, so FREE_ME is set. Spec frontend/pub_me_module_level_spec red (parser error) -> green on the seed.
