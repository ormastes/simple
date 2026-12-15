# `compile <file>` dies on a native module name collision in `src/app/package*`

- **Severity:** P2 (every non-entry-closure self-hosted `compile` fails before its file)
- **Found:** 2026-12-15 while gating `work/free-me-copyback-20261215`
- **Component:** `src/compiler/80.driver/driver_source_pipeline_loading.spl:1515-1539`
- **Status:** open

## Reproduction

```
stage2_freeme_1b42f6d compile --emit=object src/compiler/10.frontend/treesitter/outline_decls.spl -o x.o
[first-compile-error] native module name collision after path sanitization:
  'src/app/package/registry/auth.spl' and 'src/app/package.registry/auth.spl' both map to 'ap...'
[ERROR] phase 1 FAILED
```

Same on the release control Stage 2. 21 s, 1.35 GB RSS.

## Cause

Without `--entry-closure`, compile bulk-loads the hardcoded roots `src/app`, `src/lib`,
`src/compiler`, `src/runtime` (`driver_source_pipeline_loading.spl:1515-1539`). Both
`src/app/package/registry/auth.spl` and `src/app/package.registry/auth.spl` are tracked on
`release/1.0.0`, and path sanitization maps them to one native module name. The entry-closure
path skips the bulk load.

Not renamed in the free-me lane (owner of `src/app/package*` decides which tree survives).
