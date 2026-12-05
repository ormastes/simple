# `@unsafe` on a function with a body is not enforced at its call sites (2026-12-01)

**Status:** lint-enforced (warn + CI ratchet), compile-time enforcement open. **Severity:** safety-contract gap (no crash on its own).

## Symptom

A `pub fn` marked `@unsafe(reason: ..., capabilities: [...])` can be called
from safe code with no `unsafe(capabilities: [...]):` block, and nothing
rejects it.

Reproducer (`no_unsafe.spl`):

```simple
use std.nogc_sync_mut.io.descriptor_stat_v1.{descriptor_stat_word_v1}
fn main():
    print "{descriptor_stat_word_v1(0, 3)}"
```

`descriptor_stat_word_v1` is `@unsafe` (raw read from a caller-supplied
address) as of the fix that introduced this record.

| tool | result |
|---|---|
| seed interpreter `f43f68c218e` `run` | runs, prints `0` |
| `scripts/check/lint-cached.shs` with `bin/local/simple` | `PASS — 0 error(s)` |

## Impact

The attribute is a declaration, not a check: the codebase's `@unsafe pub fn`
pattern (`async_ref.spl`, `lockless_i64_core.spl`, `descriptor_stat_v1.spl`,
...) relies on reviewers, not tooling, to keep raw-pointer and raw-index APIs
out of safe callers. The "`any` and `nil` only inside unsafe" rules depend on
the same safe/unsafe boundary.

## Expected

A call to an `@unsafe` function outside an `unsafe(capabilities: ...)` scope
that grants at least the declared capabilities is a lint error (and, once the
self-hosted checker owns it, a compile error).

## Mitigation in place

`descriptor_stat_word_v1` bounds-checks its index (0..9) and rejects a null
buffer, so the read cannot leave the fixed 80-byte layout even when called
from safe code. `descriptor_stat_snapshot_into_v1` still writes 80 bytes to a
caller-supplied address and is protected only by the attribute.

## Enforcement (2026-12-01)

**Lint rule `unsafe_call_site`, code `UNSAFE-CALL-001`, level warn**
(`src/compiler/90.tools/lint/rules/unsafe_call_site_rule.spl`, registered in
`static_rules.spl`, default and strict level `warn`). A call to an `@unsafe`
function — a body `fn`, an `extern fn`, or the `unsafe extern fn` keyword form —
is flagged unless it is lexically inside a scope that grants at least the
callee's declared capabilities:

| scope | grants |
|---|---|
| `unsafe(capabilities: [a, b]):` / `danger(...)` block | exactly `a, b` |
| `unsafe(...)` header with no `capabilities:` key, bare `unsafe:` / `danger:` | everything (legacy, unrestricted) |
| one-line `unsafe: expr` / `unsafe(capabilities: [..]): expr` | that grant, for the rest of the line |
| body of an `@unsafe(capabilities: [..])` fn | that fn's list |

Enclosing scopes union. Capabilities compare by canonical name
(`00.common/assurance/unsafe_capabilities.spl` spellings: `raw_ptr`, `ffi`,
`mmio`, `inline_asm`, `type_erasure`); the check is "declared ⊆ granted". An
`@unsafe` with no capability list is satisfied by any unsafe scope. Closures are
lexical: a lambda written inside an unsafe block is covered by it. String
`{...}` interpolation is scanned, so the reproducer above is flagged:

```
src/app/no_unsafe_repro_tmp.spl:3:13: warning[UNSAFE-CALL-001]: call to `@unsafe` fn `descriptor_stat_word_v1` outside an `unsafe` scope (requires [ffi, raw_ptr])
```

Callee resolution: same-file top-level declarations, plus names imported with
`use m.{f, g as h}`, `use m (f)` or `use m.*`, where `m` is resolved by the W0407
resolver (`use_resolution_module_file` in `35.semantics/lint/use_resolution.spl`:
`std` -> `src/lib`, numbered `NN.<seg>` directories, `compiler.core` alias).

**Ratchet** `scripts/check/check-unsafe-call-site-ratchet.shs` (sh/awk twin,
no binary, ~17-40 s whole-tree depending on load, `--selftest` first), baseline
`scripts/check/unsafe_call_site_baseline.txt`: **3,309 existing sites in 311
files** at introduction (largest: `compiler/70.backend` 442,
`lib/nogc_sync_mut` 1,174, `lib/gc_async_mut` 685). A file whose count rises
above its baseline fails. Wired as the `ci` tier row
`ci-unsafe-call-site-ratchet` (job `code-idiom-gates`, full checkout); too slow
for the 20 s push / ~60 s local budgets. Run by hand:
`sh scripts/check/check-unsafe-call-site-ratchet.shs` (`--census` per file,
`--generate-baseline` for reviewed decreases only). The twin agreed with the lint
on 7 cross-checked files (`host_dns.spl` 1, `volatile_required.spl` 3,
`dyn_facade.spl` 2, `tls_stream_client.spl` 4, `sffi/fs.spl` 0,
`99.loader/parser_structural_mask_mapper_v1.spl` 1,
`os/compositor/hosted_backend_sdl2.spl` 4). Lint cost: on the 273-line
`parser_structural_mask_mapper_v1.spl` (`bin/local/simple`, 52971920 bytes,
2026-12-01 14:31) the whole lint took 56.4 s / 49.8 s with the rule and 53.5 s
without it at load ~26, i.e. inside run-to-run noise; files with no `@unsafe`
and no `unsafe extern` text skip declaration scanning entirely.

Spec: `test/01_unit/compiler/lint/unsafe_call_site_rule_spec.spl` (13 examples:
safe call flagged; unsafe/bare/inline scope accepted; missing capability
flagged; `@unsafe` fn body accepted, also across a multi-line signature; flagged after the block ends; nested
closure accepted; extern call flagged, declaration not; non-`@unsafe` fn,
method call, comment, string not flagged; multi-attribute declaration
collection; imported/aliased name; the reproducer through real import
resolution, plain and aliased).

## Residual gaps

- **Compile-time enforcement.** The attribute still does not reach HIR/MIR
  (parser metadata only), so `run` and `compile` accept the reproducer. Only lint
  and the CI ratchet see it.
- **`@unsafe` methods** (280 indented `@unsafe` declarations) are not resolved:
  `x.m(...)` needs the receiver type. Method calls are never flagged.
- **Re-exports** through `__init__.spl` (`export use ...`) and module-qualified
  calls (`use m` then `m.f(...)`) are not followed.
- **A callee passed as a value** (`apply(raw_fn)`) is not a call and is not
  flagged.
- The 3,309 baseline sites are real debt: about 1,260 call an `@unsafe extern
  fn` from safe code (SFFI009 reports those too, at `allow`) and about 2,050 call
  an `@unsafe` body function (top callees: `llvm_loader._lc1.._lc4`, `_u8_at`,
  `cranelift_iconst`, Vulkan SFFI helpers, `sffi/io.path_absolute`). Shrinking it
  is a follow-up; the lint level can move to `deny` once the baseline is empty.
- **Where the ratchet runs.** `code-idiom-gates.yml` triggers on pushes to
  `main` and on PRs labelled `ci:full` (also `release/**` PRs), plus
  `workflow_dispatch`; a plain push to `release/1.0.0` does not run it. The
  baseline is keyed by path, so moving or renaming a baselined file fails the
  ratchet until the baseline is regenerated.
