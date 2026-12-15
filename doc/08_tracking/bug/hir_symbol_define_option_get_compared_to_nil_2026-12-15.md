# `hir_types.spl` define compares a `Dict.get` Option to `nil`

- **Severity:** P2 (HIR lowering cannot run under the self-hosted interpreter)
- **Found:** 2026-12-15 while gating `work/free-me-copyback-20261215`
- **Component:** `src/compiler/20.hir/hir_types.spl:519-522`
- **Status:** closed (2026-12-15, `work/followup-small-fixes-20261215`)

## Cause

```simple
val existing = self.scopes[self.current_scope.id].symbols.get(name)
if existing != nil and not is_canonical_class:
    return SymbolId(id: self.scopes[self.current_scope.id].symbols[name])
```

On the self-hosted interpreter `Dict.get` returns `None` for a missing key and
`None != nil` is true, so the first define of a name takes the "already registered"
branch and the bracket read fails: `dict key not found at src/compiler/20.hir/hir_types.spl:522:37`.
Nil-option-reader class (NIL-UNSAFE-001); `existing.is_some()` is the reader that is right
for both `None` and flat nil.

## Evidence

- `interpreter_free_me_receiver_copyback_e2e_spec` (source -> frontend -> HIR -> backend
  interpreter) on `stage2_freeme_1b42f6d`: that runtime error, 1010 s, 5.84 GB RSS.
- Fable's 20-line probe (`d.get(k) != nil` then `d[k]`) fails identically on
  `stage2_freeme_1b42f6d` and release `stage2_relctl_a38e299`; no free `me` involved.

The e2e spec is held out of the free-me PR until this lands.

## Resolution (2026-12-15)

All five scope-symbol readers in `hir_types.spl` (`define_with_binding` x2,
`bind_local_type_if_free`, `local_type_binding_raw`, `unbind_local_type`) use
`contains_key`. On `stage2_relctl_7a44eb2`, release `hir_types.spl`:
`dict key not found at hir_types.spl:522:37` and `:621:9`; with the fix
`symbol_table_option_reader_stage2_spec` passes 2/2 (142 s, 1.7 GB). The lexical
define cases now get past :522 and stop at the unbound `rt_dict_contains`
extern (`stage2_run_lane_unbound_rt_dict_contains_2026-12-15`). Seed: all three specs green.
`check-nil-option-reader-mix.shs` does not see `Dict.get` call readers, so its
baseline is unchanged.
