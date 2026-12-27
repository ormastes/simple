# Native: an absent optional struct key reads the field of a missing record

**Status:** FIXED (P1, verified 2026-12-27 wave1a-vp-verify)
**Date:** 2026-12-24

`var d: Dict<Sid, i64>` with `struct Sid: id: i64`, and a key `k: Sid?` that is `None`.

| Operation | Before | After |
|---|---|---|
| `d[k] = v`, `d[k]`, `d.contains(k)`, `d.remove(k)` (run) | dies from a signal | exit 1, `dict key of type '…Sid?' is None; an Optional struct key must be Some` |
| `d.get(k)`, `d.contains_key(k)` (generated calls) | no check | same check |
| `d.set(k, v)` | the message | the message |

Such a dictionary is keyed by the field of the struct. `option_dict_key_payload_v1` opened the optional before the
key code saw it, so the check in `canonical_struct_dict_key_v1` found a plain record. It now calls
`dict_key_some_payload_v1`, the same check.

- Reproducer: `test/01_unit/compiler/mir/optional_struct_dict_key_none_native_spec.spl`
- Prevention: `test/01_unit/compiler/mir/struct_keyed_dict_key_lowering_spec.spl`, red since 2026-12-20 or earlier
- Origin: 51317ac0195 (2026-11-19), from its diff; not run
