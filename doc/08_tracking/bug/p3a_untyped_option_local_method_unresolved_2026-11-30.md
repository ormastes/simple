# P3a MIR: `is_none` / `unwrap` unresolved on an untyped local bound to `text.to_int()`

- **Date:** 2026-11-30
- **Status:** fixed in source on release by `83f01779b32`; lane-only backport in the frozen tree
- **Area:** MIR method resolution on an Option local without a declared type
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…`, built from frozen `be698e8279c`

## Symptom (measured, P4 run 13)

```
[go-to-end] failed stage=mir module=lib.nogc_async_mut.container.pure_adapter_v1:
MIR lowering error: unresolved method call: is_none route=runtime-fallback key=::is_none owner=
struct_method_syms=no record_instance_method=n/a lookup_method_in_type=no
at .../src/lib/nogc_async_mut/container/pure_adapter_v1.spl:129:8
```

and the same for `unwrap`. The frozen source is:

```
val attempt = fixed[1].to_int()
if attempt.is_none(): return Err("pure-container-request-attempt-invalid")
```

The local has no declared type, and MIR resolves no owner for the method.

## Fix on release

`83f01779b32` types the local: `val attempt: i64? = fixed[1].to_int()`.

## Lane workaround

The same one-line change is backported into the hand-compile tree
(`/home/yoon/dev/simple-p4-spabtest-20261130`), tagged
`@workaround bug=p3a_untyped_option_local_method_unresolved_2026-11-30`, and
the module is compiled by hand with P3a after the pool. Nothing on release
changes.

Related, older: `untyped_optional_arm_join_typed_as_i64_2026-11-06`,
`enum_payload_type_mismatch_untyped_option_match_2026-10-24`.
