# Bug: Native `Dict<text, any>` lookup shifts 2-tuple pointers (`rt_value_as_int_wide`) and crashes `json_get_type`

- **Date:** 2026-12-07
- **Severity:** P1 (crashes compiled native callers using `std.common.json.parser` / `std.common.json.types`, including `scv-gateway-read` and `scv-gateway-publish`)
- **Status:** Open (workaround landed for `src/app/scv/gateway_github_*.spl` via `std.common.json.value.JsonValue`)

## Symptom

Both `scv-gateway-read.service` (`read_ref`) and `scv-gateway-publish.service` (`publish commit`) crash with:
```
Fatal: SIGSEGV at address (nil) (si_code=128: kernel-raised fault)
```
at `lib.common.json.types.json_get_type+0x39` (`val type_part = value.0`).

## Root Cause

1. `std.common.json.parser` / `std.common.json.types` builds JSON values as raw `rt_alloc(16)` 2-tuples (`("object", Dict<text, any>)`, `("string", text)`, etc.), whose heap pointers have low 3 tag bits `000`.
2. Reading an entry from `Dict<text, any>` (`fields[key]`) emits a call to `rt_value_as_int_wide` (`src/runtime/runtime_native.c:5004-5024`), which only exempts `RT_VALUE_TAG_HEAP (0x1)` (`if ((((uint64_t)value) & 0x7ULL) == RT_VALUE_TAG_HEAP) return value; return value >> 3;`).
3. A `000`-tagged tuple pointer is arithmetically shifted right by 3 (`value >> 3`), producing a non-canonical pointer passed into `json_get_type(field)`.
4. Inside `json_get_type(value: any)`, `value.0` compiles to an untagged dereference `mov (%rax), %rax`, raising `SI_KERNEL` (`si_code=128`) at address `(nil)`.

## Workaround

Migrated `src/app/scv/gateway_github_v1.spl`, `src/app/scv/gateway_github_topic_v1.spl`, and `src/app/scv/gateway_github_landing_v1.spl` to the any-free compiled-safe `std.common.json.value` (`JsonValue` + `json_parse_value_strict`), matching `src/lib/common/json/value.spl`.

## Follow-up Fix Needed

Either represent 2-tuples consistently with `RT_VALUE_TAG_HEAP` / skip `rt_value_as_int_wide` unboxing on `any` dict slots, or migrate remaining compiled callers from `std.common.json.parser` to `std.common.json.value`.
