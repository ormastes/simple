# Compiled `Result ?? default` yields a raw pointer

- **Status:** open (compiler); callers worked around
- **Found:** 2026-12-23, media editor, `simple run` (Cranelift JIT)
- **Severity:** high: silent wrong value, no diagnostic that names the line

## Reproduction

```simple
fn ok(f: i64) -> Result<i64, text>:
    Ok(f)
fn main():
    print "{ok(48) ?? 0}"
```

| Engine | Output |
|---|---|
| interpreter | `48` |
| JIT | a pointer-sized number, e.g. `2837171132545` |

`Option ?? default` is right in both engines. The JIT only logs `declared
return type mismatch admitted ... expected Int found Enum "Result"`.

## Workaround

`match` on the Result. See `src/media/core/project.spl` (`sample_at`) in
`ormastes/simple-media-editor`; its `contract_kit_spec` is red under
`SIMPLE_JIT_SPEC_ENTRY=1` with `??` and green with `match`.

## Expected

Unwrap the `Ok` payload, or refuse to compile `??` on a Result.
