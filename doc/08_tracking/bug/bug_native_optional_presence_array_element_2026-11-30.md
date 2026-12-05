# Native Array.push accepts optional U32 values in a Boolean array

**Status:** Reproduced on ARM64 with the admitted staged Simple producer.

The generic DataFrame key projection at `6033dfa089a` attempts to append `u32?` to `[bool]`. In this expression position `.?` returns an optional value. When its operand already has type `u32?`, the language keeps that type. `Array<bool>.push` should diagnose the incompatible argument. The producer accepted it, and the resulting join saw the wrong validity values and exceeded its exact seven-pair bound. [Simple syntax reference](../../07_guide/quick_reference/syntax_quick_reference.md#existence-check---returns-t)

```simple
val key = key_of(record)
values.push(key ?? 0u32)
present.push(key.?)
```

In the exact binary, the second append calls `rt_is_some`, then unpacks the original option and uses integer boxing before append. The compiler should reject the source before generating that call. The test compiled with native LLVM and `SIMPLE_NO_STUB_FALLBACK=1` and uses regular callbacks returning `u32?` from typed record fields.

Reproduction packet `/tmp/simple-dataframe-join-key-native.jAw1Pg` contains `check-key-join-diagnostic`, `diagnostic-run.log`, and `inspect-key-values.log`. The diagnostic run exits 25 with `db-join-output-limit`. The direct-column case in the same test succeeds.

Add a source rejection test for the invalid argument, covering the full and sliced builder implementation paths. Add a positive test for an explicit Boolean branch with `Some(0u32)`, a nonzero value, and `None`. The join projection now uses an explicit Optional binding and appends Boolean literals.
