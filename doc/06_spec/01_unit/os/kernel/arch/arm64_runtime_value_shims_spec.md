# ARM64 kernel runtime value shims

These source checks cover REQ-SSPEC-OS. They inspect the fs-exec shim and its
runtime providers. Run `sh scripts/check/check-simpleos-arm64-runtime-owner-contract.shs --string-lifetime`
for the QEMU ownership checks. The complete fs-exec link is a separate gate.

## exports the value conversion helpers

```simple
val src = file_read_text(SHIMS)
expect(src.contains("@export(C)\nfn rt_value_truthy(v: i64) -> i8:")).to_equal(true)
expect(src.contains("@export(C)\nfn rt_any_to_int(v: i64) -> i64:")).to_equal(true)
expect(src.contains("@export(C)\nfn rt_to_int_dynamic(v: i64) -> i64:")).to_equal(true)
```

## exports the array helpers over the inline-items RuntimeArray

```simple
step("Check provider ownership and ARM64 array layout")
val src = file_read_text(SHIMS)
expect(src.contains("@export(C)\nfn rt_array_data_ptr(array: i64) -> i64:")).to_equal(true)
expect(src.contains("fn rt_array_fill_span(")).to_equal(false)
val boot = file_read_text("examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c")
expect(boot.contains("int64_t rt_array_fill_span(")).to_equal(true)
expect(src.contains("@export(C)\nfn rt_array_is_byte_packed(array: i64) -> i64:")).to_equal(true)
expect(src.contains("@export(C)\nfn rt_typed_bytes_u8_data_at(data: i64, index: i64) -> i64:")).to_equal(true)
expect(src.contains("@export(C)\nfn rt_numeric_contains_u64(array: i64, value: i64) -> i8:")).to_equal(true)
expect(src.contains("val A64_ARRAY_ITEMS: u64 = 16")).to_equal(true)
expect(src.contains("rt_arm64_array_len_ptr(p)")).to_equal(true)
```

## keeps the shim module in the fs-exec closure

```simple
val src = file_read_text(ENTRY)
expect(src.contains("use os.kernel.arch.arm64.runtime_value_shims.{}")).to_equal(true)
```

## leaves string release to the ARM64 runtime allocation owner

```simple
step("Check the fs-exec shim and ARM64 string release provider definitions")
val shims = file_read_text(SHIMS)
val boot = file_read_text("examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c")
val owner = file_read_text("examples/09_embedded/simple_os/arch/arm64/boot/arm64_string_owner.inc.h")
expect(shims.contains("fn rt_string_free(")).to_equal(false)
expect(boot.contains("arm64_string_owner.inc.h")).to_equal(true)
expect(owner.contains("int64_t rt_string_free(int64_t value)")).to_equal(true)
```

## unwraps Option/Result with a default like the rt_unwrap_or_trap twin

```simple
step("repro: src/os/port/initramfs_validate references rt_unwrap_or_value(value, default) -> i64")
val src = file_read_text(SHIMS)
expect(src.contains("@export(C)\nfn rt_unwrap_or_value(value: i64, default_val: i64) -> i64:")).to_equal(true)
expect(src.contains("rv_unwrap_or_pick(")).to_equal(true)
```
