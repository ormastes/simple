# rc.76 bootstrap compat: `.len()` on a borrowed `&mut [u8]` (2026-12-13)

Status: workaround in place; remove when the condition below holds.

## Constraint

Compiler fix `dab7e4ddffb` ("fix(mir): route .len() on a borrowed &[T] /
&mut [T] to rt_array_len") is not in the published bootstrap compilers
(rc-1.0.0-rc.76 Linux, rc.74 used by GitHub Cycle A). Those compilers fail MIR
lowering fatally on `out.len()` where `out: &mut [u8]`:

```
unresolved method call: len route=runtime-fallback ... receiver_has_type=false
```

so any build of the `release/1.0.0` tip from a published RC stopped at
`src/lib/common/cache_host_authority_v1.spl:177:76` and `:303:76`.

## Sites

Scan of `src/**/*.spl` (excluding `src/compiler_rust/**`) for `.len()` on a
binding typed `&[T]` / `&mut [T]` / `&text`: only the two wrappers below.
The other `&mut [u8]` declarations are extern parameters (`upx_get_path`,
`spl_wffi_call_i64_into_bytes`) whose callers pass plain `[u8]` locals.

- `cache_host_pread_receipt_v1` — `src/lib/common/cache_host_authority_v1.spl`
- `cache_host_pread_sealed_v2` — same file

Both now take the capacity through `_cache_host_bytes_capacity_v1(bytes: [u8])`,
whose `bytes.len()` lowers to `rt_array_len` on old and new compilers alike.

## Removal condition

Once an RC that contains `dab7e4ddffb` is published and is the bootstrap
compiler for every lane (Linux, Cycle A), restore `out.len()` at both sites and
delete `_cache_host_bytes_capacity_v1`. The regression spec
`test/01_unit/compiler/mir/borrowed_array_param_len_lowering_spec.spl` keeps
the compiler-side fix pinned.
