# Self-hosted Cranelift refuses `x?` on an optional in a function without a return type

- Status: FIXED (P2, verified 2026-12-27 wave1a-vp-verify)
- Severity: P2
- Fixture: `test/fixtures/repro/vpclean_l3/try_optional_in_unit_fn.spl`

    <stage2> compile test/fixtures/repro/vpclean_l3/try_optional_in_unit_fn.spl --format=native --backend=cranelift -o out

Expected `x=4`. S2C (sha256 `e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b`, linux_aarch64) exits 1 with
`arguments of return must match function signature`. A block passed to a function fails the same way. LLVM builds this form.

By reading: `lower_try_expr` ends the absent branch with `terminate_return(Some(none_handle))` and does not check for a Unit
function. `cranelift_unit_fn_return_unit_value_2026-10-24` is the same fault for `return ()`.

Log: `~/.cache/vpclean-20261223/l3/l3d_logs/try_optional_in_unit_fn.cranelift.log`, sha256
`bd0ec7791f88e800b5fb3a37ecf6a121e08592384aa099ac323a2b0ebe0f186d`.
