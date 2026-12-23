# Bug rows of the groups "seed / CI", "other platform" and "other components"

2026-12-23, linux_aarch64. Seed: sha256 21c05364c2482bf9 (source b386ec97518 plus the format spec change).
Self-hosted: rc.78 Stage 2, sha256 73715301, built from 780272508af. Every run had a limit of 4 GB.

## seed_nested_call_rfind_missing_2026-11-15: closed

270aab461f0 fixed the seed on 2026-11-26. 8e96296d9e6, which the record and the commit message of c4ad9ddd17f
name, is only the failing spec. c4ad9ddd17f removes the workaround from `lint_star_import.spl`. After it:
`star_import_fix_edit_spec.spl` 8 of 8 and `wa_src_lane3_workarounds_spec.spl` 7 of 7. Item 5 of the second spec
now expects the chained call.

The record kept the workaround for frozen Stage 1 seeds. There are none: `bootstrap-from-scratch.sh` builds the
seed from the same tree, refuses one with another input fingerprint (line 4149), and runs it with
`SIMPLE_NATIVE_BUILD_RUST=1` (line 5419), so the seed interprets no Simple lint code in the build. An older seed
can only be given by hand (`SIMPLE_ALLOW_STALE_RUST_SEED=1`, `phase1.sh --seed-bundle`).

## bootstrap_portability_stale_owner_contracts_2026_10_12: closed

`check-bootstrap-portability.shs`: "Bootstrap portability contract PASS", exit code 0. The owner contract test
had drifted itself: it removed `MirLowering.new_for_target`, which the driver no longer calls. 5adb4b76b39
corrects it and adds a spec that runs it. The gate and the test only read source text, so their result does not
depend on the operating system. The FreeBSD virtual machine run belongs to
`bootstrap_portability_prefix_owner_drift_2026_10_12`, which stays open.

## checked_in_seed_stale_vs_release_miscompiles_aot_2026-11-06: closed

The binary of the record is no longer in git, and git has no other `simple` binary. The record asks for a new
seed or for a check of the seed's age in every script that produces AOT output. Four check scripts had that
check. Two guest probe scripts (`scripts/os/clang_argv_tokenize_probe_run.shs` and
`text_char_at_store_probe_run.shs`) did not; ab2e308ed2e adds it. `aot_scripts_require_fresh_seed_spec.spl`:
1 of 2 before, 2 of 2 after. `seed_freshness_guard_spec.spl`: 3 of 3, and 9 fixtures in the script.

Scripts that take the seed as an option are not covered by the new spec. Some of them build native programs,
for example `check-native-seed-parity.shs`.

## BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209: fixed in source, still open

1a6cf208ea0. The self-hosted Cranelift adapter, run by the seed: `7 ** -1` gave 0 before; now it prints
"negative exponent not supported for integers" and exits 1. `cranelift_int_pow_negative_exponent_spec.spl` 4 of 4.
It covers the exponents -1, the i64 minimum and -1 at run time (all stop), and 0, 0 and 5 at run time, and the u64
exponents 2^63 and max (all give a value). `cranelift_aot_call_abi_refusal_spec.spl` 6 of 6,
`cranelift_aot_module_codegen_error_spec.spl` 11 of 11.

The first version of the fixture did not pass rc.78: `MirFunction` was built without `gpu_target`,
`gpu_backend_order`, `unroll_factor`, `pipeline_ii` and `memory_banks` (5 E_ATTR_REQUIRED_UNINIT). Now rc.78 reports
0 errors for the fixture. It did not run the fixture: the 589 modules it needs do not fit in 4 GB, and the run was
killed in the HIR phase. So the values above are proven with the seed only.

14 other specs of the Cranelift adapter had the same omission and are corrected. Specs of the native instruction
selectors and other backends still have it (about 130 places); they run on the seed, which does not check it.

The rule "does this target link the hosted runtime" is written twice, and a new target has to be added to both:
`int_pow_stop_symbol` in `_MirToLlvm/core_codegen.spl` (the OS name starts with a hosted OS) and
`cranelift_links_hosted_runtime` in `cranelift_codegen_adapter.spl` (the triple contains one; an empty triple is the
host; bare metal is not hosted). They are not shared, because one gets an OS name and the other a triple.

Missing: a native run from a self-hosted compiler that contains the change.
