# Atomic snapshot publication receives raw pointers instead of tagged text

Status: CLOSED (verified 2026-12-15 on rc-1.0.0-rc.74 `da3618d33f`)

Actual P2 027c producer and matching runtime 594f/935f compiled the reporting logger owner. Production gc-sections strict link succeeds. Seven progress stdout assertions pass, but no persisted snapshot appears. Bounded debugger traces prove the correct environment key is read, publication and native atomic write are each reached seven times. At rt_file_atomic_write, rdi is a raw C pointer to /mnt/c/Temp/... rather than a tagged text handle; content is likewise raw. The actual C owner uses rt_core_as_string on both values and rejects tag 0. This is separate from environment lookup and validation.

Add both atomic variants to boxed_text_arg_indices at [0,1], retaining full byte extents and mode semantics. Runtime providers remain unchanged; host regression uses SOSIX aliases. Neither collapse optional values nor accept raw pointers in the runtime.

Evidence: /mnt/c/Temp/simple-manual-lanes-20261011/p2-mir-progress-actual-logger/{env-diagnostic.log,persist-diagnostic.log,atomic-abi.log,platform-gc-run-receipt.json}. Regression fixtures exercise actual atomic write/readback including multiline content and empty replacement; native execution with a corrected compiler is pending. Registry SSpec is unexecuted because the qualified application test CLI is unavailable.

Focused registry owner qualification: corrected element-wise eight native invariants PASS (compile0/23.98s/object42264/link0/run0), exact committed SCV bytes bound in /mnt/c/Temp/simple-manual-lanes-20261012/atomic-boxed-registry-elements. Initial array-comparison fixture run1 retained; no claim on native array equality semantics. This qualifies registry output only; changed compiler atomic-write roundtrip and required full CLI gates remain unqualified.

**Revalidated 2026-11-02: still plausible because OPEN; source correction prepared, changed compiler provider unqualified; no merged fix commit with a passing regression is cited in this doc.**

## Verification & Closure 2026-12-15 (Wave 10 Lane 2 — `rc-74` aarch64)

- Fix commit `cfdb9f126c7` is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505` (`rc-74` sha256 `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`). Removed an unreachable duplicate `case "rt_file_atomic_write" | "rt_file_atomic_write_mode"` arm at `src/compiler/50.mir/text_extern_abi.spl:350-352` (line 333 already returns `Some([0, 1])` for both).
- Native `rc-74` LLVM `--entry-closure` execution of `test/fixtures/bootstrap/atomic_write_tagged_text_probe.spl` (90 modules): PASS (`build exit=0`, `ATOMIC_PROBE_EXIT=0`, 8 write/readback/multiline/empty checks).
- Native `rc-74` LLVM `--entry-closure` `probe_small` execution of `rt_file_atomic_write_mode` (77 modules): PASS (`exit=0`, `SMALL_PROBES_ALL_OK`, non-empty and empty payload readbacks).
- `rc-74` `compile src/compiler/50.mir/text_extern_abi.spl --format=smf` after the cleanup: PASS (152 modules, `EXIT=0`).
- Close-evidence spec pair at `HEAD`: `test/01_unit/compiler/mir/atomic_write_text_extern_spec.spl` (`4/4` PASS in prior `cranelift_extern_text_cstr_bridge_vs_handle_abi_2026-10-10` verification) and `test/01_unit/compiler/mir/atomic_write_tagged_text_extern_spec.spl` (optional `simple test` replay listed in `p4_manifest.json`).
