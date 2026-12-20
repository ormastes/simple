# P3a MIR: `<` between two values of a `unit` type has no operator implementation

- **Date:** 2026-11-30
- **Status:** fixed in source on release by `ce78c7d700d`; lane-only backport in the frozen tree
- **Area:** MIR lowering of comparisons on `unit` (newtype) values
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…`, built from frozen `be698e8279c`

## Symptom (measured, P4 run 12, worker 1)

```
module=lib.common.contracts.container.lifecycle_journal_v1
unresolved method call: operator overload for struct ContainerJournalGenerationV1
```

The source is `journal.generation < ContainerJournalGenerationV1(0)` at
`src/lib/common/contracts/container/lifecycle_journal_v1.spl:104` and `:178`
in the frozen tree. P3a MIR looks for an operator implementation on the unit
struct and finds none.

## Fix on release

`ce78c7d700d` compares the carried value: `journal.generation.value < 0`.

## Lane workaround

The two lines of `ce78c7d700d` are backported into the hand-compile tree
(`/home/yoon/dev/simple-p4-spabtest-20261130`), tagged
`@workaround bug=p3a_unit_comparison_no_operator_impl_2026-11-30`. P3a then
compiled the module on the positional per-file route (7 objects; the module
object defines `__module_init_src_lib_common_contracts_container_lifecycle_journal_v1_spl_dynamic`).
Nothing on release changes.

## Not yet known

Whether P3a lowers `<` on other `unit` types the same way; only this module
failed in the P4 pool.
