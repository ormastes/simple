# TODO implementation lanes, 2026-12-31 to 2027-01-02

Host: linux x86_64. Compiler: Rust seed, sha256 `182372e453b1f4fb7e29da6f04c42bbd4507d8ad56781e8d6e41612a4a673818`.
Nothing here was run on a self-hosted compiler.

## 990 hot swap: closed

Source: release/1.0.0 at `69818d00668c58e10e82d897e6f887f555f754f4`.

| Spec (test/01_unit/compiler/loader) | Passed |
|---|---|
| hot_swap_pinning_spec | 5/5 |
| hot_swap_image_spec | 5/5 |
| hot_swap_migration_spec (state across one named ABI change) | 7/7 |
| hot_swap_stress_spec (OS threads; 0/3 with the pin check removed) | 3/3 |

Both open parts of the row are built (PR #22751). No loader path calls the migration yet: that is the bug
`hot_swap_state_migration_has_no_loader_caller_2027-01-02`.

Not run here, and outside the row: the end-to-end `hot_swap_lazy_wiring_spec` and `hot_swap_autopin_spec`, both tagged in-development.

## 709 UI libraries and 710 Chart.js: closed

Same source. PR #22848 moved the in-development cases into normal specs; each loads the real library in a
Simple page and compares the result with the value Chrome returned for the same script.

| Spec (test/03_system/feature/js/libs) | Passed | Time |
|---|---|---|
| ui_libs_sanity_spec: React, ReactDOM, Preact, jQuery, Vue, Alpine | 8/8 | 1531 s |
| chart_libs_sanity_spec: Chart.js with a bar chart | 3/3 | 835 s |

The chart case checks the chart object, not the drawn pixels. The times are from a busy machine.

## Still open

Each row names what landed and what is missing in its own note.
