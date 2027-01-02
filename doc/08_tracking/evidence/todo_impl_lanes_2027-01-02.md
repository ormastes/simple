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

Not run here, and outside the row: the end-to-end `hot_swap_lazy_wiring_spec` and `hot_swap_autopin_spec`.

## 709 UI libraries: stays open

Same source. PR #22848 moved the in-development cases into a normal spec; it loads the real library in a
Simple page and compares the result with the value Chrome returned for the same script.
`test/03_system/feature/js/libs/ui_libs_sanity_spec.spl` (React, ReactDOM, Preact, jQuery, Vue, Alpine): 8/8 in
1531 s on a busy machine. React, Preact and Vue render and jQuery edits the DOM; the Alpine case checks only that
the library loads. Missing: an Alpine component, and feature groups L1 to L5 of
`web_framework_and_new_feature_todo_plan_2026-12-31.md`, which does not count a successful load.

## 710 Chart.js: stays open

`chart_libs_sanity_spec` passes 3/3, but its bar case returns only the length of its own input. A probe of the same
page: Chart.js logs "Failed to create chart: can't acquire context from the given item", `ch.ctx` is null,
`ch.attached` is false and the dataset has no bars. Chart.js logs this instead of throwing. Nothing is drawn.

## 0 RISC-V feature detection: run on emulated RISC-V Linux

`sh scripts/check/check-riscv-vector-probe-qemu.shs` builds `runtime_native.c` for rv64gc and runs its probes as RISC-V
Linux programs under qemu-riscv64 10.2.1 (user mode, so qemu answers the hwprobe syscall, not a RISC-V kernel):

| CPU | V | vlenb | Zvfh | Zvfbfmin |
|---|---|---|---|---|
| rv64 | 0 | 0 | 0 | 0 |
| rv64,v | 1 | 16 | 0 | 0 |
| rv64,v,vlen=256 | 1 | 32 | 0 | 0 |
| rv64,v,zvfh | 1 | 16 | 1 | 0 |
| rv64,v,zvfbfmin | 1 | 16 | 0 | 1 |
| rv64,v,vlen=1024,zvfh,zvfbfmin | 1 | 128 | 1 | 1 |

The run found an error: `rt_riscv_read_vlenb` returned 0 on every CPU with V, because it read the register only in a
build for V. Both runtimes now read it when Linux reports V. Before the fix 5 of the 6 rows failed.
The row stays open: `detect_riscv_capabilities` itself has to run, in a compiled Simple program on a RISC-V Linux kernel
that knows the Zvfbfmin bit (qemu-system will do), with the extensions on and off.
Not run: that, the Rust copy on RISC-V (its instruction was assembled for riscv64gc and decodes to
`csrr a0, vlenb`), and a real RISC-V kernel or board.

## 713 GUI effects: stays open

| Spec | Passed | Time | Source |
|---|---|---|---|
| css_effects_sanity_spec: transition, keyframes, transform, CSS variable, sticky, flex, grid, fade | 8/8 | 1328 s | 69818d00668 |
| interaction_effects_sanity_spec: focus, drag, classList, DOM, delegation, rAF, smooth scroll, tooltip | 12/12 | 813 s | 69818d00668 |
| widget_effects_sanity_spec: details, tabs, dialog, carousel, dropdown | 9/9 | 1975 s | 69818d00668 |
| css_interaction_session_spec, _host_style_spec, _pseudo_spec: :hover, :active, :focus and the transitions they start | 12/12, 4/4, 15/15 | | d8b637543de |

Missing: smooth scroll. `window.scrollTo` ignores `behavior` and jumps; its case reads only the end position. The
carousel and dropdown cases read back their own inline style or class, and the tooltip case sends a synthetic event.
Most effects cases carry the value that Chrome returned; the pseudo spec compares with rows recorded in Chromium 148
and 156. All ran in the interpreter. The tree of d8b637543de also had an unrelated change of the driver (TODO 1213).

## Still open

Each row names what landed and what is missing in its own note.
