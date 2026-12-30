# Carbon version gate: gaps left after the fail-closed fix

- **Status:** CLOSED (2026-12-25: all four residual gaps fixed in `scripts/build/build-carbon-libs.shs`; verified with `test/01_unit/scripts/carbon_gate_residual_gaps_repro_spec.spl`, `test/01_unit/scripts/carbon_gate_residual_gaps_prevention_spec.spl`, and `test/01_unit/scripts/build_carbon_libs_test.shs`)
- **Source:** `scripts/build/build-carbon-libs.shs` (line numbers at the commit that files this)
- **Found by:** review of `carbon_version_gate_pass_after_interrupt_2026-12-23`

## carbon_gate_base_row_awk_status_unchecked_2026-12-23

P2, line 915. Confirmed by a run in the Fable review of fd82737fced: the awk calls that read _prev_sv, _prev_amaj and _broots have unchecked status. An awk that failed only on {print $5} still gave PASS on an unbumped interface change. Fix: read the base row once and check its status and field count.

## carbon_gate_full_tmpdir_empty_file_list_2026-12-23

P2, line 711. By reading only, not reproduced: with TMPDIR full, the find and ls-tree writes of the pack file list (lines 711 and 735) are unchecked and leave an empty list, and sha256_of_stdin ignores the status of its cat (line 75). A 0-file digest row is well formed, so it can pass. Fix: check the writes, and refuse a 0-file row for a pack whose roots exist.

## carbon_gate_signal_error_line_in_redirected_file_2026-12-23

P4, line 67. A signal while a function runs with stdout redirected writes the ERROR line into that file, not to the terminal. The exit code is still 143 and no PASS is printed. Fix: keep a copy of stdout and print the verdict there.

## carbon_gate_selftest_count_text_stale_2026-12-23

P4, line 1854. The PASS text said 11 although cases were added. It now says 13, and carbon_compiler_lib_cutover_spec.spl compares it with its own list of cases. Still open: the number is typed by hand in the script, so a new case needs an edit in both files. Fix: count the cases in the script.
