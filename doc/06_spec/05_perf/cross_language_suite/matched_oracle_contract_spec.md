# Matched algorithm output admission

Executable: `test/05_perf/cross_language_suite/matched_oracle_contract_spec.spl`

The SSpec invokes the actual canonical runner's
`--selftest-matched-oracle` command and checks both successful exit and
the success marker. The self-test uses the same timed-execution
observer as the opt-in algorithm cases.

It checks exact LF and CRLF output, rejects incorrect checksums,
rejects preceding output even when the final line matches, rejects
stderr, rejects nonzero exit, and verifies that the fixed manifest
arguments reach the program. When both Python and native timing
support exist the two paths are exercised separately.

The second scenario invokes the same entry with zero measured runs and
negative warmups and asserts exit 2 plus the typed error marker.
