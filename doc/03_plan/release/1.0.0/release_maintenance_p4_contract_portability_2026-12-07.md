# Release maintenance — P3/P4 shell contract Windows portability

The actual bootstrap phase3/phase4 contract fixture on Windows failed at Step B with "simple_test_runner not built with --no-library-units". The trace contract matched only the Unix output name; Windows fixture output is simple_test_runner.exe. The build flag itself was already present.

Change only the assertion to accept the optional .exe suffix, still requiring the exact essentials path and --no-library-units argument. The fixture's existing Unix name remains accepted.

Verification: full scripts/bootstrap/tests/bootstrap-phase3-phase4-contract-test.shs on isolated Windows worktree, parent 7ee2bddc547bfd26fb6d15e931f17cec37c0e368, exit 0, "PASS - bootstrap phase3 & phase4 contract". This is executable shell contract evidence using the fixture's mock producer, not a claim of native P3/P4 qualification or a source compiler PASS. The native bootstrap remains a separate prerequisite.
