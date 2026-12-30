# export_sdoctest_spec rewrites a checked-in notebook

**Status:** CLOSED (24 Dec 2026): the spec writes to the temp directory, and a second spec checks the fixtures from outside

`test/01_unit/app/simple_lab/export_sdoctest_spec.spl` wrote `fixtures/hello.ipynb` and `hello_sdoctest.md` on each run. `ipynb_serialize` orders the members
in another way than the checked-in notebook, so the working tree was changed after a test run and the change could go into a commit.
`jupyter_kernel_export_comm_spec` already writes to the temp directory. `return_label_validation_spec` and `23_screenshot_spec` do not name
the file.

The spec writes to a directory of its own under the temp directory now. It exports the checked-in notebook as well as the written one. Its last
case compares both fixtures with their text at the start of the run.

Runs (Rust seed 21c05364c248, interpreter): 13 of 14 with the new case and the old writes, 14 of 14 now, and `git status` shows no fixture.
Not closed: one spec is both reproducer and prevention, and a close needs two.
