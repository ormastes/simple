# `simple run` on a spec with its own `fn main` exits 0 although a case fails

**Status:** OPEN (P1)

Smallest example (`x_spec.spl`):

```simple
use std.spec.*

fn main() -> ():
    describe("a spec with a main of its own", fn() -> ():
        it("fails", fn() -> ():
            expect(1).to_equal(2)
        )
    )
```

Measured on 2026-12-24 with the Rust seed `bin/local/simple` (linux_aarch64),
library at b01269e70b1. Every run printed or counted the failed case.

| Command | with `fn main` | without `fn main` |
|---|---|---|
| `simple run` | **exit 0, no verdict line** | exit 1, verdict line |
| `SIMPLE_JIT_SPEC_ENTRY=1 simple run` | **exit 0, no verdict line** | exit 1, verdict line |
| `SIMPLE_EXECUTION_MODE=interpret simple run` | exit 1, verdict line | exit 1, verdict line |
| `simple test` | exit 1, failed | exit 1, failed |

Real case: `test/01_unit/lib/database/pure_database_schema_v3_spec.spl` prints
"12 examples, 1 failures" and exits 0.

Cause (read in the source): a file with a `main` runs on the JIT. Compiled cases
are counted in the `rt_bdd_*` runtime. Only `finish_jit_spec_entry`
(`src/compiler_rust/driver/src/exec_core.rs`) hands them to the driver, and it is
called only if the driver wrote the `main` itself (`if spec_entry`). Otherwise
`get_test_results()` is empty, so `bdd_failure_exit_code` and
`report_spec_file_verdict` (`cli/basic.rs`) take the file for an ordinary program.

Effect: a script that trusts the exit code of `simple run <spec>` counts such a
spec as green. Until the repair, read the "N examples, M failures" lines, or use
`simple test`. A repair must keep the exit code of an ordinary program whose
`main` runs no case.
