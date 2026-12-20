# Native extern guard memory regression

Run `bin/simple test test/03_system/compiler/native_extern_guard_budget_spec.spl`
on Linux with GNU time and timeout. Set `SIMPLE_BINARY` to the self-hosted
compiler under test. The fixture enables parallel sharding in the parent
to exercise the guard's local build settings.

REQ-SSPEC-SYSTEM requires a successful guard within 240 seconds. The control
must print `ctrl-ok` and exit 7 in the same run. Default and strict linking
must both reject `lane_definitely_absent_probe` with a named diagnostic.

GNU time reports the largest individual process RSS, in KiB. The regression
ceiling is 4 GiB, rounding up the driver's 3,800,000 KiB parse worker estimate.
This measure does not sum concurrent processes. The separate unit test checks
that the three compiler calls each use one thread with sharding off.
