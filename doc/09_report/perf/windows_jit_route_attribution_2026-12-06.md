# Historical Windows JIT route attribution, 2026-12-06

The retained RC71 and RC73 Windows Stage 4 executables both reported interpreter fallback when asked for strict JIT execution. The RC73 input was a zero-argument `main` returning 17. Its process exited 0. These observations apply to the named compiler artifacts.

## Runtime observations

Each control used `SIMPLE_EXECUTION_MODE=jit`, `SIMPLE_EXECUTION_MODE_RECEIPT=1`, `SIMPLE_NO_BOOTSTRAP_DELEGATE=1` and `SIMPLE_NO_STUB_FALLBACK=1`. The two backend-strict controls set `SIMPLE_JIT_STRICT=1`. The whole-program control set `SIMPLE_JIT_STRICT_ALL=1`. Each ran in a fresh directory with a private user storage root.

| Control | Exit | Program observation | Raw stdout SHA-256 | Raw stderr SHA-256 |
|---|---:|---|---|---|
| RC71 backend strictness | 0 | hot_jit=415519914 | 488bc0307cb5893970a65fff93df67b41507397b72eaca27be868d5d1ad29713 | ebc2b502039616d3295c26f5f52cdf65d52a11d7895d30b4dfccea24d8409849 |
| RC71 whole-program strictness | 0 | hot_jit=415519914 | 2ca646e63fd801146dce707c1a55e5d81371e6e5f48cc0e18183928018309fa7 | ebc2b502039616d3295c26f5f52cdf65d52a11d7895d30b4dfccea24d8409849 |
| RC73 backend strictness | 0 | main returned 17 in the source | 365e94b4670da9ef9fe9a943c955373099064f23b6ee8efa103ef4178e85a1ba | 27a63abb62008596c9f3c83f789de855d0248fc950c7817c55074ab6302d7d08 |

All three emitted the following line exactly once. RC71 wrote it to stderr and RC73 wrote it to stdout.

```text
simple_execution_mode_v1 requested=jit actual=interpreter fallback=true
```

The RC71 MSVC executable SHA-256 was `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`. Its command was `--jit-threshold=10 run hot_call.spl`. The source SHA-256 was `ba925aa6470405e00cf882b428022a6d2ebe737e2b4cf9411a7ab817946a1014`. The program called `step_kernel` 50,000 times starting at 98,765, updating `x = ((x * 48271) + 12345) % 2147483647`.

The RC73 GNU executable SHA-256 was `151be9efe0a710455a1a557d9e482ef512294981f8829fb2e231050ecc5b19cb`. Its command was `run src/main.spl`. The source SHA-256 was `66f1b0eda7c10af02a7041a997c281a1b8035cceb4257e0b1210d880d485fe42`. Its isolated checkout contained the committed source before the measured invocation.

## Routing and current acceptance

At RC71 source revision `8d226d6a95bdcd854be5c912e1ffa54781485a84`, the in-process source route in `src/app/io/_CliCommands/run_commands.spl` calls `interpret_file(path)`. The driver in `src/compiler/80.driver/driver_api_interpret.spl` selects `CompileMode.Interpret`. A lower JIT threshold does not override that top-level route. The receipt identifies the top-level mode and supplies no per-function native witness.

At the reviewed release revision `561151a99bb5b3a47a4a23f1794bd40445458b2a`, backend-strict `run` dispatches to `cli_strict_jit_run_v1`. It checks for an installed Cranelift provider, calls `jit_file` and validates the returned entry status. The existing [strict native entry integration spec](../../../test/02_integration/app/cli/cranelift_strict_native_entry_spec.spl) requires process exit 41 for its scalar fixture and the `actual=jit fallback=false provider=cranelift-foreign-backed witness=finalized-native-entry-returned` receipt. The fixture computes `13 * 3 + 2`. Current-candidate native execution remains unverified by these historical controls.
