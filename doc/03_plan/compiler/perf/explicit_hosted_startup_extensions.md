# Explicit hosted startup extension policy

Proposed opt-in `--no-startup-extensions` applies to a native application build. The current default permits external startup extensions. Optimization level and runtime family have independent meanings. A minimal application may still read command-line arguments or open files itself.

## Implementation and admission

1. Add a boolean capability to the native build option owner and propagate it through the resolved link configuration to `compile_entry_point_c`. Include it in persistent entry-object and link-profile identities before looking up either artifact. Unsupported entry generators must reject the option until qualified.
2. Under this capability, generate a hosted entry with no declaration, alternate symbol, or call for `__simple_startup_before_main`. Preserve `spl_init_args`, the crash handler it installs, runtime initialization, the target calling convention, and positional arguments. Help text must explain that external startup extensions are unavailable. Give explicit extension requests a defined diagnostic. Preserve ordinary arguments beginning with a hyphen. Audit the runtime argument filter separately before claiming its closure is absent.
3. Remove extension providers from selection only when the application closure has no independent reference. A direct application file, mmap, or CLI dependency must retain its provider. Apply the capability at entry generation and link selection, leaving CPU placement rules intact.

## Required evidence

- For the argv-free M00 and M10 fixtures, report generated entry calls, relocations, or an instrumented trace proving that neither argv capture nor filtering runs. If `spl_init_args` still combines crash-handler installation with argv processing, split the runtime owner and retain crash initialization on every hosted entry before admitting the argv-free claim. Use link maps to exclude file and mmap preloaders unless independently requested. For M20 and M30, compare the observable argv, file, and mmap results with the default build for the capabilities each fixture requests. Record qualification separately per target triple and preserve CPU placement on every target.

- Build a default hosted fixture with a strong startup hook that changes an observable marker. Run it normally and with a hook that fails. Check the marker and the existing exit code 125 on rejection. Build the opt-in variant using the same cache directory, then switch back to default. Check each variant's behavior and cache identities in both orders.
- Compile and link the generated entry for ELF and PE. Record the object relocations, final link maps, target triple and linker inputs. Check the default entry's hook reference and the opt-in entry's absence of a hook reference. Exercise native executable startup on each supported host. Identify weak definitions and COFF alternate symbols separately.
- Run a positional-argument fixture, including a leading hyphen, and a runtime-initialization fixture under both policies. Exercise extension environment and CLI requests against the documented diagnostic. Verify crash-handler installation with the runtime's existing harness.
- Compare a constant-return fixture with a fixture that directly opens and maps a file. Match target, optimization, strip and runtime configuration. Attribute file and mmap provider retention to link-map references. Record stripped bytes only after successful execution. A smaller executable alone does not establish which providers were removed.

The native hosted C wrapper, LLVM IR entry, and runtime launch-metadata resolver are distinct owners. This proposal requires option transport and cross-target qualification before enabling the capability.
