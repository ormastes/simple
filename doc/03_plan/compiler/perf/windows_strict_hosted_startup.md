# Strict startup for x64 Windows native applications

Select `--no-startup-extensions` with `--target x86_64-pc-windows-msvc --backend llvm --runtime-bundle core-c-bootstrap --mode one-binary --entry-closure`. A nonempty `SIMPLE_STARTUP_ASPECTS`, a split `--startup-extension`, or its joined form before the application delimiter produces a diagnostic and exit code 125. After `--`, every token belongs to the application. Ordinary arguments remain available through the runtime argv APIs.

The generated entry calls the runtime argument initializer, which also installs crash handling. It checks for disallowed requests before calling runtime initialization, application module initializers, main and shutdown. Application-defined pre-main hooks, linker directives, special CRT sections and external link inputs require separate qualification. An ordinary build retains the extension loader.

An untimed Windows x64 component replay used the archived RC75 link composition from the Windows hosted startup link-map evidence. The strict PE used the changed C guard and the entry calls from the changed generator. It occupied 13,824 bytes. The default PE occupied 15,360 bytes. Both printed `windows native hello`. A separate application initializer observed `-x` and the literal post-delimiter extension argument. The default replay discarded the unused guard object. These controls exercised the Windows native components. A rebuilt compiler is required for end-to-end CLI qualification.

## Experimental argv publication controls

The RC75 replay also linked an entry that calls `rt_install_crash_handler()` where the strict entry normally calls `spl_init_args(argc, argv)`. The strict extension guard still receives the original process arguments. Both strict hello executables occupied 13,824 bytes. This experiment produced no change in PE file size.

Use three matched x64 Windows link replays of the same hello application. Keep the entry object, the `/lldmap` output and the executable together with each link receipt. Preserve the original strict guard, runtime initialization, user main and shutdown in every replay.

| Replay | Entry action before checking extensions | Application module initializer |
|---|---|---|
| `plain` | Install crash handling directly | None |
| `capture` | Publish argv with `spl_init_args` | Print `init`, then each user argument prefixed by `\|`, then a newline |
| `omitted` | Install crash handling directly | Same initializer object as `capture` |

Name the initializer `__module_init_probe` and read arguments using `spl_arg_count` and `spl_get_arg`. Link it through the entry in both initializer controls. Under each replay directory, name the three evidence files `entry.obj`, `link.map` and `app.exe`. Set `SIMPLE_WINDOWS_ARGV_PUBLICATION_FIXTURES` to the parent directory and run `simple test test/05_perf/startup/windows_argv_publication_spec.spl` on Windows with Python and `llvm-readobj` available. The underlying checker also accepts separately named files via `--help`.

With `-x -- --startup-extension=literal`, the published initializer printed all three arguments. Omitting publication made the same initializer print only `init` while main still succeeded. The latter image retained the argument readers and storage. These paired controls diagnose a missed dependency. Compile-time admission still needs evidence for every potential consumer in the selected application, runtime and initialization closure.
