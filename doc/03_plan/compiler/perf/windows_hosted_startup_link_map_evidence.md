# Windows hosted startup link map

For an untimed x86-64 MSVC-ABI diagnostic build, set `SIMPLE_NATIVE_LINK_REPRODUCE_PATH` to a fresh absolute `.tar` filename in a private evidence directory. Use an isolated application cache and output so the external link executes. The selected `lld-link` command receives `/reproduce:<archive>` and `/lldmap:<archive>.map`. Check the neighboring receipt for the archive, map, linked output and linker SHA-256 values. Restore the ordinary environment before measuring build time.

An interrupted or failed link can leave a pending receipt. A complete receipt starts with `simple-native-link-reproduce-v1` and contains all four digests. Choose a new destination for a retry.

## Historical RC75 control

A separate diagnostic build used retained RC75 producer `7e957cf7999b891de91709f8f5b3837059bf17a4894a63a462d470315e20386a`. The installed linker accepted its native `LLD_REPRODUCE` and `_LINK_` environment options. The resulting x86-64 PE printed `windows native hello` and occupied 15,360 bytes. A direct linker control verified the explicit command-line switches. These controls exercised the linker independently of the new compiler forwarding path.

| Artifact | SHA-256 |
|---|---|
| lld-link.exe | d29037dc2a9477ef8a28d28e3e087e7e8bc902b1744061b7b9b0915046a96418 |
| PE | 8c49fdfc81d55e892b20420101e92019def818763d3528b33b6255125593537d |
| Link archive | 1f14c9b577d891f526156ee65c1380aa814ead6610b5f3a9098768467a1f955b |
| LLD map | 69bd8324377c77f0a826d50bde402c389171baf7ba24e34c681d8ad75d0d8c32 |

The archived entry object contains AMD64 REL32 relocations to `spl_init_args`, `__simple_startup_before_main`, `__simple_runtime_init`, `__simple_main` and `__simple_runtime_shutdown`. The map attributes 289 bytes of input text to the section containing `spl_init_args`, 635 to the pre-main hook and 321 to `simple_startup_load_aspect_pack`. Those section sizes describe this link and exclude transitive code and data. The six mapped sections from the file-view and disk-headroom objects contributed zero bytes. A strict-profile experiment must retain crash initialization and qualify extension suppression before removing either startup root.

## Prepared-input experiment on the sealed AMD64 workload

The standalone native Simple linker component used the RC75 replay's 47 objects and 18 libraries. A temporary request split retained the archive index and the parsed representation of 46 unchanged runtime objects in one process. Every solve parsed the application object afresh and ran archive selection, symbol resolution, GC, placement, relocation and PE writing again. Times start after input loading and end when the PE bytes are ready. They exclude compiler startup, frontend work, preparation and output I/O.

| Diagnostic control | Link-stage observations (ms) | Median (ms) |
|---|---|---:|
| Warm index, reparse 46 runtime objects | 692.66, 800.14, 730.83, 779.96 | 755.40 |
| Warm index and 46 parsed runtime objects | 476.22, 402.04, 452.71, 408.38 | 430.55 |

Each process linked two application variants with different equal-length messages. The two arms ran in refresh/warm/warm/refresh order. A separate structural A/B/A control retained the same inputs throughout. B introduced an 8,193-byte payload, an AMD64 absolute relocation and a call through the GetCurrentProcessId import. The images measured 17,408, 26,112 and 17,408 bytes. All matched separate ordinary-link outputs byte for byte and ran on Windows with the expected messages and exit code zero. Link stages took 488.03, 394.14 and 462.04 ms. These timings give a component budget for this workload. End-to-end fresh compilation with warm libraries remains unqualified.

### Caller and admission

At release revision c0f153299b, the internal Windows path in _LinkerWrapper/native_linking.spl reads file paths and constructs CoffLinkRequest values for default-library discovery and final linking. Discovery can append archives between passes. BuildSession owns compiler storage, PackageDaemonSessionV1 tracks package index generations, and CasBatchTransactionV1 coordinates package publication. None supplies this linker with a retained, ordered, verified set of native inputs across distinct application builds. The MinGW runtime cache restores paths and covers only its own archive. A release API needs an actual retaining caller.

For a future caller, confine preparation to the existing COFF linker owner and keep parsed data private. Bind the ordered roles and positions of all runtime objects and archives to immutable owned buffers or verified content digests, target machine and parser revision. Invalidate on replacement at the same path, reordering, target change or parser revision change. Keep entry point, policies, application roots, alias state, archive selection, layout and output buffers local to each solve. Audit writes through section and symbol arrays. Preserve ordinary-link diagnostics and fallback behavior.

Before admission, test reordered duplicate providers, same-path replacement, malformed input followed by success, wrong machine, changed imports and TLS, and concurrency if offered. Compare complete PE images and native execution across each claimed target. Measure setup time, retained memory and full fresh-application compile latency through the product caller against the 500 ms target.
