# TODO 1449 — C++20 directory artifacts

Source revision `a83c186809806f78fcc7b64df7219b92dd8bb907`. Tests used the Linux x86-64 compiler-library
interpreter. The receipt digests identify the source specs. The two module
cases ran separately. For the host compiler check, the harness also saved
the two implementations and headers before removing its temporary directory.

| Check | Result |
| --- | --- |
| Directory path projection and include rewrite | 2 passed |
| Header guards for dotted, drive and hyphenated names | 1 passed |
| Two nested modules and duplicate output rejection | 2 passed |
| Absolute source path with an integer entry | C++20 executable exited 42 |
| Two modules with a void entry | C++20 executable exited 0 |
| Two-module shared library | Linked and loaded, each lifecycle export appeared once, no hosted main |

The initial shared link failed on duplicate definitions. After assigning one
lifecycle owner, Clang linked both emitted sources using `-std=c++20`,
`-Isrc/runtime`, `-DSPL_SHARED_LIBRARY`, `-fPIC` and `-shared`.
The dynamic symbol table contained both lifecycle functions. Loading the
library and calling each succeeded. Library SHA-256
`1bd85477ae3716253bfd593a0a296725a4d95b14a30c9fd99fb0fe8f61faf23a`.

The Windows path case checked string conversion on Linux. This check does
not qualify a Windows toolchain.
