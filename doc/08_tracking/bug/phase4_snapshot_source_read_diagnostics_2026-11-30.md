# Phase 4 snapshot source read failure loses its cause

Status: source repair proposed; actual compiler regression execution UNRUN.
The RC68 access violation remains unexplained and is not claimed fixed.

Absolute-cache `t32_cli` and `serial_mcp` attempts at source
`7a299f45be48eb13a7ae5523807b8b4a919cc51d` ended with worker
`0xC0000005` after loading 440 and 212 sources respectively, before any HIR/MIR
claim. Their logs contain 42 and 55 repeated empty-source diagnostics across
eight and seven snapshot paths. The longest reported paths were 159 and 165
characters. No snapshot contents or native stack dumps were retained. These
observations do not prove a path length, physical read, cache lifetime, or
allocation failure caused the crash.

The source scanner used `file_read_nullable(path) ?? ""`, which discards the
typed IO open/read/close/decoding error and caches the result as a successful
empty scan. The repair preserves that IO cause and exact source path, aborts
before preprocessing/cache publication, and leaves successful zero-byte
platform source semantics intact. The tuple compatibility API stays unchanged.

Validation consists of executable Simple specifications for real missing and
zero-byte inputs plus the empty-source cache hit; their execution is UNRUN.
Python source-contract checks only verify the fatal boundary and fixture shape.
They do not establish native behavior or prove the RC68 failure's root cause.

## Next bounded diagnostic

Build a new pure-Simple diagnostic producer containing this repair, then qualify
that exact producer with actual Hello compilation and output execution. Use one
failed tool lane and its isolated absolute cache. Enable
`SIMPLE_COMPILER_TRACE=1` and
`SIMPLE_NATIVE_BUILD_TRACE_CLOSURE_SCAN_PHASES=1`; retain exact invocation,
producer/tool/source hashes, bounded worker stdout/stderr, snapshot manifest and
the sizes/hashes of the named snapshot sources. An unreadable source should now
terminate with its typed cause rather than continue with a partial graph.
If the worker still accesses invalid memory, retain its native dump/stack and
last phase marker; that is a separate compiler/runtime failure. Re-running the
unchanged RC68 binary cannot validate this source repair.

The bounded native diagnostic fixture is
`scripts/check/fixtures/source_read_failclosed_native.spl`. Build its actual
entry closure from repaired source with a newly qualified pure-Simple producer,
`--source src/compiler --source src/lib --entry-closure --runtime-bundle
core-c-bootstrap --threads 1`, an isolated absolute cache and explicit Windows
target/output. This closure may be broad; retain compile failures without
switching to a seed or claiming scanner execution.

Run `python scripts/check/phase4-source-read-native-acceptance.py --binary
<actual-probe.exe> --evidence <fresh-receipt.sdn>`. It invokes the real scanner
in separate bounded subprocesses for an empty source and a missing source.
The empty read must return zero and emit its continuation marker; the missing
read must emit the exact path plus typed IO cause and never reach the marker.
Both `src/runtime/runtime.c` and `runtime_legacy_core.c` document panic exit 1;
an access violation or arbitrary nonzero exit is rejected. Each subprocess has
a thirty-second timeout, exact stdout/stderr hashes and retained output files.
Native compilation and this checker execution are UNRUN.
