# Windows D3D12 core runtime on GeForce GT 705

The stock C self-check at release revision
`6fbca4a888a93b79805c754958d3d62c3ad2e28d` passed on a physical NVIDIA
GeForce GT 705 with Windows display driver `23.21.13.9135`. It linked
[`runtime_d3d12_core.c`](../../../src/runtime/runtime_d3d12_core.c) directly
and exercised the shipped `rt_d3d12_*` fence, timestamp, and submission
operations. The production adapter selection excludes WARP and software
devices. The DXGI identity was `0x0d64bb5565617574` and the display
controller reported PCI vendor `10de`, device `104c`, subsystem
`621419da`, and revision `a1`.

The self-check covered invalid and destroyed handles, a hardware fence,
timestamp begin, end and resolve, and the submission transitions from
submitted through GPU completion and retirement. The hardware query
reported a 1 GHz frequency and one interval of 2,095,648 ns. The process
returned 0 with empty stderr and printed `PASS d3d12_core_selfcheck`.
The interval covers a single test query. The 9,819 ms launcher wall time
includes SDK initialization, compilation, linking, and execution.

This receipt covers direct core-C execution on the reported adapter.
Simple emitter, compiled caller, and workload throughput qualification
remain open.

## Replay

Use a native Windows x64 host with a physical D3D12 adapter. The recorded
target was `x86_64-pc-windows-msvc` on Windows 11 Pro build 26100, using
`clang-cl` 23.1.2, MSVC tools `14.44.35207`, and Windows SDK
`10.0.26100.0`. Run from a repository checkout in an x64 developer command
prompt with these tools available. Choose a fresh evidence directory.

```bat
set "D3D_EVIDENCE=C:\temp\d3d12-core"
mkdir "%D3D_EVIDENCE%\source"
git --no-replace-objects archive -o "%D3D_EVIDENCE%\source.tar" 6fbca4a888a93b79805c754958d3d62c3ad2e28d src/runtime/runtime_d3d12_core.c src/runtime/test/d3d12_core_selfcheck.c
tar -xf "%D3D_EVIDENCE%\source.tar" -C "%D3D_EVIDENCE%\source"
cd /d "%D3D_EVIDENCE%"
clang-cl /nologo /std:c11 /O2 /W4 /WX source\src\runtime\runtime_d3d12_core.c source\src\runtime\test\d3d12_core_selfcheck.c /Fed3d12-core-selfcheck.exe /link kernel32.lib
d3d12-core-selfcheck.exe >probe.stdout 2>probe.stderr
```

Require exit 0, a nonzero hardware adapter identity, all three operation
markers, and the terminal `PASS d3d12_core_selfcheck` line. The stock
executable also returns 0 when it skips hosts without a hardware device.

The host retained the replay, two-source archive, executable, toolchain and
driver hashes, and raw logs in `C:/dev/wt/langref-probes/d3d12-core-6fbca4a`.

| Artifact | SHA-256 |
| --- | --- |
| `receipt.sdn` | `e2c1baef96b5a10be8f1881d83026dbe51be68da7cdb8e9cef36faf8da4497b6` |
| `source.tar` | `a79b26652faad74e28dc83d89284737c9bb03cb097709be6a75af8b14fed140c` |
| `d3d12-core-selfcheck.exe` | `a1dd4d3a109976bd0fa9b4bc19022328978c3968cee81a2155a274d345029e7b` |
| `probe.stdout` | `21e9fa09fce5cad9cf5aa24ac5897e9b71d7006de88895fc3852558a74f96508` |
