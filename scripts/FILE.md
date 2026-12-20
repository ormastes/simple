# scripts/ Manifest

Build, audit, bootstrap, and utility scripts.

## Allowed Entries

| Entry | Description |
|---|---|
| `audit` | Audit scripts |
| `bootstrap` | Bootstrap scripts |
| `check` | Verification and evidence check scripts |
| `ci` | CI build scripts (SimpleOS toolchain artifacts; `rr/` branch-tip round-robin CI service) |
| `deps` | Dependency fetching scripts |
| `fpga` | FPGA board scripts (kria, jtag, flash) |
| `gui` | macOS GUI launcher scripts |
| `hooks` | Git hook scripts |
| `openocd` | OpenOCD configurations |
| `os` | SimpleOS run and build scripts |
| `perf` | Performance scripts |
| `qemu` | QEMU test and setup scripts |
| `resource` | Resource files |
| `rtl` | RTL/FPGA generation scripts |
| `scv-migration` | SCV migration acceptance step scripts (signature-gated by check-scv-migration-todo.shs) |
| `setup` | Project setup and install scripts |
| `smoke` | Protocol smoke test scripts |
| `vcs` | Git merge drivers + PR sync (sdn-rows-merge.shs: sealed SDN row union + reseal; gh-pr-sdn-sync.shs: merge base into a PR with that driver and push) |
| `check-workspace-root-guard.shs` | Workspace root guard |
| `check-simpleos-native-surface.shs` | SimpleOS native-surface policy gate |
| `gen_cm6_grammar.mjs` | Generates the JupyterLab labextension's CodeMirror 6 grammar from the Tree-sitter highlight queries (`tools/jupyter/labextension/src/generated/`) |
| `FILE.md` | This manifest |
