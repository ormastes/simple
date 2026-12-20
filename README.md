# Simple Language

[![Release Support](https://img.shields.io/badge/release-1.0.0--rc.1%20(see%20support%20policy)-blue)](release/support.sdn)
[![Install Guide](https://img.shields.io/badge/install-1.0%20guide-green)](doc/07_guide/install/simple_1_0_install.md)
[![License](https://img.shields.io/badge/license-Apache_2.0-blue.svg)](LICENSE)

Simple is an extremely typed, self-hosted programming language designed for LLM-assisted development. Its readable, indentation-based syntax and precise type checks give developers and coding agents fast feedback. [Type system](doc/07_guide/language/type_system.md) · [MCP](doc/07_guide/app/mcp/mcp.md)

- **Interpret or compile.** Use the interpreter for quick iteration and the compiler for native executables. Parser-aware macros and limited aspect-oriented programming (AOP) support metaprogramming. [Execution modes](doc/07_guide/compiler/execution_modes.md) · [Macros](doc/06_spec/03_system/feature/features/macro_hygiene_spec.md) · [AOP](doc/06_spec/feature/usage/aop_spec.md)
- **Harden software with low overhead.** Simple applies established hardening techniques and moves checks to compile time where possible. Diagnostic severity varies by profile, from script warnings through ordinary compilation defaults to stricter errors in robust projects. [Strictness](doc/07_guide/language/strictness_tiers.md) · [Security](doc/07_guide/infra/security/fail_closed_security_model.md)
- **Write tests and specifications in the language.** SSpec integrates executable specifications into the toolchain. Use the Lean 4 workflow for supported verification cases. Broader source-to-artifact verification is in development. [SSpec](doc/07_guide/infra/testing.md) · [Lean 4](doc/07_guide/compiler/lean_verification_workflow.md)
- **Target embedded, hardware, and GPU systems.** Use `nogc` profiles for bare-metal programming, generate VHDL for supported hardware designs, and write GPGPU compute kernels in Simple. [Bare metal](doc/07_guide/compiler/backends/baremetal.md) · [VHDL](doc/07_guide/compiler/backends/backends.md) · [GPU](doc/07_guide/compiler/backends/gpu_programming.md)
- **Use Simple throughout the project.** Write applications in Simple (`.spl`), automation in Simple Shell (`.shs`), and configuration in Simple Data Notation (`.sdn`). [Build and config](doc/07_guide/compiler/build.md)

The project catalog and ecosystem index is at [github.com/ormastes/simply](https://github.com/ormastes/simply).

## SDK Quick Start

```bash
git clone --recurse-submodules https://github.com/ormastes/simple.git
cd simple
export PATH="$PWD/bin:$PATH"
simple --version
```

Release-candidate packages and qualification steps: [Install & Qualification Guide](doc/07_guide/install/simple_1_0_install.md), support policy in [release/support.sdn](release/support.sdn).

Verified downloads and profile status (`Bootstrap RC` vs `Developer SDK`, per-target/ABI SHA-256 digests, and qualification receipts): [Simple Downloads](https://ormastes.github.io/simply/downloads/). Bootstrap RC archives are compiler rebuild artifacts only; Developer SDK packages are published per `(platform, abi)` only after passing all 10 capability checks and 6 clean-install qualification gates.

Write `hello.spl`:

```simple
fn main() -> i64:
    print "Hello, Simple!"
    0
```

Run it (command and output below were run on 2026-12-11 on Windows with the `bin/simple.exe` bootstrap-seed binary of a `release/1.0.0` checkout; the seed prints a two-line "bootstrap seed only" warning first, omitted here):

```
$ simple run hello.spl
Hello, Simple!
```

`simple --version` on the same binary printed `Simple Language v1.0.0-rc.1`.

Note: the Rust-built binary is the bootstrap seed. The normal tool is the pure-Simple `bin/simple` produced by bootstrap; see [bootstrap options](doc/07_guide/tooling/bootstrap_options.md) and [bootstrap rules](.claude/rules/bootstrap.md).

Next: [syntax quick reference](doc/07_guide/quick_reference/syntax_quick_reference.md), [CLI guide](doc/07_guide/app/tools/cli.md), [guides index](doc/07_guide/README.md).

## Where Things Are

### Language & SDK
- [Language guides](doc/07_guide/language) and [specification](doc/06_spec/README.md)
- [Compiler](src/compiler) (numbered layers) and [CLI](src/app/cli)
- [Standard library](src/lib) and [runtime](src/runtime)

### Developer Tools
- [Test runner](src/app/test_runner_new) and [testing guide](doc/07_guide/infra/testing.md)
- [Linter](src/app/lint), [LSP](src/app/lsp), [MCP server](src/app/mcp) ([MCP guide](doc/07_guide/app/mcp/mcp.md))
- [IDE](src/app/ide), [VS Code extension](src/app/vscode_extension), [Neovim plugin](src/app/nvim_plugin)
- [Package manager](src/app/spm)

### Systems & Hardware
- [SimpleOS and baremetal sources](src/os) and [OS guides](doc/07_guide/os)
- [Pure-Simple HAL policy](doc/07_guide/os/hal/pure_simple_hal.md)
- [LLVM toolchain on SimpleOS](doc/07_guide/os/simpleos_llvm_toolchain.md)

### Applications
- [Simple Browser](src/app/browser) (`simple browser`; guide: [doc/07_guide/app/simple_web_browser_fable_guide.md](doc/07_guide/app/simple_web_browser_fable_guide.md)); its service layer (broker, IPC auth, CLI access, transport, session adapter) lives under [src/app/browser/service](src/app/browser/service)
- [Application sources](src/app) (dashboards, web stack, office, game samples, and more)

### Libraries & Examples
- [Examples](examples): getting started, language features, concurrency, stdlib, I/O, ML, GPU, embedded, tooling
- [Standard library families](src/lib): `common`, `nogc_sync_mut`, `nogc_async_mut`, `gc_async_mut`, `nogc_async_mut_noalloc`

## Documentation

[Documentation hub](doc/README.md) | [Specs](doc/06_spec/README.md) | [Guides](doc/07_guide/README.md) | [Glossary](doc/glossary.md) | [Changelog](CHANGELOG.md)

Contributor and agent conventions are in [CLAUDE.md](CLAUDE.md) and [AGENTS.md](AGENTS.md). Landing changes goes through pull requests only (see [.claude/rules/vcs.md](.claude/rules/vcs.md)).

## Verification

Historical snapshots, retained for reference only. They are not a statement about the current tree; candidate-specific qualification receipts are published per release artifact.

| Date | Result | Source |
|---|---|---|
| 2026-02-14 | 4,067/4,067 tests passing in 17.4 s (interpreter 227, compiler 306, stdlib 428, applications 142, libraries 185, integration and coverage 2,779) | [report](doc/09_report/session/full_test_suite_results_2026-02-14.md) |
| 2026-04-23 | Source footprint of 15,137 tracked files and 2,270,052 non-comment lines (Simple 1,780,334; Rust 411,106; C 73,854; assembly 4,758), vendored code excluded | generated count, no report file |

Run the suite yourself with `simple test` (or `simple test path/to/spec.spl`).

## License

Apache 2.0, see [LICENSE](LICENSE). Third-party notices: [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
