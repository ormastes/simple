<p align="center"><img src="assets/brand/simple-iceman.svg" width="96" alt="Simple Ice Man logo"></p>

<h1 align="center">Simple Language</h1>

<p align="center">An extremely typed, self-hosted programming language for LLM-assisted development.</p>

<p align="center">
  <a href="release/support.sdn"><img alt="Release 1.0.0-rc.1" src="https://img.shields.io/badge/release-1.0.0--rc.1-blue"></a>
  <a href="doc/07_guide/install/simple_1_0_install.md"><img alt="Install guide" src="https://img.shields.io/badge/install-1.0%20guide-green"></a>
  <a href="LICENSE"><img alt="License: Apache-2.0" src="https://img.shields.io/badge/license-Apache_2.0-blue.svg"></a>
  <a href="doc/07_guide/README.md"><img alt="Docs" src="https://img.shields.io/badge/docs-guides-informational"></a>
</p>

Simple is an extremely typed, self-hosted programming language designed for LLM-assisted development. Its readable, indentation-based syntax and precise type checks give developers and coding agents fast feedback. [Type system](doc/07_guide/language/type_system.md) · [MCP](doc/07_guide/app/mcp/mcp.md)

- **Interpret or compile.** Use the interpreter for quick iteration and the compiler for native executables. Parser-aware macros and limited aspect-oriented programming (AOP) support metaprogramming. [Execution modes](doc/07_guide/compiler/execution_modes.md) · [Macros](doc/06_spec/03_system/feature/features/macro_hygiene_spec.md) · [AOP](doc/06_spec/feature/usage/aop_spec.md)
- **Harden software with low overhead.** Simple applies established hardening techniques and moves checks to compile time where possible. Diagnostic severity varies by profile, from script warnings through ordinary compilation defaults to stricter errors in robust projects. [Strictness](doc/07_guide/language/strictness_tiers.md) · [Security](doc/07_guide/infra/security/fail_closed_security_model.md)
- **Write tests and specifications in the language.** SSpec integrates executable specifications into the toolchain. Use the Lean 4 workflow for supported verification cases. Broader source-to-artifact verification is in development. [SSpec](doc/07_guide/infra/testing.md) · [Lean 4](doc/07_guide/compiler/lean_verification_workflow.md)
- **Target embedded, hardware, and GPU systems.** Use `nogc` profiles for bare-metal programming, generate VHDL for supported hardware designs, and write GPGPU compute kernels in Simple. [Bare metal](doc/07_guide/compiler/backends/baremetal.md) · [VHDL](doc/07_guide/compiler/backends/backends.md) · [GPU](doc/07_guide/compiler/backends/gpu_programming.md)
- **Use Simple throughout the project.** Write applications in Simple (`.spl`), automation in Simple Shell (`.shs`), and configuration in Simple Data Notation (`.sdn`). [Build and config](doc/07_guide/compiler/build.md)

The project catalog and ecosystem index is at [github.com/ormastes/simply](https://github.com/ormastes/simply).

## Quick Start

```bash
git clone --recurse-submodules https://github.com/ormastes/simple.git
cd simple
export PATH="$PWD/bin:$PATH"
simple --version
```

Release-candidate packages and qualification steps: [Install & Qualification Guide](doc/07_guide/install/simple_1_0_install.md), support policy in [release/support.sdn](release/support.sdn).

Verified downloads and profile status (`Bootstrap RC` vs `Developer SDK`, per-target/ABI SHA-256 digests, and qualification receipts): [Simple Downloads](https://ormastes.github.io/simply/downloads/). Bootstrap RC archives are compiler rebuild artifacts only; Developer SDK packages are published per platform and ABI after passing qualification.

Write `hello.spl`:

```simple
fn main() -> i64:
    print "Hello, Simple!"
    0
```

Run it (a bootstrap-seed binary prints a short warning first):

```
$ simple run hello.spl
Hello, Simple!
```


Note: a Rust-built binary is the bootstrap seed only. The normal tool is the pure-Simple `bin/simple` produced by bootstrap; see [bootstrap options](doc/07_guide/tooling/bootstrap_options.md) and [bootstrap rules](.claude/rules/bootstrap.md).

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

## Ecosystem

Larger products and sample projects live in their own repositories. Several are also mounted as submodules under `examples/` (see [.gitmodules](.gitmodules)). The full catalog is at [ormastes/simply](https://github.com/ormastes/simply).

| Repository | Description |
|---|---|
| [simple-os](https://github.com/ormastes/simple-os) | SimpleOS, the operating system written in Simple |
| [simple-browser](https://github.com/ormastes/simple-browser) | Web browser written in Simple |
| [simple-ide](https://github.com/ormastes/simple-ide) | IDE for Simple |
| [simple.nvim](https://github.com/ormastes/simple.nvim) | Neovim plugin for Simple |
| [simple-caret-suite](https://github.com/ormastes/simple-caret-suite) | Caret application suite |
| [simple-erp](https://github.com/ormastes/simple-erp) | ERP sample application |
| [simple-restaurant](https://github.com/ormastes/simple-restaurant) | Restaurant web application |
| [simple-payment](https://github.com/ormastes/simple-payment) | Payment library |
| [simple_registry](https://github.com/ormastes/simple_registry) | Package registry index |
| [Spipe](https://github.com/ormastes/Spipe) | SPipe development pipeline toolchain |
| [slang](https://github.com/ormastes/slang) | LLM inference server in Simple |
| [trace32_tools](https://github.com/ormastes/trace32_tools) | TRACE32 debugger tooling |
| [simple-baremetal](https://github.com/ormastes/simple-baremetal), [simple-qemu](https://github.com/ormastes/simple-qemu), [simple-riscv](https://github.com/ormastes/simple-riscv), [simple-mllvm-qemu-rtl](https://github.com/ormastes/simple-mllvm-qemu-rtl) | Embedded, QEMU and RISC-V/RTL examples |
| [simple-spostgre](https://github.com/ormastes/simple-spostgre), [simple_cuda_example](https://github.com/ormastes/simple_cuda_example), [simple_deeplearning_study](https://github.com/ormastes/simple_deeplearning_study) | Database, CUDA and deep-learning examples |
| [simple-llm-cli-tools](https://github.com/ormastes/simple-llm-cli-tools), [simple_obsidian_tools](https://github.com/ormastes/simple_obsidian_tools), [korean_stock_mcp](https://github.com/ormastes/korean_stock_mcp) | CLI, Obsidian and MCP tooling examples |

## Documentation

[Documentation hub](doc/README.md) | [Specs](doc/06_spec/README.md) | [Guides](doc/07_guide/README.md) | [Glossary](doc/glossary.md) | [Changelog](CHANGELOG.md)

Contributor conventions are in [CLAUDE.md](CLAUDE.md) and [AGENTS.md](AGENTS.md). Landing changes goes through pull requests only (see [.claude/rules/vcs.md](.claude/rules/vcs.md)). Run the test suite with `simple test` (or `simple test path/to/spec.spl`).

## License

Apache 2.0, see [LICENSE](LICENSE). Third-party notices: [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
