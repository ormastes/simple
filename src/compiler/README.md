# Simple Compiler (`src/compiler/`)

The Simple compiler, written in Simple: a single unified implementation organised as numbered layers (`NN.name/`). Imports strip the numeric prefix (for example `10.frontend/` is imported as `frontend`).

## Bootstrap (Rust Seed → Native Build → Self-Host)

A Rust seed compiler bootstraps the pure-Simple self-hosted binary in three stages. This is the outline only; the sanctioned procedure is in [bootstrap options](../../doc/07_guide/tooling/bootstrap_options.md).

```
# Stage 1: Build Rust seed compiler (Cranelift backend)
cd src/compiler_rust && cargo build --profile bootstrap -p simple-driver
  → src/compiler_rust/target/bootstrap/simple

# Stage 2: Compile Simple compiler with Rust seed
src/compiler_rust/target/bootstrap/simple native-build \
  --entry src/app/cli/main.spl -o build/bootstrap/simple_stage2

# Stage 3: Self-host recompile (verification)
build/bootstrap/simple_stage2 native-build \
  --entry src/app/cli/main.spl -o bin/simple
```

## Layer Structure

| Layer | Purpose |
|-------|---------|
| `00.common/` | Error types, config, effects, visibility, diagnostics, registry |
| `10.frontend/` | Lexer, parser, AST, treesitter, desugar, syntax optimization grouping, parser types |
| `15.blocks/` | Block definition system |
| `20.hir/` | HIR types, definitions, lowering |
| `25.traits/` | Trait definition, impl, solver, coherence |
| `30.types/` | Type inference, type system, dimension constraints |
| `35.semantics/` | Semantic analysis, lint, macro check, resolve |
| `50.mir/` | MIR types, data, instructions, lowering |
| `55.borrow/` | Borrow checking, GC analysis |
| `60.mir_opt/` | MIR optimization passes |
| `70.backend/` | Backends (C, LLVM, Cranelift, WASM, CUDA, etc.), linker |
| `80.driver/` | Driver, pipeline, project, build mode |
| `85.mdsoc/` | MDSOC (virtual capsules, feature, transform, weaving) |
| `90.tools/` | API surface, coverage, query, AOP |
| `95.interp/` | Interpreter, MIR interpreter |
| `99.loader/` | Module resolver, loader |

## Layering rules

- Lower-numbered layers cannot depend on higher-numbered layers
- No circular dependencies between modules
