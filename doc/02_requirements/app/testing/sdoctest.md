# SDoctest Specification
*Source:* `test/03_system/feature/app/sdoctest_spec.spl`

## Overview



SDoctest is a documentation testing framework for Simple that embeds executable
code examples directly in docstrings. It verifies that documentation examples
remain accurate as code evolves, providing a way to keep examples and code
synchronized without manual effort.

### Release-wide discovery

- `simple test test --whole` shall execute both maintained documentation lanes.
- Its positional `test` path shall scope spec discovery only; it shall not
  replace configured Markdown sources or production source-comment roots.
- Markdown provenance shall come from `config/sdoctest.sdn`.
- Comment-doctest provenance shall come from `src/lib`, `src/compiler`, and
  `src/app`; focused non-whole commands shall retain explicit-path scoping.
- `--all` shall not silently acquire the repository-wide documentation scope
  reserved for `--whole`.


## Usage

Run the examples in a single Markdown file with `simple test --sdoctest PATH --mode=interpreter --no-db`.

```sdoctest
>>> print 2 * 3
6
```

Prompted `sdoctest` fences compare stdout with the lines that follow the commands. A complete `simple` fence runs as a program. Use `text` for source excerpts that need surrounding declarations. An explicit Markdown run must report a passing example before it counts as verification.

## Behavior

### Doctest Discovery

Verifies that SDoctest correctly discovers and collects documentation
    examples from module and function docstrings. Tests discovery of examples
    in various documentation locations.

### When function docstring examples

Multiplies two numbers.

            Example 1:
            ```text
            val r = multiply(3, 4)
            expect r == 12
            ```

            Example 2:
            ```text
            val r = multiply(0, 100)
            expect r == 0
            ```

- finds examples in function docs
- extracts multiple examples

### When module-level examples

- finds examples in module docs

### Doctest Execution

Verifies that discovered examples are executed correctly during test runs.
    Tests successful execution, assertion verification, and result reporting.

### When successful execution

- executes simple example
- executes example with setup

### When assertion verification

- verifies expect statements
- verifies complex assertions

### When string output verification

- verifies string output

### Doctest Failures

Verifies that SDoctest correctly reports failures in documentation
    examples with useful context for fixing them.

### When assertion failures

- detects failed assertions
- reports wrong output

### When type errors

- catches type mismatches

### Doctest Data Structure Examples

Verifies that doctest examples work correctly with collections,
    custom types, and complex data structures commonly used in code.

### When collection examples

- documents list operations
- documents dict operations

### When custom type examples

- documents custom structs
- documents enums

### Doctest Helpers

Verifies helper functions and setup blocks for doctests that establish
    common fixtures and reduce duplication across examples.

### When helper functions

- uses helper in doctest

### When setup and teardown

- initializes test data

### When multiple examples

- executes related examples

