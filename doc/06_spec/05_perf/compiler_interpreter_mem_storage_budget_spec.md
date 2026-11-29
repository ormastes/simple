# Compiler & Interpreter Memory/Storage Budget Specification Manual

## Scope

Validates the cross-language harness contracts (`profile-cross-language-compile.shs`, `profile-cross-language-full-matrix.shs`), `doc/06_spec` Markdown-only layout rule, `CacheRetentionLimitsV1` storage bounds, and `perf_joint_compare_v1` joint time+memory evaluation.

## Run Command

```bash
SIMPLE_LIB=src bin/simple test test/05_perf/compiler_interpreter_mem_storage_budget_spec.spl --mode=interpreter
```
