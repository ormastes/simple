# Seed registers one imported definition several times in FUNCTION_OVERLOADS (2026-11-30)

Status: open (found while fixing
seed_call_arg_double_eval_after_overload_probe_2026-11-28; not fixed there).

## Symptom

`semantic_coverage_from_tag_v1` has exactly one definition
(src/compiler/00.common/cache_contract/semantic_query_read_manifest_v1.spl:50),
yet in a program that imports
`compiler.driver.cache.reference.reverse_reference_coordinator_v1`,
`FUNCTION_OVERLOADS["semantic_coverage_from_tag_v1"]` holds more than one entry,
so every bare call to it takes the Priority-4 overload probe
(`SIMPLE_DEBUG_DUPDISPATCH=1` prints `probe` / `import-bound` / `P5-flat`).
`register_module_definitions` (interpreter_module/module_evaluator/evaluation_helpers.rs)
pushes a fresh `Arc::new(f.clone())` per registration pass, and
`module_merger.rs::merge_module_definitions` mints another, so pointer-identity
dedup cannot catch it.

## Why it matters

Each duplicate turns an ordinary imported call into the slower probe path and
makes behaviour depend on probe scoring (the double-evaluation bug only fired
there). A module should contribute one overload entry per definition.

Repro: scratch program importing the coordinator plus
`semantic_coverage_from_tag_v1(reader.read_u8())` (see the double-eval bug doc).
