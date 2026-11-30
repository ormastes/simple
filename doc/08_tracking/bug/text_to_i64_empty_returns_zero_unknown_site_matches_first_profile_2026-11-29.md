# Empty text `to_i64()` is 0, so an unknown collection site matched the first profile (2026-11-29)

Status: call sites fixed; seed/lib semantics recorded here.

## Symptom
`adaptive_set_feedback_for_site` (src/lib/nogc_sync_mut/src/collections/adaptive_text_set.spl) and
`parser_collection_feedback_for_site` (src/compiler/10.frontend/core/collection_feedback.spl) did
`(positions.get(site) ?? "").to_i64() ?? -1`. For a site not in the catalogue the map returns
`""`; the code expected `"".to_i64()` to be None (-> -1 -> no profile) but it returned 0, so the
profile at position 0 answered for ANY unknown site. Proven on the seed
(`simple-local-20261128f.exe`): install one profile, ask for another site, get Some(profile 0).

## Cause
The seed interpreter's text `to_i64`/`to_int`/`to_i32` (compiler_rust/compiler/src/interpreter_method/string.rs,
arm `"to_int" | "to_i64" | ...`) is deliberately lenient: it returns an Int (0 on parse failure), not an Option.
The Option-returning conversion is `parse_i64` / `parse_int`. So `to_i64() ?? x` never takes the `x` branch there.

## Fix
Both call sites now return None when the stored position text is empty, before converting.
Specs: adaptive_text_set_mcdc_spec ("answers only for installed sites") and collection_feedback_mcdc_spec.

## Follow-up (not done here)
Other `.to_i64() ?? ...` uses on text may carry the same assumption; audit them or give text a documented
Option-returning `to_i64` in the pure-Simple lib.
