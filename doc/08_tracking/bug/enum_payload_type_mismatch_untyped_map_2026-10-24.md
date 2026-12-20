# enum_payload_type_mismatch_untyped_map

Status: closed (2026-12-14 rc-74 wave8-lane4: fix 58ff5c7aed5 in da3618d33f/ffd2e4361888, 0 @workaround remain in traits.spl; LLVM native probe_enum_map exit=0 sum=42; enum_placeholder_map_payload_typing_spec 1/1 PASS + enum_payload_type_mismatch_untyped_map_prevention_spec 2/2 PASS)

Symptom: HirTypeKind.Function payload mismatch at 0 (type_infer/traits collect_function_bounds_from_module): hir_fn.params.map(_.type_) has no resolved [HirType] type.

Workaround (@workaround bug=enum_payload_type_mismatch_untyped_map_2026-10-24): explicit typed loop building [HirType] (src/compiler/30.types/type_infer/traits.spl).

Root fix location: src/compiler/50.mir/_MirLoweringExpr/enum_constructor_payload.spl and result typing of .map with a placeholder-lambda projection.
