// Common test helpers
use super::*;
use simple_parser::Parser;

/// Parse Simple source and lower to HIR
pub fn parse_and_lower(source: &str) -> LowerResult<HirModule> {
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");
    lower(&module)
}

/// Same, in the lenient mode the run and native-build lanes use (untyped
/// parameters, unresolved names admitted).
pub fn parse_and_lower_lenient(source: &str) -> LowerResult<HirModule> {
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");
    let mut lowerer = Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    lowerer.lower_module(&module)
}

// ---------------------------------------------------------------------------
// Test-binary link infra (NOT a regression test itself)
// ---------------------------------------------------------------------------
// `simple-runtime`'s cli_sffi.rs declares `spl_arg_count`/`spl_get_arg` as
// extern symbols normally supplied by Simple-generated Stage4 code (see fix
// 7a4cb1ab3d3, which added the equivalent provider to the `simple-driver`
// bin crate so plain `cargo build -p simple-driver --bin simple` links).
// `simple-compiler`'s OWN `--lib` test binary links `simple-runtime` too but
// has no such provider anywhere in its own closure, so without this it fails
// at link time with "undefined symbol: spl_arg_count" / "spl_get_arg" for
// EVERY test in this crate, regardless of which test triggers the link.
// `#[no_mangle]` symbols escape Rust's per-module name mangling, so defining
// them here (compiled only under `#[cfg(test)]` via `hir/lower/mod.rs`'s
// `mod tests;`) satisfies the whole binary's link exactly once.
#[no_mangle]
pub extern "C" fn spl_arg_count() -> i64 {
    std::env::args().count() as i64
}

#[no_mangle]
pub extern "C" fn spl_get_arg(index: i64) -> *const std::os::raw::c_char {
    use std::sync::OnceLock;
    static ARGS: OnceLock<Vec<std::ffi::CString>> = OnceLock::new();
    let args = ARGS.get_or_init(|| {
        std::env::args()
            .map(|a| std::ffi::CString::new(a).unwrap_or_default())
            .collect()
    });
    if index < 0 {
        return std::ptr::null();
    }
    args.get(index as usize).map(|a| a.as_ptr()).unwrap_or(std::ptr::null())
}

// Test modules
mod advanced; // Refactored into sub-modules (SIMD/GPU tests)
mod async_desugar_tests;
mod class_tests;
mod control_flow_tests;
mod expression_tests;
mod function_tests;
mod const_default_callsite_tests;
mod imported_default_metadata_tests;
mod lenient_global_diag_tests;
mod lifetime_tests;
mod seed_regression_tests;
mod named_arg_eval_order_tests;
mod struct_spread_tests;
mod coverage_metadata_tests;
mod conditional_empty_array_tests;
mod trait_builtin_named_method_tests;
mod enum_import_scope_tests;
mod enum_discriminant_owner_tests;
mod fn_arg_signature_diag_tests;
mod option_non_option_tests;
mod option_bare_equality_tests;
mod coalesce_same_declaration_tests;
mod option_generic_payload_tests;
mod fn_alias_import_scope_tests;
mod same_named_trait_default_tests;
mod same_named_type_self_tests;
mod callable_assert_tests;
mod trait_field_receiver_tests;
mod unit_value_field_tests;
mod blind_field_vtable_header_tests;
mod implicit_generic_tests;
mod package_init_reexport_tests;
mod seed_closure_fn_value_tests;
mod result_fn_value_identity_tests;
mod open_lambda_local_inference_tests;
mod call_site_arity_tests;
mod module_optional_and_generic_coalesce_tests;
mod seed_wave1_tests;
