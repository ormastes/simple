//! MIR lowering tests - organized by category

mod common;
mod basic_lowering;
mod contract_tests;
mod contract_modes;
mod coverage_tests;
mod refinement_types;
mod purity_tests;
mod snapshot_tests;
mod module_boundary;
mod branch_coverage;
mod seed_regression_tests;
mod any_operand_gaps;
mod closure_call_types;
mod deref_lvalue_tests;
mod array_push_header_abi;
mod array_bool_tagging;
mod array_move_tests;
mod array_release_tests;
mod object_release_tests;
mod erased_arg_scalar_param_tests;
mod int_literal_float_slot_tests;
mod bdd_matcher_boxing;
mod bdd_fail_twin;
mod bdd_skip_count;
mod string_interp_drop_tests;
mod f64_array_lane;
