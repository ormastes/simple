//! Core MIR lowering infrastructure
//!
//! This module contains the main `MirLowerer` struct definition,
//! constructors, state management methods, and the primary `lower_module` entry point.

use super::super::{
    blocks::Terminator,
    effects::{CallTarget, LocalKind},
    function::{MirFunction, MirLocal, MirModule},
    instructions::{BlockId, MirInst},
};
use crate::di::DiConfig;
use crate::hir::{BinOp, HirContract, HirExpr, HirExprKind, HirFunction, HirModule, HirStmt, TypeId};
use crate::mir::instructions::VReg;
use std::collections::{HashMap, HashSet};
use thiserror::Error;

//==============================================================================
// Contract Mode (CTR-040 to CTR-043)
//==============================================================================

/// Contract checking mode (--contracts flag)
///
/// Controls when contract checks (preconditions, postconditions, invariants)
/// are emitted during compilation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ContractMode {
    /// No contract checks emitted (CTR-040)
    Off,
    /// Only check contracts at public API boundaries (CTR-041)
    Boundary,
    /// Check all contracts (default) (CTR-042)
    #[default]
    All,
    /// Test mode: Check all contracts with rich diagnostics (CTR-043)
    ///
    /// In test mode, contract violations include:
    /// - Full function name and signature
    /// - The exact expression that failed
    /// - Source location (file, line, column) if available
    /// - Stack trace information
    Test,
}

impl ContractMode {
    /// Parse contract mode from string (CLI flag value)
    #[allow(clippy::should_implement_trait)] // reason: standard trait signature does not match this fallible or extended variant
    pub fn from_str(s: &str) -> Option<Self> {
        match s.to_lowercase().as_str() {
            "off" | "none" => Some(ContractMode::Off),
            "boundary" | "public" => Some(ContractMode::Boundary),
            "all" | "on" => Some(ContractMode::All),
            "test" | "debug" => Some(ContractMode::Test),
            _ => None,
        }
    }

    /// Get string representation for CLI/config
    pub fn as_str(&self) -> &'static str {
        match self {
            ContractMode::Off => "off",
            ContractMode::Boundary => "boundary",
            ContractMode::All => "all",
            ContractMode::Test => "test",
        }
    }

    /// Returns true if this mode includes rich diagnostics (CTR-043)
    pub fn has_rich_diagnostics(&self) -> bool {
        matches!(self, ContractMode::Test)
    }

    /// Returns true if this mode checks all contracts
    pub fn checks_all(&self) -> bool {
        matches!(self, ContractMode::All | ContractMode::Test)
    }
}

//==============================================================================
// Explicit State Machine (for formal verification)
//==============================================================================

/// Loop context for break/continue handling
#[derive(Debug, Clone)]
pub struct LoopContext {
    /// Block to jump to on `continue`
    pub continue_target: BlockId,
    /// Block to jump to on `break`
    pub break_target: BlockId,
    /// Defer-stack length at the loop body's start: `break`/`continue`
    /// leave only the body's defer scopes, never the enclosing ones.
    pub defer_depth: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct ArrayLenBoundProof {
    pub array_local_index: usize,
    pub index_local_index: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct ArrayAppendBoundProof {
    pub array_local_index: usize,
    pub index_local_index: usize,
    pub capacity_local_index: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct ArrayAppendPtrs {
    pub array_local_index: usize,
    pub index_local_index: usize,
    pub capacity_local_index: usize,
    pub header_ptr: VReg,
    pub data_ptr: VReg,
}

/// Context for contract lowering
#[derive(Debug, Clone, Default)]
pub struct ContractContext {
    /// Captured old() values: maps index to VReg holding the captured value
    pub old_captures: HashMap<usize, VReg>,
    /// Maps index to the HirExpr that was captured (for reverse lookup during lowering)
    pub old_expr_map: HashMap<usize, HirExpr>,
    /// VReg holding the return value (set before postcondition checks)
    pub return_value: Option<VReg>,
    /// Function name for error messages
    pub func_name: String,
    /// Whether the function is public (for boundary mode checks)
    pub is_public: bool,
}

/// Explicit lowerer state - makes state transitions verifiable
#[derive(Debug)]
#[allow(clippy::large_enum_variant)] // reason: enum variant sizes are bounded; Box refactor deferred
pub enum LowererState {
    /// Not currently lowering any function
    Idle,
    /// Actively lowering a function
    Lowering {
        func: MirFunction,
        current_block: BlockId,
        loop_stack: Vec<LoopContext>,
        /// Contract context for Design by Contract support
        contract_ctx: ContractContext,
        /// Stack of deferred statement blocks (executed in LIFO order at scope exit)
        defer_stack: Vec<Vec<HirStmt>>,
    },
}

impl LowererState {
    /// Check if we're in idle state
    pub fn is_idle(&self) -> bool {
        matches!(self, LowererState::Idle)
    }

    /// Check if we're lowering
    pub fn is_lowering(&self) -> bool {
        matches!(self, LowererState::Lowering { .. })
    }

    /// Get current block ID (returns error if idle)
    pub fn try_current_block(&self) -> MirLowerResult<BlockId> {
        match self {
            LowererState::Lowering { current_block, .. } => Ok(*current_block),
            LowererState::Idle => Err(MirLowerError::InvalidState {
                expected: "Lowering".to_string(),
                found: "Idle".to_string(),
            }),
        }
    }

    /// Get immutable reference to function (returns error if idle)
    pub fn try_current_func(&self) -> MirLowerResult<&MirFunction> {
        match self {
            LowererState::Lowering { func, .. } => Ok(func),
            LowererState::Idle => Err(MirLowerError::InvalidState {
                expected: "Lowering".to_string(),
                found: "Idle".to_string(),
            }),
        }
    }

    /// Get mutable reference to function (returns error if idle)
    pub fn try_func_mut(&mut self) -> MirLowerResult<&mut MirFunction> {
        match self {
            LowererState::Lowering { func, .. } => Ok(func),
            LowererState::Idle => Err(MirLowerError::InvalidState {
                expected: "Lowering".to_string(),
                found: "Idle".to_string(),
            }),
        }
    }

    fn idle_state_error() -> MirLowerError {
        MirLowerError::InvalidState {
            expected: "Lowering".to_string(),
            found: "Idle".to_string(),
        }
    }

    /// Get loop stack (returns error if idle)
    pub fn try_loop_stack(&self) -> MirLowerResult<&Vec<LoopContext>> {
        match self {
            LowererState::Lowering { loop_stack, .. } => Ok(loop_stack),
            LowererState::Idle => Err(Self::idle_state_error()),
        }
    }

    /// Get mutable loop stack (returns error if idle)
    pub fn try_loop_stack_mut(&mut self) -> MirLowerResult<&mut Vec<LoopContext>> {
        match self {
            LowererState::Lowering { loop_stack, .. } => Ok(loop_stack),
            LowererState::Idle => Err(Self::idle_state_error()),
        }
    }

    /// Set current block (returns error if idle)
    pub fn try_set_current_block(&mut self, block: BlockId) -> MirLowerResult<()> {
        match self {
            LowererState::Lowering { current_block, .. } => {
                *current_block = block;
                Ok(())
            }
            LowererState::Idle => Err(Self::idle_state_error()),
        }
    }

    /// Get loop depth for verification
    pub fn loop_depth(&self) -> usize {
        match self {
            LowererState::Lowering { loop_stack, .. } => loop_stack.len(),
            LowererState::Idle => 0,
        }
    }

    /// Get mutable defer stack (returns error if idle)
    pub fn try_defer_stack_mut(&mut self) -> MirLowerResult<&mut Vec<Vec<HirStmt>>> {
        match self {
            LowererState::Lowering { defer_stack, .. } => Ok(defer_stack),
            LowererState::Idle => Err(Self::idle_state_error()),
        }
    }

    /// Get defer stack (returns error if idle)
    pub fn try_defer_stack(&self) -> MirLowerResult<&Vec<Vec<HirStmt>>> {
        match self {
            LowererState::Lowering { defer_stack, .. } => Ok(defer_stack),
            LowererState::Idle => Err(Self::idle_state_error()),
        }
    }
}

#[derive(Error, Debug)]
pub enum MirLowerError {
    #[error("Unsupported HIR construct: {0}")]
    Unsupported(String),
    #[error("Invalid state: expected {expected}, found {found}")]
    InvalidState { expected: String, found: String },
    #[error("Break outside loop")]
    BreakOutsideLoop,
    #[error("Continue outside loop")]
    ContinueOutsideLoop,
    #[error("AOP weaving failed: {0}")]
    AopWeavingFailed(String),
    #[error("Circular dependency detected in DI: {0}")]
    CircularDependency(String),
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub(super) struct SpecializationKey {
    pub(super) base_name: String,
    pub(super) type_targets: Vec<(String, TypeId)>,
    pub(super) const_values: Vec<(String, i64)>,
    pub(super) local_overrides: Vec<(usize, TypeId)>,
}

#[derive(Debug, Clone)]
pub(super) struct PendingSpecialization {
    pub(super) spec_name: String,
    pub(super) base_name: String,
    pub(super) type_targets: HashMap<String, TypeId>,
    pub(super) const_values: HashMap<String, i64>,
    pub(super) local_type_overrides: HashMap<usize, TypeId>,
}

pub type MirLowerResult<T> = Result<T, MirLowerError>;

/// Release at a proven closure lifetime boundary when no scope owned the
/// allocation at creation. Both the snapshot and its closure can escape.
#[derive(Clone, Copy)]
pub(super) struct CaptureCleanup {
    pub value: VReg,
    pub owner: VReg,
    pub release_fn: &'static str,
}

#[derive(Clone, Copy)]
pub(super) struct ArrayParamCopyFree {
    pub(super) incoming: VReg,
    pub(super) copy: VReg,
    pub(super) unscoped: VReg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ExtraEntryCopyMode {
    /// Parameter never escapes and function call tree cannot control transient scopes/sessions.
    Unconditional,
    /// Function call tree may control transient scopes/sessions (including cross-module
    /// `file -> obj` imported callees or indirect callbacks) or parameter may outlive this
    /// frame: only snapshot at entry when `rt_allocation_owner_identity_v1() == 0` (process
    /// persistent heap), avoiding any demotion of outer/persistent objects into a transient
    /// scope or session that retires before the last read.
    GuardedUnscoped,
}

/// One lambda body being lowered (see `MirLowerer::lambda_frames`).
#[derive(Debug, Clone, Copy)]
pub(super) struct LambdaFrame {
    /// The return type of the lambda's outlined function.
    pub(super) return_type: TypeId,
    /// The HIR type of the lambda body (`return_type` folds nil, void and
    /// bool bodies into I64).
    pub(super) body_type: TypeId,
    /// `defer` stack length when the lambda body began: defers above it are
    /// the lambda's own and run on every exit from the lambda.
    pub(super) defer_depth: usize,
}

/// One active `for`-loop entry snapshot (`rt_array_copy` of the iterated array)
/// and, when `emit_snapshot_struct_elements` also copied each value-struct
/// element and the loop variable stays non-escaping, the `(element_ty,
/// token_local)` needed to free those copied struct elements once on exit.
#[derive(Debug, Clone, Copy)]
pub(super) struct ForEntrySnapshot {
    pub(super) snapshot: VReg,
    pub(super) lambda_depth: usize,
    pub(super) struct_elements_free: Option<(TypeId, usize)>,
}

/// One inlined BDD example (`it`/`test`/... lowered by the HIR to
/// `rt_bdd_it_start_rv`, body, `rt_bdd_it_end` in the ENCLOSING function).
#[derive(Debug, Clone, Copy)]
pub(super) struct ExampleScope {
    /// The block holding `rt_bdd_it_end`: a `return` in the body jumps here.
    pub(super) exit: crate::mir::BlockId,
    /// `lambda_frames.len()` when the example began; the innermost scope wins.
    pub(super) lambda_depth: usize,
    /// `for_entry_snapshots.len()` when the example began: a `return` in the
    /// body releases the snapshots of the loops opened since.
    pub(super) snapshot_base: usize,
    /// `text_loop_char_drops.len()` when the example began: a `return` in the
    /// body frees the iteration strings of the text loops opened since.
    pub(super) char_drop_base: usize,
}

/// Proof status carried across lowered `If` / `Block` / `Match` (`LetIn`)
/// expressions for wrapped `Option<Struct>` / `Result<Struct, E>` slots.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WrappedConfirmProof {
    Concrete(TypeId),
    PolymorphicOption(TypeId),
    PolymorphicResult {
        payload: TypeId,
        requires_err_gated: bool,
    },
    PolymorphicResultErr {
        scalar_err: bool,
    },
    PolymorphicNone,
    PolymorphicPanic,
}

/// Lowers HIR to MIR with explicit state tracking
pub struct MirLowerer<'a> {
    pub(super) state: LowererState,
    /// Contract checking mode
    pub(super) contract_mode: ContractMode,
    /// Reference to refined types for emitting refinement checks (CTR-020)
    pub(super) refined_types: Option<&'a std::collections::HashMap<String, crate::hir::HirRefinedType>>,
    /// Reference to type registry for looking up unit type constraints
    pub(super) type_registry: Option<&'a crate::hir::TypeRegistry>,
    /// Set while lowering the operand of a checked `rt_unwrap_or_trap` whose
    /// operand is a slot-yielding array accessor (`first`/`last`/`pop`/
    /// `remove`). The accessor then returns the RAW tagged slot so the checked
    /// helper can test nil before the scalar unbox, which the builtin site
    /// performs afterwards. Consumed (reset) by the accessor lowering.
    pub(super) defer_accessor_unbox: bool,
    /// Locals whose DECLARED type is type-erased (unnamed / `Any`) but whose
    /// single reaching definition is a named CLASS type, recomputed per
    /// function by `compute_single_assignment_class_types`.
    ///
    /// Exists for one narrow purpose: a BARE method call on such a local whose
    /// name collides with codegen's builtin-collection set
    /// (`is_bare_builtin_collection_method` — `find`, `get`, `has`, `remove`,
    /// `slice`, ...) is claimed by a tag-dispatching runtime helper BEFORE any
    /// user-method resolution runs. Those helpers untag the receiver and read a
    /// 32-bit type header that class instances DO NOT CARRY (`compile_struct_init`
    /// tags with the plain heap tag and writes fields from offset 0). On
    /// riscv64/freestanding that misread TRAPS; on x86_64/aarch64 it silently
    /// answers the helper's `-1` miss sentinel instead of running the user's
    /// method. Recovering the class here lets the call lower QUALIFIED so it
    /// never reaches that heuristic.
    ///
    /// Only SINGLE-assignment locals are recorded, so a genuinely polymorphic
    /// `Any` local is never statically pinned to one class.
    /// See doc/08_tracking/bug/riscv64_erased_receiver_routes_class_method_to_rt_find_2026-08-31.md
    pub(super) erased_local_class_types: HashMap<usize, TypeId>,
    /// Authored names for locals whose registry type is intentionally erased.
    /// Trait parameters alias to `Any`, but native dispatch still needs the
    /// declared trait owner to select its vtable slot.
    pub(super) local_type_name_hints: HashMap<usize, String>,
    pub(super) local_trait_dispatch: HashMap<usize, crate::hir::HirTraitDispatch>,
    /// F1/S5 — declaration kind per type name, carried from HIR by S3.
    /// `Some(true)` = declared `struct` (value semantics), `Some(false)` =
    /// declared `class`/`actor` (identity semantics), absent = UNKNOWN.
    /// Absence must never be read as "value type": copying an identity type
    /// converts the class defect into its struct sibling.
    pub(super) type_value_kinds: HashMap<String, bool>,
    /// Array copy sites that may move a provably dead, uniquely owned source
    /// instead of copying it; recomputed per function by
    /// `array_move::compute_array_move_sites`.
    pub(super) array_move_sites: super::array_move::ArrayMoveSites,
    /// Todo 1139: where a lambda must snapshot a captured array when it is
    /// built (`capture_copy::CapturePlan`); recomputed per function.
    pub(super) capture_plan: super::capture_copy::CapturePlan,
    /// Todo 1139: creation snapshots of only-called closures may be released
    /// at the end of their statement list in this function (no suspension,
    /// transient-scope control or inlined sspec example).
    pub(super) capture_snapshot_release: bool,
    /// Todo 1139: per lambda body (keyed by its address), the creation
    /// allocations released on each exit from the closure's declaring list.
    pub(super) capture_snapshot_frees: HashMap<usize, Vec<CaptureCleanup>>,
    /// Todo 1139: per lambda depth, the call-entry copies `(capture slot,
    /// owner at allocation)` released on every exit of that body.
    pub(super) capture_copy_frees: Vec<(usize, usize, VReg)>,
    /// A hosted backend whose runtime supports private array captures and
    /// their allocation-owner checks. Independent of ordinary local releases.
    pub(super) snapshot_captured_arrays: bool,
    /// The next lambda is the body of a `spawn`: copy all its captures.
    pub(super) owned_captures: bool,
    pub(super) builtin_capture_length: bool,
    /// S1 block-end array release (`array_move.rs`): enabled only on the
    /// in-process JIT lane (`lower_to_mir_jit`); other lanes keep the leak.
    pub(super) block_array_release: bool,
    /// Returned-struct / literal-local releases (`returned_struct_free`).
    /// Off on the JIT sandbox lane, whose import allow-list has no `rt_free`
    /// (`lower_to_mir_sandbox`).
    pub(super) struct_releases: bool,
    /// `struct_releases` for literal-bound locals in the current module: off
    /// too when the module has AOP advice (advice may wrap a lend's callee).
    pub(super) literal_releases: bool,
    /// Fresh scalar Option locals may use the hosted/JIT runtime's enum-box cleanup.
    pub(super) scalar_option_releases: bool,
    /// True when the module defines a body for a variant-test runtime symbol.
    pub(super) variant_tests_shadowed: bool,
    /// True when the module defines a body for an Option/Result payload or
    /// release runtime symbol.
    pub(super) option_payload_helpers_shadowed: bool,
    /// Locals of the current function whose `Let` stored a fresh array buffer
    /// raw into the slot (literal or emitted `rt_array_copy`), with the slot
    /// type. A release needs this AND `array_move_sites.block_release_locals`.
    pub(super) block_release_ready: HashMap<usize, TypeId>,
    /// S2 callee summary for the module being lowered (empty unless
    /// `block_array_release`): free functions that only borrow their array
    /// parameters. See `array_move::BorrowSummary`.
    pub(super) borrow_summary: super::array_move::BorrowSummary,
    /// The last direct call lowered through the plain `MirInst::Call` arm of
    /// `lower_call_expr`: (callee name, result register). A summarized callee
    /// (`borrow_summary`) must be lowered that way, and a `Let` treats a call
    /// result as a fresh array only when it is exactly this register.
    pub(super) last_plain_call: Option<(String, crate::mir::VReg)>,
    /// Todo 1125: result registers of plain direct calls (see
    /// `last_plain_call`) to a function that returns a string only the caller
    /// holds (`BorrowSummary::returns_fresh_text`). Per function.
    pub(super) fresh_text_call_regs: HashSet<crate::mir::VReg>,
    /// Todo 1125: the fresh-text receiver (by HIR address) of the method call
    /// being lowered, and once lowered, its register and the block it was
    /// produced in (`lower_expr`).
    /// Todo 1125: lambda locals whose every call returns a fresh string
    /// (`array_move::fresh_text_lambda_locals`). Per function.
    pub(super) fresh_text_lambdas: HashSet<usize>,
    pub(super) slice_lambda_candidates: HashSet<usize>,
    /// Todo 1125: per `fresh_text_lambdas` local, which parameters only read
    /// their argument (`array_move::fresh_text_lambda_borrowed_params`).
    pub(super) fresh_text_lambda_borrowed: HashMap<usize, Vec<bool>>,
    pub(super) fresh_text_receiver: Option<(usize, Option<(crate::mir::VReg, BlockId)>)>,
    /// Todo 611: the last `MethodCallStatic` lowered by the final static arms
    /// of `lower_method_call_expr_with_generics`: (func_name, result). A lent
    /// object receiver (`check_object_lend`) must come out exactly there.
    pub(super) last_plain_method: Option<(String, crate::mir::VReg)>,
    /// Todo 611: the `MethodCallStatic` the last `MethodCall` expression
    /// lowered to, when its result is that expression's register: (func_name,
    /// result). A `Let` treats a method-factory result as fresh only when
    /// it is exactly this register.
    pub(super) last_method_result: Option<(String, crate::mir::VReg)>,
    /// Todo 611 (heap fields): for each `StructInit` emitted in this
    /// function, the field registers that were stored exactly as their
    /// initializer expression lowered (no boxing, unboxing or value copy).
    /// Filled only when the function has an owned-field plan.
    pub(super) struct_init_raw_fields: HashMap<crate::mir::VReg, Vec<Option<crate::mir::VReg>>>,
    /// Todo 611 (heap fields): released object locals whose `Let` confirmed
    /// the field values their literal created; freed with the block.
    pub(super) block_release_owned: HashMap<usize, Vec<super::object_borrow::OwnedField>>,
    /// Todo 611: parameters of the function being lowered that the object
    /// borrow summary says it only borrows. Every lend of one is re-checked.
    pub(super) borrowed_obj_params: std::collections::HashSet<usize>,
    /// Todo 611: result sources of the class factory being lowered that
    /// must still be confirmed fresh (`confirm_fresh_object_source`).
    pub(super) fresh_obj_pending: std::collections::HashSet<usize>,
    /// Todo 611: result locals of that factory; their lends are re-checked.
    pub(super) fresh_obj_result_locals: std::collections::HashSet<usize>,
    /// Todo 611: owned fields the summary promises for the factory being
    /// lowered; each literal result source must have stored them raw.
    pub(super) fresh_obj_owned: Vec<super::object_borrow::OwnedField>,
    /// Todo 611: unbound class temporaries of the function being lowered
    /// (`object_borrow::compute_temp_object_releases`; empty unless
    /// `block_array_release`).
    pub(super) temp_object_releases: super::object_borrow::TempObjectReleases,
    /// Register each planned temporary lowered to (`None`: unconfirmed or
    /// lowered twice, never freed), until its consumer takes it, with the
    /// `rt_object_unscoped` answer taken right after it was made (todo 1149).
    pub(super) temp_object_regs: HashMap<usize, Option<(crate::mir::VReg, crate::mir::VReg)>>,
    /// Functions of the module being lowered whose every result is a fresh
    /// struct block (all lanes); see `returned_struct_free`.
    pub(super) fresh_struct_returns: HashMap<String, TypeId>,
    /// Functions whose every result is a fresh array literal of owned
    /// value-struct elements (all lanes); see `returned_struct_free`.
    pub(super) fresh_array_returns: HashMap<String, TypeId>,
    /// Functions whose every result is a fresh `Result`/`Option` around a
    /// fresh struct block (all lanes); see `returned_struct_free`.
    pub(super) fresh_wrapped_returns: HashMap<String, TypeId>,
    /// Functions whose every result is a fresh `Option<[S]>` / `Result<[S], E>`
    /// around a fresh array literal (`compute_fresh_wrapped_array_returns`).
    pub(super) fresh_wrapped_array_returns: HashMap<String, TypeId>,
    /// Functions returning `f64?` / `f32?` whose every return leaf is fresh.
    pub(super) fresh_float_opt_returns: std::collections::HashSet<String>,
    /// Functions returning typed scalar `Option<T>` / `T?` whose every return
    /// leaf is fresh (`compute_fresh_scalar_option_returns`).
    pub(super) fresh_scalar_opt_returns: HashMap<String, TypeId>,
    /// `fresh_struct_returns` members whose result's listed inner value-struct
    /// fields are inline literals only it holds (`compute_fresh_inner_fields`).
    pub(super) fresh_inner_fields: HashMap<String, Vec<super::returned_struct_free::InnerFree>>,
    /// Stage S5: `fresh_struct_returns` (and `fresh_wrapped_returns`) members
    /// whose `[T]` / `[[T]]` array fields (including inside owned nested
    /// structs) are solely owned by the returned struct.
    pub(super) fresh_struct_array_fields: HashMap<String, super::returned_struct_free::StructArrayFields>,
    /// Stage S5: free functions returning fresh `[T]` / `[[T]]` arrays of
    /// primitive scalars, as `(return_type, deep_owned)`.
    pub(super) fresh_scalar_arrays: HashMap<String, (TypeId, bool)>,
    /// Stage S5: `(callee_name, param_pos)` where every co-compiled definition
    /// only reads primitive scalars / `.len()` through the parameter's array
    /// fields and never escapes the parameter or any array field.
    pub(super) param_scalar_array_only: HashSet<(String, usize)>,
    /// By-value struct parameters whose incoming block the callee never
    /// keeps (`returned_struct_free::compute_entry_copy_params`): a fresh
    /// struct passed there is freed by the caller after the call.
    pub(super) entry_copy_params: HashMap<String, Vec<Option<TypeId>>>,
    /// Whole-module greatest-fixed-point set of store-free, call-tree
    /// read-only value-struct parameters (`compute_call_tree_read_only_params`).
    /// Extends `struct_param_is_read_only_leaf` to direct calls of other
    /// admitted plain free functions whose entire call tree performs no field,
    /// index, or global stores and never hands the parameter out.
    pub(super) call_tree_read_only_params: HashMap<String, Vec<Option<TypeId>>>,
    /// Positions a literal-bound struct local may be lent to without
    /// escaping: `entry_copy_params` plus read-only-leaf borrows
    /// (`returned_struct_free::compute_leaf_borrow_params`).
    pub(super) literal_lend_params: HashMap<String, Vec<Option<TypeId>>>,
    /// Entry-copy exit free (`returned_struct_free::param_copy_exit_plan`):
    /// the planned lends of the current function, by `Call` expression
    /// address -> `(parameter local, callee, argument position, confirmed)`.
    /// A lend is confirmed when its call lowered as a plain `Call <callee>`
    /// with the parameter's own load at that position; a parameter whose lend
    /// lowered any other way lands in `param_copy_lend_bad`.
    pub(super) param_copy_lends: HashMap<usize, Vec<(usize, String, usize, bool)>>,
    /// Array-literal elements that move a parameter entry copy instead of
    /// snapshotting it (`returned_struct_free::array_literal_param_moves`).
    pub(super) array_param_moves: HashSet<*const HirExpr>,
    pub(super) param_copy_lend_bad: HashSet<usize>,
    /// Planned `val x = m` bindings of an entry-copy parameter (`HirStmt`
    /// address -> parameter) and those whose lowering emitted the copy.
    pub(super) param_copy_binds: HashMap<usize, usize>,
    pub(super) param_copy_binds_ok: HashSet<usize>,
    /// Parameters of the function being lowered that ALIAS the caller's
    /// value-struct storage: a `mut` parameter or a `me` receiver of a declared
    /// value-type struct (site J makes no entry copy for them). A whole-local
    /// assignment `w = v` to one of them overwrites that storage in place
    /// (`overwrite_aliased_struct_param`) instead of rebinding the slot, so the
    /// reassignment reaches the caller like the interpreter's write-back.
    /// Bug: doc/08_tracking/bug/free_me_receiver_reassignment_propagates_2026-12-15.md
    pub(super) aliased_struct_params: HashSet<usize>,
    /// Site-G `Let` statements (`HirStmt` address) whose value-struct place
    /// read skips `AggregateCopy` because the binding is only read through
    /// scalar field chains, never mutated or handed out, and its source
    /// storage root is not mutated after the `Let`.
    pub(super) struct_copy_elided_lets: HashSet<usize>,
    /// Single-assignment non-reassigned locals resolved through `Local` chains
    /// to their storage-place origin (`FieldAccess` / `Global`, peeling outer
    /// `Index` wrappers). Recomputed per function.
    pub(super) local_place_origins: HashMap<usize, HirExpr>,
    /// Single-assignment non-reassigned local arrays bound to a fresh array
    /// literal of fresh value literals that never escape (only used in their
    /// `Let` and as `For` iterables). Recomputed per function.
    pub(super) fresh_non_escaping_array_locals: HashSet<usize>,
    /// Expression statements (by address) whose value nothing reads: they are
    /// not converted to the function's return type.
    pub(super) dead_value_stmts: HashSet<usize>,
    /// Unmutated pure-scalar value-struct `Index` arguments (`HirExpr` address)
    /// passed to `.push()`/`.append()` whose copy is elided so key identity holds.
    pub(super) struct_push_elided_args: HashSet<usize>,
    /// Single-mention value-struct place elements (`HirExpr` address) inside
    /// `HirExprKind::Array` literals whose underlying storage remains live/shared
    /// after the literal (`seed_struct_in_list_tuple_or_optional_is_not_copied_2026-12-25`).
    pub(super) single_place_array_struct_copies: HashSet<usize>,
    /// Return-value HIR expression nodes (`HirExpr` address) of the active
    /// function / lambda body (`seed_returned_struct_field_is_not_copied_2026-12-25`).
    pub(super) return_value_exprs: HashSet<usize>,
    /// VRegs already produced by a fresh `StructInit` or `AggregateCopy` in the
    /// active function, making `copy_if_value_type` idempotent.
    pub(super) fresh_value_struct_regs: HashSet<VReg>,
    /// Value-struct locals in the active function/lambda that alias storage still
    /// held outside the binding (uncopied params, uncopied `for` loop vars,
    /// copy-elided `Let`s, `LetIn` aliases, and uncopied lambda captures).
    pub(super) uncopied_struct_params: HashSet<usize>,
    pub(super) uncopied_for_struct_locals: HashSet<usize>,
    pub(super) uncopied_for_array_locals: HashSet<usize>,
    pub(super) uncopied_shared_locals: HashSet<usize>,
    pub(super) uncopied_lambda_captures: HashSet<usize>,
    /// Synthetic subject locals (`$try_subject` / `$coalesce_subject` / match)
    /// bound directly to a fresh non-shared call result.
    pub(super) fresh_wrapped_subject_locals: HashSet<usize>,
    /// Transient flag consumed on entry to `lower_call_expr` indicating whether
    /// the call expression itself is a return-value leaf.
    pub(super) current_call_is_return_value: bool,
    /// Local types `(local_index -> TypeId)` for the function currently being lowered.
    pub(super) current_func_local_types: Vec<TypeId>,
    /// Stored array-local values (`HirExpr` address) that get a private
    /// `rt_array_copy` (`stored_array_copy.rs`).
    pub(super) stored_array_copies: HashSet<usize>,
    /// Array place copies (`HirExpr` address, either `Let`/field-store places or
    /// entries in `stored_array_copies`) whose element type holds nested mutable
    /// containers or value structs and whose inner elements may be mutated or
    /// escape, requiring `copy_container_value_with_depth` instead of shallow
    /// 1-level `rt_array_copy` (`stored_array_copy.rs`).
    pub(super) deep_array_copies: HashSet<usize>,
    /// Stored value-struct places (`HirExpr` address) whose struct copy gets
    /// private buffers at these array-field paths (`stored_array_copy.rs`).
    pub(super) struct_array_copies: HashMap<usize, Vec<Vec<usize>>>,
    /// Transitive per-callee by-value parameter escape summary (`stored_array_copy.rs`).
    pub(super) param_struct_escapes: HashMap<String, Vec<bool>>,
    /// Argument/value expressions inside `hir_functions_by_name` bodies already planned for `rt_array_copy`.
    pub(super) preplanned_callee_copies: HashSet<usize>,
    /// Lowered registers of those places, consumed by the `copy_if_value_type`
    /// that copies them; the string names the place for the leftover check.
    pub(super) pending_struct_array_copies: HashMap<VReg, (Vec<Vec<usize>>, String)>,
    /// `stored_array_copy.rs` type-reachability memo `(ty, class) -> holds`,
    /// valid for the current `type_registry` (cleared when it is set).
    pub(super) stored_array_reach_memo: std::cell::RefCell<HashMap<(TypeId, TypeId), bool>>,
    /// Which calls write what, for the unit being lowered.
    pub(super) call_writes: std::cell::RefCell<super::call_writes::CallWrites>,
    /// Registers of the planned fresh call-argument temporaries
    /// (`struct_return_releases.arg_temp_sources`), by expression address;
    /// `None` once a node lowered twice or not through the plain call arm.
    pub(super) arg_temp_regs: HashMap<usize, Option<VReg>>,
    /// Stage S5: unbound inline struct temporaries within the current
    /// statement (`stmt_temp_structs`), drained at the end of the statement.
    pub(super) stmt_temp_regs: Vec<(usize, VReg)>,
    /// Per-function plan for freeing returned struct blocks the caller drops.
    pub(super) struct_return_releases: super::returned_struct_free::StructReturnReleases,
    /// `struct_return_releases.release_locals` whose `Let` stored the call's
    /// own result register into the slot.
    pub(super) struct_release_ready: std::collections::HashSet<usize>,
    /// Scoped opt-in for the outer `StructInit` of a non-escaping literal local
    /// or discarded literal to track coerced `f64?`/float field boxes.
    pub(super) track_struct_init_coerced_tokens: bool,
    /// Fresh coerced-field release tokens created by a `StructInit` (`dest` ->
    /// `(release_fn, arg_vregs)` pairs), claimed by `Let` or discarded `Expr`.
    pub(super) struct_init_coerced_tokens: HashMap<VReg, Vec<(&'static str, Vec<VReg>)>>,
    /// Spilled token local slots released with a `struct_release_ready` local.
    pub(super) struct_release_field_tokens: HashMap<usize, Vec<(&'static str, Vec<usize>)>>,
    /// Scoped opt-in for an option-forwarding call (`fn opt<A>(x: A?) -> A?`)
    /// passed directly into a non-escaping/answered outer call to defer its
    /// coercion release tokens to the outer call.
    pub(super) track_forwarded_opt_tokens: bool,
    /// Deferred coercion tokens produced by an option-forwarding call (`dest` ->
    /// `(release_fn, arg_vregs)` pairs), claimed by the enclosing call.
    pub(super) forwarded_opt_tokens: HashMap<VReg, Vec<(&'static str, Vec<VReg>)>>,
    /// Last `If` / `Block` / `Match` (`LetIn`) expressions confirmed at lowering
    /// time to produce only fresh wrapped values (`wrapped_locals`) or fresh
    /// scalar `Option`s.
    pub(super) last_fresh_wrapped_if: Option<(crate::mir::VReg, WrappedConfirmProof)>,
    pub(super) last_fresh_wrapped_block: Option<(crate::mir::VReg, WrappedConfirmProof)>,
    pub(super) last_fresh_wrapped_match: Option<(crate::mir::VReg, WrappedConfirmProof)>,
    pub(super) last_fresh_scalar_option_if: Option<(crate::mir::VReg, TypeId)>,
    pub(super) last_fresh_scalar_option_block: Option<(crate::mir::VReg, TypeId)>,
    pub(super) last_fresh_scalar_option_match: Option<(crate::mir::VReg, TypeId)>,
    /// Addresses of each object's release-token slot. Assign real slots in
    /// end_function after lowering has discovered all lambda and block locals.
    pub(super) object_token_addresses: std::collections::BTreeMap<usize, Vec<VReg>>,
    /// Locals first set to a join of plain scalars (`is_plain_scalar_join`).
    pub(super) plain_join_locals: std::collections::HashSet<usize>,
    /// `A?` (optional `ANY`) locals currently proven present by an enclosing
    /// `if x.?:` guard (`rt_is_present(x)`). Returning `x` into `-> A` (`ANY`)
    /// unwraps one Option layer (`rt_unwrap_or_self`) per Decision 34 rule 0 (ii)
    /// (seed_guarded_option_returned_as_type_parameter_2026-12-24).
    pub(super) guarded_optional_locals: std::collections::HashSet<usize>,
    /// Locals initialized from an element of an array of optional scalars
    /// (`val held = o[0]`, `for x in o`). Array slots already carry their
    /// exact runtime representation (bare scalar / `nil` vs `Option::Some` / `Option::None`).
    pub(super) array_elem_option_locals: std::collections::HashSet<usize>,
    /// `val p: Option<i64> = a.last()`: false until its `Let` is lowered, then
    /// true when an accessor filled it. Only `val` locals are in the map.
    pub(super) accessor_option_locals: HashMap<usize, bool>,
    /// Results of `closure_result_calls` whose argument snapshot was made:
    /// the register IS that private copy, owned by the caller.
    pub(super) closure_owned_results: HashMap<VReg, TypeId>,
    /// Reference to trait infos for vtable slot resolution (static polymorphism)
    pub(super) trait_infos: Option<&'a std::collections::HashMap<String, crate::hir::HirTraitInfo>>,
    /// Project-wide trait implementations for cross-module vtable dispatch.
    pub(super) global_trait_impls: Option<&'a std::collections::HashMap<String, Vec<String>>>,
    /// DI configuration for constructor injection
    pub(super) di_config: Option<DiConfig>,
    /// Active DI profile for selecting profile-specific bindings.
    pub(super) di_profile: String,
    /// Map of injectable function names to parameter types, source type hints, and inject flags (#1013)
    pub(super) inject_functions: HashMap<String, Vec<(TypeId, Option<String>, bool)>>,
    /// All lowered function names, used by convention DI to avoid inventing constructors.
    pub(super) available_functions: HashSet<String>,
    /// Parameter types for direct function calls whose global expression only carries return type.
    pub(super) function_param_types: HashMap<String, Vec<TypeId>>,
    /// Imported function names visible in the current module (from `use` declarations).
    pub(super) imported_function_names: HashSet<String>,
    /// Per-imported-function read-only/non-retaining parameter summary.
    pub(super) imported_readonly_params: HashMap<String, Vec<bool>>,
    /// Cross-module private-helper collisions: bare `_name` defined by several
    /// co-compiled files with differing signatures (import flattening merges
    /// them; codegen name maps are last-write-wins → wrong-variant dispatch /
    /// SIGSEGV, e.g. `_sin(f32)` vs `_sin(f64)` in rollball). Maps bare name →
    /// definitions in lowering order as (param types, mangled name). Defs are
    /// emitted under the mangled name; call sites resolve by exact arg-type
    /// match, falling back to the extern decl (if any) then the last def
    /// (= previous behavior). See
    /// doc/08_tracking/bug/cranelift_f32_trig_wrapper_codegen_2026-07-02.md.
    pub(super) private_dup_overloads: HashMap<String, Vec<(Vec<TypeId>, String)>>,
    /// Extern fn names for the module being lowered (dup-overload fallback).
    pub(super) extern_fn_name_set: HashSet<String>,
    /// Extern fn names redirected to a different link symbol (`@extern(..., "target")`).
    pub(super) extern_link_names: HashSet<String>,
    /// Types of HIR globals, used to recover method calls parsed as `GLOBAL.method`.
    pub(super) global_types: HashMap<String, TypeId>,
    /// Globals proven to be compile-time immutable primitives (scalars, strings,
    /// function items, or typed buffer-free arrays) for put-back global-escape checks.
    pub(super) const_primitive_globals: HashSet<String>,
    /// Function-typed globals whose calls must load the stored closure value.
    pub(super) function_value_globals: HashSet<String>,
    /// Singleton instance cache for DI (impl_type -> VReg)
    pub(super) singleton_cache: HashMap<String, super::super::instructions::VReg>,
    /// Dependency graph for cycle detection (#1009)
    pub(super) dependency_graph: crate::di::DependencyGraph,
    /// Trait impls declared in THIS module only. Concrete-receiver method
    /// calls devirtualize unless the impl is local: cross-module concrete
    /// receivers must stay direct calls (bug: SimpleOS desktop fb-init
    /// triple-fault — global impls turned `cpu.init(...)` into vtable
    /// dispatch, erased the static refs, and let --gc-sections prune every
    /// Engine2D backend).
    pub(super) local_trait_impls: HashMap<String, HashSet<String>>,
    /// Current DI resolution stack for cycle detection
    pub(super) di_resolution_stack: Vec<String>,
    /// Coverage instrumentation mode
    pub(super) coverage_enabled: bool,
    /// Counter for generating unique decision IDs
    pub(super) decision_counter: u32,
    /// Counter for generating unique condition IDs per decision
    pub(super) condition_counters: HashMap<u32, u32>,
    /// Counter for generating unique path IDs (function entry coverage)
    pub(super) path_counter: u32,
    /// Current file being lowered (for coverage source locations)
    pub(super) current_file: Option<String>,
    /// Last expression value for implicit returns (non-void functions)
    pub(super) last_expr_value: Option<super::super::instructions::VReg>,
    /// `(function name, type)` while lowering a block EXPRESSION in that function:
    /// its tail `HirStmt::Expr` is the block's value, so it is coerced to the
    /// block's type rather than to the function's return type.
    pub(super) block_expr_tail: Option<(String, crate::hir::TypeId)>,
    /// (line, column) of the decision currently being lowered — set around
    /// `lower_expr(condition)` for `if`/`while`/`assert`/`assume` so nested
    /// `and`/`or` sub-condition probes (emitted deep inside `lower_binary_expr`,
    /// which has no direct access to the enclosing `HirStmt`) can still report
    /// a real source location instead of `0, 0`.
    pub(super) current_decision_span: Option<(u32, u32)>,
    /// VRegs known to hold tagged RuntimeValues (from runtime function calls, BoxInt, etc.)
    /// Used to avoid double-tagging when enum payloads flow into typed variables.
    pub(super) tagged_vregs: std::collections::HashSet<super::super::instructions::VReg>,
    /// Local indices known to hold tagged RuntimeValues
    pub(super) tagged_locals: std::collections::HashSet<usize>,
    /// Locals known to hold the current length of an array local.
    pub(super) len_local_sources: HashMap<usize, usize>,
    /// Array locals known to have been created with a capacity local.
    pub(super) array_capacity_local_sources: HashMap<usize, usize>,
    /// Locals whose current value is provably integer 0 along straight-line flow.
    pub(super) zero_int_locals: HashSet<usize>,
    /// Active loop-body proofs of `index < array.len()`.
    pub(super) active_array_len_bounds: Vec<ArrayLenBoundProof>,
    /// Active loop-body proofs that `array.push(x)` targets slot `index`.
    pub(super) active_array_append_bounds: Vec<ArrayAppendBoundProof>,
    /// Hoisted array header/data pointers for proven append loops.
    pub(super) active_array_append_ptrs: Vec<ArrayAppendPtrs>,
    /// Hoisted array data pointers for read-only loops with active length proofs.
    pub(super) active_array_data_ptrs: Vec<(usize, VReg)>,
    /// Hoisted `[u8]` read pointers: the data pointer with bit 0 set when the
    /// array is NOT byte-packed (slot layout), computed once per loop entry.
    pub(super) active_array_u8_data_ptrs: Vec<(usize, VReg)>,
    /// Array locals allocated only to receive ignored appends.
    pub(super) dead_append_array_locals: HashSet<usize>,
    /// True when the compilation target's `rt_array_push` returns the
    /// possibly realloc-moved array header (FAM freestanding C runtimes; see
    /// `Target::array_push_returns_header`). If set, every push emission must
    /// capture the call result as the post-grow array value — for the
    /// expression value AND for the statement-position receiver store-back —
    /// or a grow loop keeps re-pushing the stale pre-grow block
    /// (doc/08_tracking/bug/array_push_stale_receiver_store_arm64_2026-09-25.md).
    pub(super) array_push_returns_header: bool,
    /// Lower statically typed `[i64]` element reads/writes/pushes through the
    /// layout-aware `rt_typed_words_i64_*` lane (default on; off for freestanding
    /// runtimes that do not define it).
    pub(super) signed_word_lane: bool,
    /// Parameters of the lambda bodies being lowered: `(local index, type)`,
    /// innermost last. A lambda parameter's local index is only live inside
    /// its body and is REUSED by a later local of the enclosing function, so
    /// the function's local table must not be consulted for it
    /// (`recover_receiver_type`): `val f = \i: xs[i]` read `f`'s own slot type
    /// for `i` and indexed with the tagged word.
    pub(super) lambda_param_types: Vec<(usize, TypeId)>,
    /// Lambda bodies being lowered, innermost last. A `return` inside a lambda
    /// body leaves the lambda, so it is typed by the return type the outlined
    /// function DECLARES (see `expand_with_outlined`), never by the enclosing
    /// function, and runs none of the enclosing function's contracts, defers
    /// or drops.
    pub(super) lambda_frames: Vec<LambdaFrame>,
    /// Site-J value-struct parameter entry copies for active lambdas being
    /// lowered (`(lambda_depth, copy)`), freed on exit when non-escaping.
    pub(super) lambda_param_copy_frees: Vec<(usize, ParamCopyFree)>,
    /// Entry snapshots of the `for` loops being lowered, innermost last: the
    /// private `rt_array_copy` a loop walks when its body may change the array
    /// it iterates, with `lambda_frames.len()` at the loop and optional
    /// copied-struct-element cleanup metadata. A `return` in the same frame
    /// releases them; the loop exit releases its own.
    pub(super) for_entry_snapshots: Vec<ForEntrySnapshot>,
    /// Todo 878: the text loops being lowered whose iteration string is freed
    /// at the latch (`text_loop_var_only_read`), innermost last, as
    /// `(characters array, index local, lambda_frames.len(), loop depth)`. A
    /// `break` out of that loop or a `return` in the same frame skips the
    /// latch, so it frees the current and the unvisited strings itself.
    pub(super) text_loop_char_drops: Vec<(VReg, usize, usize, usize)>,
    /// Inlined BDD examples being lowered, innermost last. A `return` in an
    /// example body leaves the EXAMPLE (jumps to its `rt_bdd_it_end`), not the
    /// enclosing function.
    pub(super) example_scopes: Vec<ExampleScope>,
    /// HIR functions indexed by name for generic/const-generic specialization.
    pub(super) hir_functions_by_name: HashMap<String, HirFunction>,
    /// Names with more than one definition: `hir_functions_by_name` holds only
    /// the last one, so its body answers for no call.
    pub(super) repeated_function_names: HashSet<String>,
    /// Generic HIR functions whose unspecialized bodies contain an unresolved
    /// `TypeParamStaticCall` (e.g., `C.from_iter(self)` in a trait default).
    /// They stay in `hir_functions_by_name` for `$__spec_*` specialization,
    /// but their unspecialized bodies are omitted from MIR and vtable slots so
    /// unused/specialized templates do not leak unresolved external symbols.
    pub(super) unspecialized_template_fns: HashSet<String>,
    /// Queue of specialized HIR functions discovered while lowering call sites.
    pub(super) pending_specializations: Vec<PendingSpecialization>,
    /// Cache of specialization key -> emitted specialized MIR function name.
    pub(super) specialization_cache: HashMap<SpecializationKey, String>,
    /// Specialization name -> its `T` bindings, for the call-site copy decision
    /// (a param the specialized body retypes to a value struct copies on entry).
    pub(super) specialization_targets: HashMap<String, HashMap<String, TypeId>>,
    /// Specialization name -> (element, array) types its result is refined to
    /// (`generic_instantiate`): the body returns a fresh `[elem]` literal.
    pub(super) spec_array_refine: HashMap<String, (TypeId, TypeId)>,
    /// Active type parameter -> concrete TypeId bindings while lowering a specialized body.
    pub(super) active_type_param_targets: HashMap<String, TypeId>,
    /// Active const generic parameter -> integer value bindings while lowering a specialized body.
    pub(super) active_const_generic_values: HashMap<String, i64>,
    /// Active local/param TypeId overrides (e.g., concrete iter type inside specialized from_iter).
    pub(super) active_local_type_overrides: HashMap<usize, TypeId>,
    /// Per-module outlined container-copy helper cache (`TypeId -> helper symbol`).
    pub(super) container_copy_helpers: HashMap<TypeId, String>,
    /// Worklist of outlined container-copy helpers `(ty, helper_name)` to lower in `lower_module`.
    pub(super) pending_container_copy_helpers: Vec<(TypeId, String)>,
    /// Sanitized module-unique prefix for outlined container-copy helpers.
    pub(super) container_copy_module_prefix: String,
}

/// Read-only view of the in-progress call-tree fixed point.
pub(super) struct CallTreeReadOnlyCtx<'a> {
    admitted: &'a HashMap<String, Vec<Option<TypeId>>>,
    /// When set, `leaf_stmt_ok` / `leaf_expr_ok` also admits index, field, and
    /// array-append mutations to plain non-`param` locals whose type cannot
    /// transitively share mutable storage with this value-struct type.
    disjoint_mut_target: Option<TypeId>,
}

/// One site-J entry copy released on function exit (`emit_param_copy_frees`).
#[derive(Debug, Clone)]
pub(super) struct ParamCopyFree {
    /// Parameter local index.
    pub(super) param: usize,
    /// The incoming handle and the entry copy made from it.
    pub(super) incoming: VReg,
    pub(super) copy: VReg,
    /// Todo 1149: `rt_object_unscoped(copy)` taken right after the copy was
    /// made. The exit free validates this token against the current scope.
    pub(super) unscoped: VReg,
    pub(super) ty: TypeId,
    /// Deep-copied inner value-struct fields freed with the outer block.
    pub(super) inner: Vec<super::returned_struct_free::InnerFree>,
}

/// Incoming `RuntimeArray` or `RuntimeDict` handle saved at entry for a `mut`
/// collection parameter that is whole-local reassigned in the function body; on
/// function exit, if the parameter slot now holds a different handle, its
/// contents are copied back into `incoming` so the caller sees the reassignment.
#[derive(Debug, Clone)]
struct MutArrayParamWriteback {
    local_idx: usize,
    ty: TypeId,
    incoming: VReg,
    is_dict: bool,
}

/// `x` of `rt_unwrap_or_self(x)` / `rt_enum_payload(x)`: the wrapper whose
/// payload block the expression yields.
fn payload_extraction_arg(e: &HirExpr) -> Option<&HirExpr> {
    match &e.kind {
        HirExprKind::BuiltinCall { name, args }
            if matches!(name.as_str(), "rt_unwrap_or_self" | "rt_enum_payload") && args.len() == 1 =>
        {
            Some(&args[0])
        }
        _ => None,
    }
}

impl<'a> MirLowerer<'a> {
    pub fn new() -> Self {
        Self {
            state: LowererState::Idle,
            contract_mode: ContractMode::All,
            refined_types: None,
            type_registry: None,
            defer_accessor_unbox: false,
            erased_local_class_types: HashMap::new(),
            local_type_name_hints: HashMap::new(),
            local_trait_dispatch: HashMap::new(),
            type_value_kinds: HashMap::new(),
            array_move_sites: Default::default(),
            capture_plan: Default::default(),
            capture_snapshot_release: false,
            capture_snapshot_frees: HashMap::new(),
            capture_copy_frees: Vec::new(),
            snapshot_captured_arrays: false,
            owned_captures: false,
            builtin_capture_length: false,
            block_array_release: false,
            struct_releases: true,
            literal_releases: false,
            scalar_option_releases: false,
            variant_tests_shadowed: false,
            option_payload_helpers_shadowed: false,
            block_release_ready: HashMap::new(),
            borrow_summary: Default::default(),
            last_plain_call: None,
            fresh_text_call_regs: HashSet::new(),
            fresh_text_receiver: None,
            fresh_text_lambdas: HashSet::new(),
            slice_lambda_candidates: HashSet::new(),
            fresh_text_lambda_borrowed: HashMap::new(),
            last_plain_method: None,
            last_method_result: None,
            struct_init_raw_fields: HashMap::new(),
            block_release_owned: HashMap::new(),
            borrowed_obj_params: std::collections::HashSet::new(),
            fresh_obj_pending: std::collections::HashSet::new(),
            fresh_obj_result_locals: std::collections::HashSet::new(),
            fresh_obj_owned: Vec::new(),
            temp_object_releases: Default::default(),
            temp_object_regs: HashMap::new(),
            fresh_struct_returns: HashMap::new(),
            fresh_array_returns: HashMap::new(),
            fresh_wrapped_returns: HashMap::new(),
            fresh_wrapped_array_returns: HashMap::new(),
            fresh_float_opt_returns: std::collections::HashSet::new(),
            fresh_scalar_opt_returns: HashMap::new(),
            fresh_inner_fields: HashMap::new(),
            fresh_struct_array_fields: HashMap::new(),
            fresh_scalar_arrays: HashMap::new(),
            param_scalar_array_only: HashSet::new(),
            entry_copy_params: HashMap::new(),
            call_tree_read_only_params: HashMap::new(),
            literal_lend_params: HashMap::new(),
            arg_temp_regs: HashMap::new(),
            stmt_temp_regs: Vec::new(),
            param_copy_lends: HashMap::new(),
            array_param_moves: HashSet::new(),
            param_copy_lend_bad: HashSet::new(),
            param_copy_binds: HashMap::new(),
            param_copy_binds_ok: HashSet::new(),
            aliased_struct_params: HashSet::new(),
            struct_copy_elided_lets: HashSet::new(),
            local_place_origins: HashMap::new(),
            fresh_non_escaping_array_locals: HashSet::new(),
            dead_value_stmts: HashSet::new(),
            struct_push_elided_args: HashSet::new(),
            single_place_array_struct_copies: HashSet::new(),
            return_value_exprs: HashSet::new(),
            fresh_value_struct_regs: HashSet::new(),
            uncopied_struct_params: HashSet::new(),
            uncopied_for_struct_locals: HashSet::new(),
            uncopied_for_array_locals: HashSet::new(),
            uncopied_shared_locals: HashSet::new(),
            uncopied_lambda_captures: HashSet::new(),
            fresh_wrapped_subject_locals: HashSet::new(),
            current_call_is_return_value: false,
            current_func_local_types: Vec::new(),
            stored_array_copies: HashSet::new(),
            deep_array_copies: HashSet::new(),
            struct_array_copies: HashMap::new(),
            param_struct_escapes: HashMap::new(),
            preplanned_callee_copies: HashSet::new(),
            pending_struct_array_copies: HashMap::new(),
            stored_array_reach_memo: Default::default(),
            call_writes: Default::default(),
            struct_return_releases: Default::default(),
            struct_release_ready: std::collections::HashSet::new(),
            track_struct_init_coerced_tokens: false,
            struct_init_coerced_tokens: HashMap::new(),
            struct_release_field_tokens: HashMap::new(),
            track_forwarded_opt_tokens: false,
            forwarded_opt_tokens: HashMap::new(),
            last_fresh_wrapped_if: None,
            last_fresh_wrapped_block: None,
            last_fresh_wrapped_match: None,
            last_fresh_scalar_option_if: None,
            last_fresh_scalar_option_block: None,
            last_fresh_scalar_option_match: None,
            object_token_addresses: Default::default(),
            plain_join_locals: Default::default(),
            guarded_optional_locals: Default::default(),
            array_elem_option_locals: Default::default(),
            accessor_option_locals: HashMap::new(),
            closure_owned_results: HashMap::new(),
            trait_infos: None,
            global_trait_impls: None,
            di_config: None,
            di_profile: "default".to_string(),
            inject_functions: HashMap::new(),
            available_functions: HashSet::new(),
            function_param_types: HashMap::new(),
            imported_function_names: HashSet::new(),
            imported_readonly_params: HashMap::new(),
            private_dup_overloads: HashMap::new(),
            extern_fn_name_set: HashSet::new(),
            extern_link_names: HashSet::new(),
            global_types: HashMap::new(),
            const_primitive_globals: HashSet::new(),
            function_value_globals: HashSet::new(),
            singleton_cache: HashMap::new(),
            dependency_graph: crate::di::DependencyGraph::default(),
            local_trait_impls: HashMap::new(),
            di_resolution_stack: Vec::new(),
            coverage_enabled: false,
            decision_counter: 0,
            condition_counters: HashMap::new(),
            path_counter: 0,
            current_file: None,
            last_expr_value: None,
            block_expr_tail: None,
            current_decision_span: None,
            tagged_vregs: std::collections::HashSet::new(),
            tagged_locals: std::collections::HashSet::new(),
            len_local_sources: HashMap::new(),
            array_capacity_local_sources: HashMap::new(),
            zero_int_locals: HashSet::new(),
            active_array_len_bounds: Vec::new(),
            active_array_append_bounds: Vec::new(),
            active_array_append_ptrs: Vec::new(),
            active_array_data_ptrs: Vec::new(),
            active_array_u8_data_ptrs: Vec::new(),
            dead_append_array_locals: HashSet::new(),
            array_push_returns_header: false,
            signed_word_lane: true,
            lambda_param_types: Vec::new(),
            lambda_frames: Vec::new(),
            lambda_param_copy_frees: Vec::new(),
            for_entry_snapshots: Vec::new(),
            text_loop_char_drops: Vec::new(),
            example_scopes: Vec::new(),
            hir_functions_by_name: HashMap::new(),
            repeated_function_names: HashSet::new(),
            unspecialized_template_fns: HashSet::new(),
            pending_specializations: Vec::new(),
            specialization_cache: HashMap::new(),
            specialization_targets: HashMap::new(),
            spec_array_refine: HashMap::new(),
            active_type_param_targets: HashMap::new(),
            active_const_generic_values: HashMap::new(),
            active_local_type_overrides: HashMap::new(),
            container_copy_helpers: HashMap::new(),
            pending_container_copy_helpers: Vec::new(),
            container_copy_module_prefix: String::new(),
        }
    }

    /// Create a lowerer with a specific contract mode
    pub fn with_contract_mode(contract_mode: ContractMode) -> Self {
        Self {
            state: LowererState::Idle,
            contract_mode,
            refined_types: None,
            type_registry: None,
            defer_accessor_unbox: false,
            erased_local_class_types: HashMap::new(),
            local_type_name_hints: HashMap::new(),
            local_trait_dispatch: HashMap::new(),
            type_value_kinds: HashMap::new(),
            array_move_sites: Default::default(),
            capture_plan: Default::default(),
            capture_snapshot_release: false,
            capture_snapshot_frees: HashMap::new(),
            capture_copy_frees: Vec::new(),
            snapshot_captured_arrays: false,
            owned_captures: false,
            builtin_capture_length: false,
            block_array_release: false,
            struct_releases: true,
            literal_releases: false,
            scalar_option_releases: false,
            variant_tests_shadowed: false,
            option_payload_helpers_shadowed: false,
            block_release_ready: HashMap::new(),
            borrow_summary: Default::default(),
            last_plain_call: None,
            fresh_text_call_regs: HashSet::new(),
            fresh_text_receiver: None,
            fresh_text_lambdas: HashSet::new(),
            slice_lambda_candidates: HashSet::new(),
            fresh_text_lambda_borrowed: HashMap::new(),
            last_plain_method: None,
            last_method_result: None,
            struct_init_raw_fields: HashMap::new(),
            block_release_owned: HashMap::new(),
            borrowed_obj_params: std::collections::HashSet::new(),
            fresh_obj_pending: std::collections::HashSet::new(),
            fresh_obj_result_locals: std::collections::HashSet::new(),
            fresh_obj_owned: Vec::new(),
            temp_object_releases: Default::default(),
            temp_object_regs: HashMap::new(),
            fresh_struct_returns: HashMap::new(),
            fresh_array_returns: HashMap::new(),
            fresh_wrapped_returns: HashMap::new(),
            fresh_wrapped_array_returns: HashMap::new(),
            fresh_float_opt_returns: std::collections::HashSet::new(),
            fresh_scalar_opt_returns: HashMap::new(),
            fresh_inner_fields: HashMap::new(),
            fresh_struct_array_fields: HashMap::new(),
            fresh_scalar_arrays: HashMap::new(),
            param_scalar_array_only: HashSet::new(),
            entry_copy_params: HashMap::new(),
            call_tree_read_only_params: HashMap::new(),
            literal_lend_params: HashMap::new(),
            arg_temp_regs: HashMap::new(),
            stmt_temp_regs: Vec::new(),
            param_copy_lends: HashMap::new(),
            array_param_moves: HashSet::new(),
            param_copy_lend_bad: HashSet::new(),
            param_copy_binds: HashMap::new(),
            param_copy_binds_ok: HashSet::new(),
            aliased_struct_params: HashSet::new(),
            struct_copy_elided_lets: HashSet::new(),
            local_place_origins: HashMap::new(),
            fresh_non_escaping_array_locals: HashSet::new(),
            dead_value_stmts: HashSet::new(),
            struct_push_elided_args: HashSet::new(),
            single_place_array_struct_copies: HashSet::new(),
            return_value_exprs: HashSet::new(),
            fresh_value_struct_regs: HashSet::new(),
            uncopied_struct_params: HashSet::new(),
            uncopied_for_struct_locals: HashSet::new(),
            uncopied_for_array_locals: HashSet::new(),
            uncopied_shared_locals: HashSet::new(),
            uncopied_lambda_captures: HashSet::new(),
            fresh_wrapped_subject_locals: HashSet::new(),
            current_call_is_return_value: false,
            current_func_local_types: Vec::new(),
            stored_array_copies: HashSet::new(),
            deep_array_copies: HashSet::new(),
            struct_array_copies: HashMap::new(),
            param_struct_escapes: HashMap::new(),
            preplanned_callee_copies: HashSet::new(),
            pending_struct_array_copies: HashMap::new(),
            stored_array_reach_memo: Default::default(),
            call_writes: Default::default(),
            struct_return_releases: Default::default(),
            struct_release_ready: std::collections::HashSet::new(),
            track_struct_init_coerced_tokens: false,
            struct_init_coerced_tokens: HashMap::new(),
            struct_release_field_tokens: HashMap::new(),
            track_forwarded_opt_tokens: false,
            forwarded_opt_tokens: HashMap::new(),
            last_fresh_wrapped_if: None,
            last_fresh_wrapped_block: None,
            last_fresh_wrapped_match: None,
            last_fresh_scalar_option_if: None,
            last_fresh_scalar_option_block: None,
            last_fresh_scalar_option_match: None,
            object_token_addresses: Default::default(),
            plain_join_locals: Default::default(),
            guarded_optional_locals: Default::default(),
            array_elem_option_locals: Default::default(),
            accessor_option_locals: HashMap::new(),
            closure_owned_results: HashMap::new(),
            trait_infos: None,
            global_trait_impls: None,
            di_config: None,
            di_profile: "default".to_string(),
            inject_functions: HashMap::new(),
            available_functions: HashSet::new(),
            function_param_types: HashMap::new(),
            imported_function_names: HashSet::new(),
            imported_readonly_params: HashMap::new(),
            private_dup_overloads: HashMap::new(),
            extern_fn_name_set: HashSet::new(),
            extern_link_names: HashSet::new(),
            global_types: HashMap::new(),
            const_primitive_globals: HashSet::new(),
            function_value_globals: HashSet::new(),
            singleton_cache: HashMap::new(),
            dependency_graph: crate::di::DependencyGraph::default(),
            local_trait_impls: HashMap::new(),
            di_resolution_stack: Vec::new(),
            coverage_enabled: false,
            tagged_vregs: std::collections::HashSet::new(),
            tagged_locals: std::collections::HashSet::new(),
            len_local_sources: HashMap::new(),
            array_capacity_local_sources: HashMap::new(),
            zero_int_locals: HashSet::new(),
            active_array_len_bounds: Vec::new(),
            active_array_append_bounds: Vec::new(),
            active_array_append_ptrs: Vec::new(),
            active_array_data_ptrs: Vec::new(),
            active_array_u8_data_ptrs: Vec::new(),
            dead_append_array_locals: HashSet::new(),
            array_push_returns_header: false,
            signed_word_lane: true,
            lambda_param_types: Vec::new(),
            lambda_frames: Vec::new(),
            lambda_param_copy_frees: Vec::new(),
            for_entry_snapshots: Vec::new(),
            text_loop_char_drops: Vec::new(),
            example_scopes: Vec::new(),
            decision_counter: 0,
            condition_counters: HashMap::new(),
            path_counter: 0,
            current_file: None,
            last_expr_value: None,
            block_expr_tail: None,
            current_decision_span: None,
            hir_functions_by_name: HashMap::new(),
            repeated_function_names: HashSet::new(),
            unspecialized_template_fns: HashSet::new(),
            pending_specializations: Vec::new(),
            specialization_cache: HashMap::new(),
            specialization_targets: HashMap::new(),
            spec_array_refine: HashMap::new(),
            active_type_param_targets: HashMap::new(),
            active_const_generic_values: HashMap::new(),
            active_local_type_overrides: HashMap::new(),
            container_copy_helpers: HashMap::new(),
            pending_container_copy_helpers: Vec::new(),
            container_copy_module_prefix: String::new(),
        }
    }

    pub fn with_di_config(mut self, di_config: Option<DiConfig>) -> Self {
        self.di_config = di_config;
        self
    }

    pub fn with_di_profile(mut self, profile: impl Into<String>) -> Self {
        self.di_profile = profile.into();
        self
    }

    /// Enable coverage instrumentation
    pub fn with_coverage(mut self, enabled: bool) -> Self {
        self.coverage_enabled = enabled;
        self
    }

    pub(super) fn local_index_for_expr(expr: &HirExpr) -> Option<usize> {
        match &expr.kind {
            HirExprKind::Local(idx) => Some(*idx),
            _ => None,
        }
    }

    /// The array local whose `.len()` this expression is. Only an array
    /// receiver qualifies: the loop preheader hoists `rt_array_data_ptr` from
    /// it, which a tuple or text local does not have.
    /// Bug: seed_jit_len_bound_proof_accepts_non_array_receiver_2026-11-27
    pub(super) fn array_local_for_len_expr(&self, expr: &HirExpr) -> Option<usize> {
        match &expr.kind {
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.is_empty()
                && method == "len"
                && self
                    .type_registry
                    .is_some_and(|tr| matches!(tr.get(receiver.ty), Some(crate::hir::HirType::Array { .. }))) =>
            {
                Self::local_index_for_expr(receiver)
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.is_empty() && matches!(method.as_str(), "to_u64" | "to_i64" | "to_usize") => {
                self.array_local_for_len_expr(receiver)
            }
            _ => None,
        }
    }

    pub(super) fn capacity_local_for_new_array_expr(expr: &HirExpr) -> Option<usize> {
        match &expr.kind {
            HirExprKind::Call { func, args } if args.len() == 1 => {
                if matches!(&func.kind, HirExprKind::Global(name) if matches!(name.as_str(), "rt_array_new_with_cap" | "rt_array_new_with_cap_u64"))
                {
                    Self::local_index_for_expr(&args[0])
                } else {
                    None
                }
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.is_empty() && matches!(method.as_str(), "to_u64" | "to_i64" | "to_usize") => {
                Self::capacity_local_for_new_array_expr(receiver)
            }
            _ => None,
        }
    }

    pub(super) fn record_len_local_source(&mut self, local_index: usize, value: Option<&HirExpr>) {
        self.len_local_sources.remove(&local_index);
        self.len_local_sources.retain(|_, array_idx| *array_idx != local_index);
        if let Some(array_local_index) = value.and_then(|v| self.array_local_for_len_expr(v)) {
            self.len_local_sources.insert(local_index, array_local_index);
        }
    }

    /// Drop each `n = xs.len()` that `stmt` makes stale: it may shorten `xs`, or
    /// it writes `n` somewhere inside. A loop needs this before its body is
    /// lowered as well, because the end of the body runs before its start.
    pub(super) fn forget_stale_len_sources(&mut self, stmt: &HirStmt) {
        if self.len_local_sources.is_empty() {
            return;
        }
        // Recorded by the statement itself (`record_len_local_source`).
        let own = match stmt {
            HirStmt::Let { local_index, .. } => Some(*local_index),
            HirStmt::Assign { target, .. } => Self::local_index_for_expr(target),
            _ => None,
        };
        let stmt = std::slice::from_ref(stmt);
        self.len_local_sources.retain(|len_local, array_local| {
            !Self::body_may_mutate_or_escape_array(stmt, *array_local)
                && (own == Some(*len_local) || !super::array_move::stmts_write_through_local(stmt, *len_local, &|_| false))
        });
    }

    pub(super) fn record_array_capacity_local_source(&mut self, local_index: usize, value: Option<&HirExpr>) {
        self.array_capacity_local_sources.remove(&local_index);
        self.array_capacity_local_sources
            .retain(|_, cap_idx| *cap_idx != local_index);
        if let Some(capacity_local_index) = value.and_then(Self::capacity_local_for_new_array_expr) {
            self.array_capacity_local_sources
                .insert(local_index, capacity_local_index);
        }
    }

    pub(super) fn forget_stale_capacity_sources(&mut self, stmt: &HirStmt) {
        if self.array_capacity_local_sources.is_empty() {
            return;
        }
        if matches!(stmt, HirStmt::InlineAsm { .. }) {
            self.array_capacity_local_sources.clear();
            return;
        }
        let own = match stmt {
            HirStmt::Let { local_index, .. } => Some(*local_index),
            HirStmt::Assign { target, .. } => Self::local_index_for_expr(target),
            _ => None,
        };
        let stmt = std::slice::from_ref(stmt);
        self.array_capacity_local_sources.retain(|array_local, cap_local| {
            let array_ok = own == Some(*array_local) || !Self::body_may_mutate_or_escape_array(stmt, *array_local);
            let cap_ok =
                own != Some(*cap_local) && !super::array_move::stmts_write_through_local(stmt, *cap_local, &|_| false);
            array_ok && cap_ok
        });
    }

    fn expr_is_int_const(expr: &HirExpr, expected: i64) -> bool {
        match &expr.kind {
            HirExprKind::Integer(n) => *n == expected,
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.is_empty() && matches!(method.as_str(), "to_u64" | "to_i64" | "to_usize") => {
                Self::expr_is_int_const(receiver, expected)
            }
            _ => false,
        }
    }

    fn stmt_is_unit_increment(stmt: &HirStmt, index_local: usize) -> bool {
        let HirStmt::Assign { target, value } = stmt else {
            return false;
        };
        if Self::local_index_for_expr(target) != Some(index_local) {
            return false;
        }
        match &value.kind {
            HirExprKind::Binary {
                op: BinOp::Add,
                left,
                right,
            } => {
                (Self::local_index_for_expr(left) == Some(index_local) && Self::expr_is_int_const(right, 1))
                    || (Self::expr_is_int_const(left, 1) && Self::local_index_for_expr(right) == Some(index_local))
            }
            _ => false,
        }
    }

    pub(super) fn record_zero_int_local(&mut self, local_index: usize, value: Option<&HirExpr>) {
        if value.is_some_and(|v| Self::expr_is_int_const(v, 0)) {
            self.zero_int_locals.insert(local_index);
        } else {
            self.zero_int_locals.remove(&local_index);
        }
    }

    pub(super) fn forget_stale_zero_int_locals(&mut self, stmt: &HirStmt) {
        if self.zero_int_locals.is_empty() {
            return;
        }
        match stmt {
            HirStmt::Let { local_index, .. } => {
                let stmt = std::slice::from_ref(stmt);
                self.zero_int_locals.retain(|local| {
                    *local == *local_index || !super::array_move::stmts_write_through_local(stmt, *local, &|_| false)
                });
            }
            HirStmt::Assign { target, .. } => {
                let own = Self::local_index_for_expr(target);
                let stmt = std::slice::from_ref(stmt);
                self.zero_int_locals.retain(|local| {
                    own == Some(*local) || !super::array_move::stmts_write_through_local(stmt, *local, &|_| false)
                });
            }
            HirStmt::Expr(_) | HirStmt::ProofHint { .. } | HirStmt::Calc { .. } => {
                let stmt = std::slice::from_ref(stmt);
                self.zero_int_locals
                    .retain(|local| !super::array_move::stmts_write_through_local(stmt, *local, &|_| false));
            }
            _ => self.zero_int_locals.clear(),
        }
    }

    pub(super) fn loop_len_bound_proof(&self, condition: &HirExpr) -> Option<ArrayLenBoundProof> {
        let HirExprKind::Binary { op, left, right } = &condition.kind else {
            return None;
        };
        if *op != BinOp::Lt || !Self::is_unsigned_int_type(left.ty) {
            return None;
        }
        let index_local_index = Self::local_index_for_expr(left)?;
        let len_local_index = Self::local_index_for_expr(right)?;
        let array_local_index = *self.len_local_sources.get(&len_local_index)?;
        Some(ArrayLenBoundProof {
            array_local_index,
            index_local_index,
        })
    }

    pub(super) fn loop_append_bound_proof(
        &self,
        condition: &HirExpr,
        body: &[HirStmt],
    ) -> Option<ArrayAppendBoundProof> {
        let HirExprKind::Binary { op, left, right } = &condition.kind else {
            return None;
        };
        if *op != BinOp::Lt || !Self::is_unsigned_int_type(left.ty) || !Self::is_unsigned_int_type(right.ty) {
            return None;
        }
        let index_local_index = Self::local_index_for_expr(left)?;
        let capacity_local_index = Self::local_index_for_expr(right)?;
        if !self.zero_int_locals.contains(&index_local_index) {
            return None;
        }
        self.array_capacity_local_sources
            .iter()
            .find_map(|(array_local_index, cap_idx)| {
                (*cap_idx == capacity_local_index
                    && Self::body_is_single_append_loop(
                        body,
                        *array_local_index,
                        index_local_index,
                        capacity_local_index,
                    ))
                .then_some(ArrayAppendBoundProof {
                    array_local_index: *array_local_index,
                    index_local_index,
                    capacity_local_index,
                })
            })
    }

    pub(super) fn index_has_active_len_bound(&self, receiver: &HirExpr, index: &HirExpr) -> bool {
        let Some(array_local_index) = Self::local_index_for_expr(receiver) else {
            return false;
        };
        let Some(index_local_index) = Self::local_index_for_expr(index) else {
            return false;
        };
        self.active_array_len_bounds
            .iter()
            .any(|proof| proof.array_local_index == array_local_index && proof.index_local_index == index_local_index)
    }

    pub(super) fn active_array_data_ptr(&self, receiver: &HirExpr, index: &HirExpr) -> Option<VReg> {
        if !self.index_has_active_len_bound(receiver, index) {
            return None;
        }
        let array_local_index = Self::local_index_for_expr(receiver)?;
        self.active_array_data_ptrs
            .iter()
            .rev()
            .find_map(|(idx, ptr)| (*idx == array_local_index).then_some(*ptr))
    }

    pub(super) fn active_array_u8_data_ptr(&self, receiver: &HirExpr, index: &HirExpr) -> Option<VReg> {
        if !self.index_has_active_len_bound(receiver, index) {
            return None;
        }
        let array_local_index = Self::local_index_for_expr(receiver)?;
        self.active_array_u8_data_ptrs
            .iter()
            .rev()
            .find_map(|(idx, ptr)| (*idx == array_local_index).then_some(*ptr))
    }

    pub(super) fn active_array_append_index(&self, receiver: &HirExpr) -> Option<usize> {
        let array_local_index = Self::local_index_for_expr(receiver)?;
        self.active_array_append_bounds
            .iter()
            .rev()
            .find_map(|proof| (proof.array_local_index == array_local_index).then_some(proof.index_local_index))
    }

    pub(super) fn active_array_append_ptrs(&self, receiver: &HirExpr) -> Option<ArrayAppendPtrs> {
        let array_local_index = Self::local_index_for_expr(receiver)?;
        self.active_array_append_ptrs
            .iter()
            .rev()
            .find_map(|ptrs| (ptrs.array_local_index == array_local_index).then_some(*ptrs))
    }

    pub(super) fn is_dead_append_array_local(&self, receiver: &HirExpr) -> bool {
        Self::local_index_for_expr(receiver).is_some_and(|idx| self.dead_append_array_locals.contains(&idx))
    }

    pub(super) fn body_may_mutate_or_escape_array(body: &[HirStmt], array_local_index: usize) -> bool {
        body.iter()
            .any(|stmt| Self::stmt_may_mutate_or_escape_array(stmt, array_local_index))
    }

    /// Whether the loop condition's `index < len` still holds wherever `body`
    /// reads the array: the index changes in the last statement or not at all.
    pub(super) fn index_keeps_its_bound(body: &[HirStmt], index_local: usize) -> bool {
        let before = match body.split_last() {
            Some((HirStmt::Assign { target, .. }, before)) if Self::local_index_for_expr(target) == Some(index_local) => before,
            _ => body,
        };
        !super::array_move::stmts_write_through_local(before, index_local, &|_| false)
    }

    fn stmt_may_mutate_or_escape_array(stmt: &HirStmt, array_local_index: usize) -> bool {
        match stmt {
            HirStmt::Assign { target, value } => {
                Self::expr_assigns_array(target, array_local_index)
                    || Self::expr_may_escape_array(value, array_local_index)
            }
            HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => Self::expr_may_escape_array(expr, array_local_index),
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                Self::expr_may_escape_array(condition, array_local_index)
                    || Self::body_may_mutate_or_escape_array(then_block, array_local_index)
                    || else_block
                        .as_ref()
                        .is_some_and(|body| Self::body_may_mutate_or_escape_array(body, array_local_index))
            }
            HirStmt::While { condition, body, .. } => {
                Self::expr_may_escape_array(condition, array_local_index)
                    || Self::body_may_mutate_or_escape_array(body, array_local_index)
            }
            HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
                Self::body_may_mutate_or_escape_array(body, array_local_index)
            }
            HirStmt::For { iterable, body, .. } => {
                Self::expr_may_escape_array(iterable, array_local_index)
                    || Self::body_may_mutate_or_escape_array(body, array_local_index)
            }
            HirStmt::Return(None)
            | HirStmt::Break
            | HirStmt::Continue
            | HirStmt::ProofHint { .. }
            | HirStmt::Calc { .. }
            | HirStmt::InlineAsm { .. } => false,
            HirStmt::Let { value, .. } => value
                .as_ref()
                .is_some_and(|expr| Self::expr_may_escape_array(expr, array_local_index)),
            HirStmt::Assert { condition, .. }
            | HirStmt::Assume { condition, .. }
            | HirStmt::Admit { condition, .. } => Self::expr_may_escape_array(condition, array_local_index),
        }
    }

    fn expr_assigns_array(expr: &HirExpr, array_local_index: usize) -> bool {
        match &expr.kind {
            HirExprKind::Local(idx) => *idx == array_local_index,
            HirExprKind::Index { receiver, .. } => Self::local_index_for_expr(receiver) == Some(array_local_index),
            _ => false,
        }
    }

    fn expr_may_escape_array(expr: &HirExpr, array_local_index: usize) -> bool {
        match &expr.kind {
            HirExprKind::Local(idx) => *idx == array_local_index,
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                (Self::local_index_for_expr(receiver) == Some(array_local_index) && method != "len")
                    || args
                        .iter()
                        .any(|arg| Self::expr_may_escape_array(arg, array_local_index))
            }
            HirExprKind::Call { func, args } => {
                Self::expr_may_escape_array(func, array_local_index)
                    || args
                        .iter()
                        .any(|arg| Self::expr_may_escape_array(arg, array_local_index))
            }
            HirExprKind::Binary { left, right, .. } => {
                Self::expr_may_escape_array(left, array_local_index)
                    || Self::expr_may_escape_array(right, array_local_index)
            }
            HirExprKind::Unary { operand, .. } => Self::expr_may_escape_array(operand, array_local_index),
            HirExprKind::Index { receiver, index } => {
                Self::expr_may_escape_array(index, array_local_index)
                    || (Self::local_index_for_expr(receiver) != Some(array_local_index)
                        && Self::expr_may_escape_array(receiver, array_local_index))
            }
            HirExprKind::Tuple(items) | HirExprKind::Array(items) | HirExprKind::VecLiteral(items) => items
                .iter()
                .any(|item| Self::expr_may_escape_array(item, array_local_index)),
            HirExprKind::Block(body) | HirExprKind::UnsafeBlock { statements: body, .. } => {
                Self::body_may_mutate_or_escape_array(body, array_local_index)
            }
            _ => {
                let mut children = Vec::new();
                super::array_move::expr_children(expr, &mut children);
                children
                    .into_iter()
                    .any(|child| Self::expr_may_escape_array(child, array_local_index))
            }
        }
    }

    fn body_is_single_append_loop(
        body: &[HirStmt],
        array_local_index: usize,
        index_local_index: usize,
        capacity_local_index: usize,
    ) -> bool {
        let Some((last, before)) = body.split_last() else {
            return false;
        };
        if !Self::stmt_is_unit_increment(last, index_local_index) {
            return false;
        }
        if super::array_move::stmts_write_through_local(before, index_local_index, &|_| false)
            || super::array_move::stmts_write_through_local(body, capacity_local_index, &|_| false)
        {
            return false;
        }
        let mut append_count = 0usize;
        for stmt in body {
            match stmt {
                HirStmt::Expr(expr) => match &expr.kind {
                    HirExprKind::MethodCall {
                        receiver, method, args, ..
                    } if method == "push"
                        && args.len() == 1
                        && Self::local_index_for_expr(receiver) == Some(array_local_index)
                        && !Self::expr_may_escape_array(&args[0], array_local_index) =>
                    {
                        append_count += 1;
                    }
                    _ if Self::expr_may_escape_array(expr, array_local_index) => return false,
                    _ => {}
                },
                HirStmt::Let {
                    local_index, value, ..
                } => {
                    if *local_index == index_local_index
                        || *local_index == capacity_local_index
                        || value
                            .as_ref()
                            .is_some_and(|expr| Self::expr_may_escape_array(expr, array_local_index))
                    {
                        return false;
                    }
                }
                HirStmt::Assign { target, value } => {
                    if Self::expr_assigns_array(target, array_local_index)
                        || Self::expr_may_escape_array(value, array_local_index)
                    {
                        return false;
                    }
                }
                HirStmt::Assert { condition, .. }
                | HirStmt::Assume { condition, .. }
                | HirStmt::Admit { condition, .. } => {
                    if Self::expr_may_escape_array(condition, array_local_index) {
                        return false;
                    }
                }
                HirStmt::Break
                | HirStmt::Continue
                | HirStmt::Return(_)
                | HirStmt::If { .. }
                | HirStmt::While { .. }
                | HirStmt::Loop { .. }
                | HirStmt::For { .. }
                | HirStmt::Defer { .. }
                | HirStmt::InlineAsm { .. } => return false,
                HirStmt::ProofHint { .. } | HirStmt::Calc { .. } => {}
            }
        }
        append_count == 1
    }

    fn dead_append_array_locals_for_body(body: &[HirStmt]) -> HashSet<usize> {
        let mut candidates = Vec::new();
        Self::collect_dead_append_candidates(body, &mut candidates);
        candidates
            .into_iter()
            .filter(|local_index| {
                let mut push_count = 0usize;
                Self::body_uses_array_only_for_ignored_appends(body, *local_index, &mut push_count) && push_count > 0
            })
            .collect()
    }

    fn implicit_tail_mentions_array(body: &[HirStmt], local_index: usize) -> bool {
        match body.last() {
            Some(HirStmt::Expr(expr)) => Self::expr_mentions_array(expr, local_index),
            Some(HirStmt::If { then_block, else_block, .. }) => {
                Self::implicit_tail_mentions_array(then_block, local_index)
                    || else_block.as_ref().is_some_and(|body| {
                        Self::implicit_tail_mentions_array(body, local_index)
                    })
            }
            _ => false,
        }
    }

    fn collect_dead_append_candidates(body: &[HirStmt], candidates: &mut Vec<usize>) {
        for stmt in body {
            match stmt {
                HirStmt::Let {
                    local_index,
                    value: Some(value),
                    ..
                } if Self::capacity_local_for_new_array_expr(value).is_some() => {
                    candidates.push(*local_index);
                }
                HirStmt::If {
                    then_block, else_block, ..
                } => {
                    Self::collect_dead_append_candidates(then_block, candidates);
                    if let Some(else_block) = else_block {
                        Self::collect_dead_append_candidates(else_block, candidates);
                    }
                }
                HirStmt::While { body, .. }
                | HirStmt::Loop { body, .. }
                | HirStmt::For { body, .. }
                | HirStmt::Defer { body } => {
                    Self::collect_dead_append_candidates(body, candidates);
                }
                _ => {}
            }
        }
    }

    fn body_uses_array_only_for_ignored_appends(
        body: &[HirStmt],
        array_local_index: usize,
        push_count: &mut usize,
    ) -> bool {
        body.iter()
            .all(|stmt| Self::stmt_uses_array_only_for_ignored_appends(stmt, array_local_index, push_count))
    }

    fn stmt_uses_array_only_for_ignored_appends(
        stmt: &HirStmt,
        array_local_index: usize,
        push_count: &mut usize,
    ) -> bool {
        match stmt {
            HirStmt::Let {
                local_index,
                value: Some(value),
                ..
            } if *local_index == array_local_index && Self::capacity_local_for_new_array_expr(value).is_some() => true,
            HirStmt::Expr(expr) => {
                if let HirExprKind::MethodCall {
                    receiver, method, args, ..
                } = &expr.kind
                {
                    if method == "push"
                        && args.len() == 1
                        && Self::local_index_for_expr(receiver) == Some(array_local_index)
                        && !Self::expr_mentions_array(&args[0], array_local_index)
                    {
                        *push_count += 1;
                        return true;
                    }
                }
                !Self::expr_mentions_array(expr, array_local_index)
            }
            HirStmt::Let { value, .. } => value
                .as_ref()
                .is_none_or(|expr| !Self::expr_mentions_array(expr, array_local_index)),
            HirStmt::Assign { target, value } => {
                !Self::expr_mentions_array(target, array_local_index)
                    && !Self::expr_mentions_array(value, array_local_index)
            }
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                !Self::expr_mentions_array(condition, array_local_index)
                    && Self::body_uses_array_only_for_ignored_appends(then_block, array_local_index, push_count)
                    && else_block.as_ref().is_none_or(|body| {
                        Self::body_uses_array_only_for_ignored_appends(body, array_local_index, push_count)
                    })
            }
            HirStmt::While { condition, body, .. } => {
                !Self::expr_mentions_array(condition, array_local_index)
                    && Self::body_uses_array_only_for_ignored_appends(body, array_local_index, push_count)
            }
            HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
                Self::body_uses_array_only_for_ignored_appends(body, array_local_index, push_count)
            }
            HirStmt::For { iterable, body, .. } => {
                !Self::expr_mentions_array(iterable, array_local_index)
                    && Self::body_uses_array_only_for_ignored_appends(body, array_local_index, push_count)
            }
            HirStmt::Return(Some(expr))
            | HirStmt::Assert { condition: expr, .. }
            | HirStmt::Assume { condition: expr, .. }
            | HirStmt::Admit { condition: expr, .. } => !Self::expr_mentions_array(expr, array_local_index),
            HirStmt::Return(None)
            | HirStmt::Break
            | HirStmt::Continue
            | HirStmt::ProofHint { .. }
            | HirStmt::Calc { .. }
            | HirStmt::InlineAsm { .. } => true,
        }
    }

    fn expr_mentions_array(expr: &HirExpr, array_local_index: usize) -> bool {
        match &expr.kind {
            HirExprKind::Local(idx) => *idx == array_local_index,
            HirExprKind::MethodCall { receiver, args, .. } => {
                Self::expr_mentions_array(receiver, array_local_index)
                    || args.iter().any(|arg| Self::expr_mentions_array(arg, array_local_index))
            }
            HirExprKind::Call { func, args } => {
                Self::expr_mentions_array(func, array_local_index)
                    || args.iter().any(|arg| Self::expr_mentions_array(arg, array_local_index))
            }
            HirExprKind::Binary { left, right, .. } => {
                Self::expr_mentions_array(left, array_local_index)
                    || Self::expr_mentions_array(right, array_local_index)
            }
            HirExprKind::Unary { operand, .. } => Self::expr_mentions_array(operand, array_local_index),
            HirExprKind::Index { receiver, index } => {
                Self::expr_mentions_array(receiver, array_local_index)
                    || Self::expr_mentions_array(index, array_local_index)
            }
            HirExprKind::Tuple(items) | HirExprKind::Array(items) | HirExprKind::VecLiteral(items) => items
                .iter()
                .any(|item| Self::expr_mentions_array(item, array_local_index)),
            _ => false,
        }
    }

    pub(super) fn is_unsigned_int_type(ty: TypeId) -> bool {
        matches!(ty, TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64)
    }

    /// Set the current file for coverage source locations
    pub fn with_file(mut self, file: String) -> Self {
        self.current_file = Some(file);
        self
    }

    /// Set refined types reference for emitting refinement checks (CTR-020)
    pub fn with_refined_types(
        mut self,
        refined_types: &'a std::collections::HashMap<String, crate::hir::HirRefinedType>,
    ) -> Self {
        self.refined_types = Some(refined_types);
        self
    }

    /// F1/S5 — if `ty` is a DECLARED VALUE TYPE with a known aggregate layout,
    /// emit an `AggregateCopy` of `src` and return the fresh register.
    /// Otherwise return `src` untouched.
    ///
    /// The gate is deliberately three-way and fails CLOSED:
    ///
    /// * the type must resolve to a NAME in the local type registry,
    /// * `type_value_kinds[name]` must be `Some(true)` — `Some(false)` (class,
    ///   actor) and `None` (builtin, imported-but-unlowered, synthesized) both
    ///   mean "do not copy",
    /// * the registry must give a concrete `HirType::Struct` field list, so a
    ///   byte size exists that is not a guess.
    ///
    /// Any of those failing leaves the existing aliasing behaviour in place.
    /// That keeps the change monotone: it can only move `struct` toward value
    /// semantics, and can never start copying an identity type.
    ///
    /// The gate itself is [`Self::copies_as_value_struct`], which the
    /// returned-struct release (`returned_struct_free`) also reads.
    pub(super) fn copy_if_value_type(&mut self, src: VReg, ty: TypeId) -> MirLowerResult<VReg> {
        if self.fresh_value_struct_regs.contains(&src) && !self.pending_struct_array_copies.contains_key(&src) {
            return Ok(src);
        }
        if !self.copies_as_value_struct(ty) {
            return Ok(src);
        }
        let Some(registry) = self.type_registry else {
            return Ok(src);
        };
        let Some(name) = registry.get_type_name(ty).map(str::to_owned) else {
            return Ok(src);
        };
        if self.type_value_kinds.get(&name) != Some(&true) {
            return Ok(src);
        }
        let Some(crate::hir::HirType::Struct { fields, .. }) = registry.get(ty) else {
            return Ok(src);
        };
        let byte_size = (fields.len() as u32) * 8;
        if byte_size == 0 {
            return Ok(src);
        }
        // F1/S5 deep-copy: statically resolve which field slots hold a nested
        // declared value type; those must be copied too, or `o2.inner.a = x`
        // writes through the shared inner block (2026-08-10 bug).
        let mut path = vec![name.clone()];
        let deep_fields = Self::struct_deep_fields(registry, &self.type_value_kinds, fields, &mut path);
        let dest = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::AggregateCopy {
                dest,
                src,
                byte_size,
                type_name: Some(name),
                // Resolved later by `qualify_native_struct_layouts` once the
                // whole-project vtable owner set is known.
                owner_has_vtable: None,
                deep_fields,
            });
            dest
        })?;
        self.fresh_value_struct_regs.insert(dest);
        // A planned stored value-struct place: its array fields too.
        if let Some((paths, _)) = self.pending_struct_array_copies.remove(&src) {
            self.copy_struct_array_fields(src, dest, ty, &paths)?;
        }
        Ok(dest)
    }

    /// Snapshot a returned value whose backing storage is still held outside
    /// this function (field, element, global, uncopied loop/local/capture).
    /// Covers value structs (including their array/dict fields), arrays (deep-
    /// copying nested containers and value-struct elements), dicts, and
    /// container/struct-bearing `Option`/`Result`/`Tuple` values, without ever
    /// copying raw `TypeId::ANY`.
    pub(super) fn copy_returned_value_if_needed(&mut self, src: VReg, ty: TypeId) -> MirLowerResult<VReg> {
        if self.copies_as_value_struct(ty) {
            let had_pending = self.pending_struct_array_copies.contains_key(&src);
            let dest = self.copy_if_value_type(src, ty)?;
            if !had_pending && dest != src {
                let paths = self.value_struct_array_paths(ty);
                if !paths.is_empty() {
                    self.copy_struct_array_fields(src, dest, ty, &paths)?;
                }
            }
            return Ok(dest);
        }
        let Some(registry) = self.type_registry else {
            return Ok(src);
        };
        if let Some(elem_ty) = registry.get_array_element(ty) {
            if self.is_array_copy_reg(src)? {
                return Ok(src);
            }
            if self.copies_as_value_struct(elem_ty)
                && !super::stored_array_copy::type_holds_mutable_container(registry, &self.type_value_kinds, elem_ty)
            {
                return self.copy_array_container_with_depth(src, ty, elem_ty, None);
            }
            return self.copy_container_value_with_depth(src, ty, None);
        }
        if matches!(registry.get(ty), Some(crate::hir::HirType::Dict { .. })) {
            if self.is_array_copy_reg(src)? {
                return Ok(src);
            }
            return self.copy_stored_array(src, ty);
        }
        if let Some(inner_ty) = super::stored_array_copy::optional_container_inner(registry, ty) {
            if self.copies_as_value_struct(inner_ty) {
                return self.copy_optional_container_with_depth(src, inner_ty, None);
            }
            if super::stored_array_copy::type_holds_mutable_container(registry, &self.type_value_kinds, inner_ty) {
                return self.copy_container_value_with_depth(src, ty, None);
            }
            return Ok(src);
        }
        match registry.get(ty).cloned() {
            Some(crate::hir::HirType::Enum { name, variants, .. })
                if name == "Result" || name.starts_with("Result<") =>
            {
                let has_container = variants.iter().any(|(v_name, payload)| {
                    matches!(v_name.as_str(), "Ok" | "Err")
                        && matches!(payload.as_deref(), Some([pty])
                            if super::stored_array_copy::type_holds_mutable_container(registry, &self.type_value_kinds, *pty))
                });
                if has_container {
                    return self.copy_container_value_with_depth(src, ty, None);
                }
                let has_value_struct = variants.iter().any(|(v_name, payload)| {
                    matches!(v_name.as_str(), "Ok" | "Err")
                        && matches!(payload.as_deref(), Some([pty]) if self.copies_as_value_struct(*pty))
                });
                if has_value_struct {
                    return self.copy_result_container_with_depth(src, &variants, None);
                }
            }
            Some(crate::hir::HirType::Tuple(elem_tys))
                if elem_tys.iter().any(|&t| {
                    super::stored_array_copy::type_holds_mutable_container(registry, &self.type_value_kinds, t)
                        || self.copies_as_value_struct(t)
                }) =>
            {
                return self.copy_container_value_with_depth(src, ty, None);
            }
            _ => {}
        }
        Ok(src)
    }

    pub(super) fn current_return_value_type(&self) -> Option<TypeId> {
        if let Some(frame) = self.lambda_frames.last() {
            return Some(frame.body_type);
        }
        self.state.try_current_func().ok().map(|f| f.return_type)
    }

    /// True when `expr` evaluates to a value-struct reference shared with an
    /// existing place, optional payload, or collection element (rather than a
    /// freshly constructed or freshly returned struct block).
    pub(super) fn hir_expr_yields_shared_struct(&self, expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Local(idx) => !self.fresh_wrapped_subject_locals.contains(idx),
            HirExprKind::Global(_) | HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } => true,
            HirExprKind::BuiltinCall { name, args }
                if matches!(
                    name.as_str(),
                    "rt_unwrap_or_self"
                        | "rt_unwrap_or_trap"
                        | "rt_unwrap_or_value"
                        | "rt_unwrap_or_else"
                        | "rt_enum_payload"
                ) =>
            {
                !matches!(
                    args.first().map(|a| &a.kind),
                    Some(HirExprKind::Local(idx)) if self.fresh_wrapped_subject_locals.contains(idx)
                )
            }
            HirExprKind::MethodCall { method, .. }
                if matches!(
                    method.as_str(),
                    "unwrap" | "unwrap_err" | "expect" | "unwrap_or" | "unwrap_or_else" | "first" | "last" | "get" | "at"
                ) =>
            {
                true
            }
            HirExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.hir_expr_yields_shared_struct(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|e| self.hir_expr_yields_shared_struct(e))
            }
            HirExprKind::LetIn { body, .. } => self.hir_expr_yields_shared_struct(body),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => stmts
                .last()
                .is_some_and(|stmt| matches!(stmt, HirStmt::Expr(e) if self.hir_expr_yields_shared_struct(e))),
            HirExprKind::ContractOld(inner) => self.hir_expr_yields_shared_struct(inner),
            _ => false,
        }
    }

    /// True when returning `expr` directly would hand out a value-struct block
    /// still held by an object field, collection, module global, outer scope, or
    /// uncopied binding (`seed_returned_struct_field_is_not_copied_2026-12-25`).
    pub(super) fn expr_is_still_held_at_return(&self, expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::FieldAccess { .. } | HirExprKind::Index { .. } | HirExprKind::Global(_) => true,
            HirExprKind::Local(idx) => {
                self.aliased_struct_params.contains(idx)
                    || self.uncopied_struct_params.contains(idx)
                    || self.uncopied_for_struct_locals.contains(idx)
                    || self.uncopied_for_array_locals.contains(idx)
                    || self.uncopied_shared_locals.contains(idx)
                    || self.uncopied_lambda_captures.contains(idx)
            }
            HirExprKind::Cast { expr: inner, .. } => self.expr_is_still_held_at_return(inner),
            HirExprKind::BuiltinCall { name, args }
                if matches!(
                    name.as_str(),
                    "rt_unwrap_or_self"
                        | "rt_unwrap_or_trap"
                        | "rt_unwrap_or_value"
                        | "rt_unwrap_or_else"
                        | "rt_enum_payload"
                ) =>
            {
                !matches!(
                    args.first().map(|a| &a.kind),
                    Some(HirExprKind::Local(idx)) if self.fresh_wrapped_subject_locals.contains(idx)
                )
            }
            HirExprKind::MethodCall { method, .. }
                if matches!(
                    method.as_str(),
                    "unwrap" | "unwrap_err" | "expect" | "unwrap_or" | "unwrap_or_else" | "first" | "last" | "get" | "at"
                ) =>
            {
                true
            }
            HirExprKind::ContractOld(inner) => self.expr_is_still_held_at_return(inner),
            _ => false,
        }
    }

    pub(super) fn expr_is_fresh_wrapped_call(&self, expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Call { func, args } => {
                if let HirExprKind::Global(name) = &func.kind {
                    if matches!(name.as_str(), "Some" | "Ok" | "Err")
                        || matches!(
                            Self::split_enum_qualified_name(name),
                            Some(("Option", "Some" | "some") | ("Result", "Ok" | "Err"))
                        )
                    {
                        return args.first().is_some_and(|a| !self.hir_expr_yields_shared_struct(a));
                    }
                }
                true
            }
            HirExprKind::MethodCall { method, .. } => !matches!(
                method.as_str(),
                "unwrap" | "unwrap_err" | "expect" | "unwrap_or" | "unwrap_or_else" | "first" | "last" | "get" | "at"
            ),
            _ => false,
        }
    }

    pub(super) fn collect_return_expr_leaves(expr: &HirExpr, out: &mut HashSet<usize>) {
        out.insert(expr as *const HirExpr as usize);
        match &expr.kind {
            HirExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                Self::collect_return_expr_leaves(then_branch, out);
                if let Some(else_expr) = else_branch {
                    Self::collect_return_expr_leaves(else_expr, out);
                }
            }
            HirExprKind::LetIn { body, .. } => Self::collect_return_expr_leaves(body, out),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                Self::collect_tail_stmt_return_leaves(stmts, out);
            }
            _ => {}
        }
    }

    pub(super) fn collect_tail_stmt_return_leaves(stmts: &[HirStmt], out: &mut HashSet<usize>) {
        let Some(last) = stmts.last() else {
            return;
        };
        match last {
            HirStmt::Expr(e) => Self::collect_return_expr_leaves(e, out),
            HirStmt::If {
                then_block,
                else_block,
                ..
            } => {
                Self::collect_tail_stmt_return_leaves(then_block, out);
                if let Some(eb) = else_block {
                    Self::collect_tail_stmt_return_leaves(eb, out);
                }
            }
            _ => {}
        }
    }

    pub(super) fn collect_explicit_return_leaves_in_stmts(stmts: &[HirStmt], out: &mut HashSet<usize>) {
        for stmt in stmts {
            match stmt {
                HirStmt::Return(Some(e)) => {
                    Self::collect_return_expr_leaves(e, out);
                    Self::collect_explicit_return_leaves_in_expr(e, out);
                }
                HirStmt::Let { value: Some(e), .. } | HirStmt::Expr(e) | HirStmt::Assert { condition: e, .. } => {
                    Self::collect_explicit_return_leaves_in_expr(e, out);
                }
                HirStmt::Assign { target, value } => {
                    Self::collect_explicit_return_leaves_in_expr(target, out);
                    Self::collect_explicit_return_leaves_in_expr(value, out);
                }
                HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } => {
                    Self::collect_explicit_return_leaves_in_expr(condition, out);
                    Self::collect_explicit_return_leaves_in_stmts(then_block, out);
                    if let Some(eb) = else_block {
                        Self::collect_explicit_return_leaves_in_stmts(eb, out);
                    }
                }
                HirStmt::While { condition, body, .. } => {
                    Self::collect_explicit_return_leaves_in_expr(condition, out);
                    Self::collect_explicit_return_leaves_in_stmts(body, out);
                }
                HirStmt::For { iterable, body, .. } => {
                    Self::collect_explicit_return_leaves_in_expr(iterable, out);
                    Self::collect_explicit_return_leaves_in_stmts(body, out);
                }
                HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
                    Self::collect_explicit_return_leaves_in_stmts(body, out);
                }
                _ => {}
            }
        }
    }

    pub(super) fn collect_explicit_return_leaves_in_expr(expr: &HirExpr, out: &mut HashSet<usize>) {
        match &expr.kind {
            // Do not cross into nested lambdas; `lower_lambda` collects each
            // lambda's own return leaves while lowering that lambda's body.
            HirExprKind::Lambda { .. } => {}
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                Self::collect_explicit_return_leaves_in_stmts(stmts, out);
            }
            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                Self::collect_explicit_return_leaves_in_expr(condition, out);
                Self::collect_explicit_return_leaves_in_expr(then_branch, out);
                if let Some(eb) = else_branch {
                    Self::collect_explicit_return_leaves_in_expr(eb, out);
                }
            }
            HirExprKind::LetIn { value, body, .. } => {
                Self::collect_explicit_return_leaves_in_expr(value, out);
                Self::collect_explicit_return_leaves_in_expr(body, out);
            }
            HirExprKind::Call { func, args } => {
                Self::collect_explicit_return_leaves_in_expr(func, out);
                for a in args {
                    Self::collect_explicit_return_leaves_in_expr(a, out);
                }
            }
            HirExprKind::MethodCall { receiver, args, .. } => {
                Self::collect_explicit_return_leaves_in_expr(receiver, out);
                for a in args {
                    Self::collect_explicit_return_leaves_in_expr(a, out);
                }
            }
            HirExprKind::BuiltinCall { args, .. }
            | HirExprKind::Array(args)
            | HirExprKind::Tuple(args) => {
                for a in args {
                    Self::collect_explicit_return_leaves_in_expr(a, out);
                }
            }
            HirExprKind::StructInit { fields, .. } => {
                for f in fields {
                    Self::collect_explicit_return_leaves_in_expr(f, out);
                }
            }
            HirExprKind::Dict(pairs) => {
                for (k, v) in pairs {
                    Self::collect_explicit_return_leaves_in_expr(k, out);
                    Self::collect_explicit_return_leaves_in_expr(v, out);
                }
            }
            HirExprKind::Binary { left, right, .. } => {
                Self::collect_explicit_return_leaves_in_expr(left, out);
                Self::collect_explicit_return_leaves_in_expr(right, out);
            }
            HirExprKind::Unary { operand, .. }
            | HirExprKind::Cast { expr: operand, .. }
            | HirExprKind::FieldAccess { receiver: operand, .. }
            | HirExprKind::ContractOld(operand) => {
                Self::collect_explicit_return_leaves_in_expr(operand, out);
            }
            HirExprKind::Index { receiver, index } | HirExprKind::ArrayRepeat { value: receiver, count: index } => {
                Self::collect_explicit_return_leaves_in_expr(receiver, out);
                Self::collect_explicit_return_leaves_in_expr(index, out);
            }
            _ => {}
        }
    }

    fn stmts_mention_local(stmts: &[HirStmt], target_local: usize) -> bool {
        stmts.iter().any(|s| Self::stmt_mentions_local(s, target_local))
    }

    fn plan_single_place_array_struct_copies(&self, func: &crate::hir::HirFunction) -> HashSet<usize> {
        let mut out = HashSet::new();
        self.scan_stmts_for_single_place_arrays(&func.body, &[], &HashSet::new(), &mut out);
        out
    }

    fn scan_stmts_for_single_place_arrays(
        &self,
        stmts: &[HirStmt],
        after_lists: &[&[HirStmt]],
        loop_declared: &HashSet<usize>,
        out: &mut HashSet<usize>,
    ) {
        let mut declared_here = loop_declared.clone();
        for (idx, stmt) in stmts.iter().enumerate() {
            let rest = &stmts[idx + 1..];
            let mut next_after = Vec::with_capacity(after_lists.len() + 1);
            if !rest.is_empty() {
                next_after.push(rest);
            }
            next_after.extend_from_slice(after_lists);
            match stmt {
                HirStmt::Let { local_index, value, .. } => {
                    if let Some(v) = value {
                        self.scan_expr_for_single_place_arrays(v, &[], &next_after, (!loop_declared.is_empty()).then_some(&declared_here), stmts, out);
                    }
                    declared_here.insert(*local_index);
                }
                HirStmt::Assign { target, value } => {
                    self.scan_expr_for_single_place_arrays(value, std::slice::from_ref(target), &next_after, (!loop_declared.is_empty()).then_some(&declared_here), stmts, out);
                    self.scan_expr_for_single_place_arrays(target, &[], &next_after, (!loop_declared.is_empty()).then_some(&declared_here), stmts, out);
                }
                HirStmt::Return(Some(v)) | HirStmt::Expr(v) | HirStmt::Assert { condition: v, .. } => {
                    self.scan_expr_for_single_place_arrays(v, &[], &next_after, (!loop_declared.is_empty()).then_some(&declared_here), stmts, out);
                }
                HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } => {
                    let mut cond_after = Vec::with_capacity(next_after.len() + 2);
                    cond_after.push(then_block.as_slice());
                    if let Some(eb) = else_block {
                        cond_after.push(eb.as_slice());
                    }
                    cond_after.extend_from_slice(&next_after);
                    self.scan_expr_for_single_place_arrays(condition, &[], &cond_after, (!loop_declared.is_empty()).then_some(&declared_here), stmts, out);
                    self.scan_stmts_for_single_place_arrays(then_block, &next_after, &declared_here, out);
                    if let Some(eb) = else_block {
                        self.scan_stmts_for_single_place_arrays(eb, &next_after, &declared_here, out);
                    }
                }
                HirStmt::While { condition, body, .. } => {
                    let mut loop_after = Vec::with_capacity(next_after.len() + 1);
                    loop_after.push(body.as_slice());
                    loop_after.extend_from_slice(&next_after);
                    let mut inner_decl = HashSet::new();
                    inner_decl.insert(usize::MAX); // non-empty marker that we are inside a loop
                    self.scan_expr_for_single_place_arrays(condition, &[], &loop_after, Some(&inner_decl), body, out);
                    self.scan_stmts_for_single_place_arrays(body, &loop_after, &inner_decl, out);
                }
                HirStmt::For { pattern_local, iterable, body, .. } => {
                    let mut iter_after = Vec::with_capacity(next_after.len() + 1);
                    iter_after.push(body.as_slice());
                    iter_after.extend_from_slice(&next_after);
                    self.scan_expr_for_single_place_arrays(iterable, &[], &iter_after, (!loop_declared.is_empty()).then_some(&declared_here), stmts, out);
                    let mut inner_decl = HashSet::new();
                    inner_decl.insert(usize::MAX);
                    if let Some(p) = *pattern_local {
                        inner_decl.insert(p);
                    }
                    self.scan_stmts_for_single_place_arrays(body, &iter_after, &inner_decl, out);
                }
                HirStmt::Loop { body, .. } => {
                    let mut loop_after = Vec::with_capacity(next_after.len() + 1);
                    loop_after.push(body.as_slice());
                    loop_after.extend_from_slice(&next_after);
                    let mut inner_decl = HashSet::new();
                    inner_decl.insert(usize::MAX);
                    self.scan_stmts_for_single_place_arrays(body, &loop_after, &inner_decl, out);
                }
                HirStmt::Defer { body } => {
                    self.scan_stmts_for_single_place_arrays(body, &next_after, &declared_here, out);
                }
                _ => {}
            }
        }
    }

    fn scan_expr_for_single_place_arrays(
        &self,
        expr: &HirExpr,
        after_exprs: &[HirExpr],
        after_lists: &[&[HirStmt]],
        loop_declared: Option<&HashSet<usize>>,
        enclosing_stmts: &[HirStmt],
        out: &mut HashSet<usize>,
    ) {
        match &expr.kind {
            HirExprKind::Call { func, args } => {
                if let HirExprKind::Global(callee) = &func.kind {
                    if super::stored_array_copy::is_pointer_identity_callee(callee)
                        || super::stored_array_copy::is_pointer_identity_carrier_ctor(callee)
                    {
                        return;
                    }
                }
                let mut f_after = Vec::with_capacity(args.len() + after_exprs.len());
                f_after.extend_from_slice(args);
                f_after.extend_from_slice(after_exprs);
                self.scan_expr_for_single_place_arrays(func, &f_after, after_lists, loop_declared, enclosing_stmts, out);
                for (i, arg) in args.iter().enumerate() {
                    let mut a_after = Vec::with_capacity(args.len() - i - 1 + after_exprs.len());
                    a_after.extend_from_slice(&args[i + 1..]);
                    a_after.extend_from_slice(after_exprs);
                    self.scan_expr_for_single_place_arrays(arg, &a_after, after_lists, loop_declared, enclosing_stmts, out);
                }
            }
            HirExprKind::MethodCall { receiver, method, args, .. } => {
                if super::stored_array_copy::is_pointer_identity_callee(method) {
                    return;
                }
                let mut r_after = Vec::with_capacity(args.len() + after_exprs.len());
                r_after.extend_from_slice(args);
                r_after.extend_from_slice(after_exprs);
                self.scan_expr_for_single_place_arrays(receiver, &r_after, after_lists, loop_declared, enclosing_stmts, out);
                for (i, arg) in args.iter().enumerate() {
                    let mut a_after = Vec::with_capacity(args.len() - i - 1 + after_exprs.len());
                    a_after.extend_from_slice(&args[i + 1..]);
                    a_after.extend_from_slice(after_exprs);
                    self.scan_expr_for_single_place_arrays(arg, &a_after, after_lists, loop_declared, enclosing_stmts, out);
                }
            }
            HirExprKind::Array(elements) => {
                for (i, elem) in elements.iter().enumerate() {
                    let mut e_after = Vec::with_capacity(elements.len() - i - 1 + after_exprs.len());
                    e_after.extend_from_slice(&elements[i + 1..]);
                    e_after.extend_from_slice(after_exprs);
                    self.scan_expr_for_single_place_arrays(elem, &e_after, after_lists, loop_declared, enclosing_stmts, out);
                    if !self.copies_as_value_struct(elem.ty)
                        || !self.hir_expr_yields_shared_struct(elem)
                        || super::returned_struct_free::array_literal_dup_place(elements, i)
                    {
                        continue;
                    }
                    if self.single_array_place_needs_copy(elem, &e_after, after_lists, loop_declared, enclosing_stmts) {
                        out.insert(elem as *const HirExpr as usize);
                    }
                }
            }
            HirExprKind::Tuple(items) | HirExprKind::BuiltinCall { args: items, .. } | HirExprKind::StructInit { fields: items, .. } => {
                for (i, item) in items.iter().enumerate() {
                    let mut i_after = Vec::with_capacity(items.len() - i - 1 + after_exprs.len());
                    i_after.extend_from_slice(&items[i + 1..]);
                    i_after.extend_from_slice(after_exprs);
                    self.scan_expr_for_single_place_arrays(item, &i_after, after_lists, loop_declared, enclosing_stmts, out);
                }
            }
            HirExprKind::Dict(pairs) => {
                for (k, v) in pairs {
                    self.scan_expr_for_single_place_arrays(k, after_exprs, after_lists, loop_declared, enclosing_stmts, out);
                    self.scan_expr_for_single_place_arrays(v, after_exprs, after_lists, loop_declared, enclosing_stmts, out);
                }
            }
            HirExprKind::Binary { left, right, .. }
            | HirExprKind::Index { receiver: left, index: right }
            | HirExprKind::ArrayRepeat { value: left, count: right } => {
                let mut l_after = Vec::with_capacity(1 + after_exprs.len());
                l_after.push((**right).clone());
                l_after.extend_from_slice(after_exprs);
                self.scan_expr_for_single_place_arrays(left, &l_after, after_lists, loop_declared, enclosing_stmts, out);
                self.scan_expr_for_single_place_arrays(right, after_exprs, after_lists, loop_declared, enclosing_stmts, out);
            }
            HirExprKind::Unary { operand, .. }
            | HirExprKind::Cast { expr: operand, .. }
            | HirExprKind::FieldAccess { receiver: operand, .. }
            | HirExprKind::ContractOld(operand) => {
                self.scan_expr_for_single_place_arrays(operand, after_exprs, after_lists, loop_declared, enclosing_stmts, out);
            }
            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.scan_expr_for_single_place_arrays(condition, after_exprs, after_lists, loop_declared, enclosing_stmts, out);
                self.scan_expr_for_single_place_arrays(then_branch, after_exprs, after_lists, loop_declared, enclosing_stmts, out);
                if let Some(eb) = else_branch {
                    self.scan_expr_for_single_place_arrays(eb, after_exprs, after_lists, loop_declared, enclosing_stmts, out);
                }
            }
            HirExprKind::LetIn { value, body, .. } => {
                let mut v_after = Vec::with_capacity(1 + after_exprs.len());
                v_after.push((**body).clone());
                v_after.extend_from_slice(after_exprs);
                self.scan_expr_for_single_place_arrays(value, &v_after, after_lists, loop_declared, enclosing_stmts, out);
                self.scan_expr_for_single_place_arrays(body, after_exprs, after_lists, loop_declared, enclosing_stmts, out);
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.scan_stmts_for_single_place_arrays(stmts, after_lists, &loop_declared.cloned().unwrap_or_default(), out);
            }
            HirExprKind::Lambda { body, .. } => {
                self.scan_expr_for_single_place_arrays(body, &[], &[], None, &[], out);
            }
            _ => {}
        }
    }

    fn single_array_place_needs_copy(
        &self,
        elem: &HirExpr,
        after_exprs: &[HirExpr],
        after_lists: &[&[HirStmt]],
        loop_declared: Option<&HashSet<usize>>,
        enclosing_stmts: &[HirStmt],
    ) -> bool {
        let mut cur = elem;
        while let HirExprKind::FieldAccess { receiver, .. } = &cur.kind {
            cur = receiver;
        }
        let HirExprKind::Local(root_local) = &cur.kind else {
            // Global, Index (`[xs[0]]`), optional unwrap (`[opt!]`), etc. share
            // storage that outlives this array literal expression.
            return true;
        };
        let root_ty = self
            .current_func_local_types
            .get(*root_local)
            .copied()
            .unwrap_or(cur.ty);
        if !self.copies_as_value_struct(root_ty) {
            // `root_local` is a reference class (`[self.d]`, `[b.d]`) or erased
            // container whose storage is shared with the caller.
            return true;
        }
        if self.aliased_struct_params.contains(root_local)
            || self.array_move_sites.captured_locals.contains(root_local)
        {
            return true;
        }
        if let Some(decls) = loop_declared {
            if !decls.contains(root_local) && Self::stmts_mention_local(enclosing_stmts, *root_local) {
                return true;
            }
        }
        after_exprs.iter().any(|e| Self::expr_mentions_local(e, *root_local))
            || after_lists.iter().any(|list| Self::stmts_mention_local(list, *root_local))
    }

    /// Field slots of struct `ty` that `copy_if_value_type` deep-copies into
    /// a block of their own (the `AggregateCopy::deep_fields` word indices),
    /// with each field's type and, below it, the slots of that block the
    /// same copy deep-copies (`AggregateFieldCopy::nested`).
    pub(super) fn entry_copy_deep_value_fields(&self, ty: TypeId) -> Vec<super::returned_struct_free::InnerFree> {
        let Some(registry) = self.type_registry else {
            return Vec::new();
        };
        let Some(name) = registry.get_type_name(ty).map(str::to_owned) else {
            return Vec::new();
        };
        let Some(crate::hir::HirType::Struct { fields, .. }) = registry.get(ty) else {
            return Vec::new();
        };
        let mut path = vec![name];
        let deep = Self::struct_deep_fields(registry, &self.type_value_kinds, fields, &mut path);
        fn tree(
            registry: &crate::hir::TypeRegistry,
            fields: &[(String, TypeId)],
            deep: &[crate::mir::AggregateFieldCopy],
        ) -> Vec<super::returned_struct_free::InnerFree> {
            deep.iter()
                .filter_map(|d| {
                    let (_, fty) = fields.get(d.word_index as usize)?;
                    let nested = match registry.get(*fty) {
                        Some(crate::hir::HirType::Struct { fields: sub, .. }) => tree(registry, sub, &d.nested),
                        _ => Vec::new(),
                    };
                    Some(super::returned_struct_free::InnerFree {
                        index: d.word_index as usize,
                        ty: *fty,
                        nested,
                    })
                })
                .collect()
        }
        tree(registry, fields, &deep)
    }

    /// True when two distinct bindings of `ty` can alias the same mutable heap
    /// instance (a class, extern class, dict, pointer, `Any`, or `Unknown`).
    pub(super) fn is_shareable_ref_type(&self, ty: TypeId) -> bool {
        if ty == TypeId::ANY || !ty.is_known() {
            return true;
        }
        let Some(registry) = self.type_registry else {
            return true;
        };
        match registry.get(ty) {
            Some(crate::hir::HirType::Struct { name, .. }) => self.type_value_kinds.get(name) != Some(&true),
            Some(crate::hir::HirType::ExternClass { .. })
            | Some(crate::hir::HirType::Pointer { .. })
            | Some(crate::hir::HirType::Dict { .. })
            | Some(crate::hir::HirType::Any)
            | Some(crate::hir::HirType::Unknown)
            | None => true,
            _ => false,
        }
    }

    /// True when any mutable module global's type is or can transitively reach
    /// `target`.
    pub(super) fn global_may_reach_type(&self, target: TypeId) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        self.global_types.iter().any(|(name, t)| {
            let candidate = !self.hir_functions_by_name.contains_key(name)
                && !self.extern_fn_name_set.contains(name)
                && !self.imported_function_names.contains(name)
                && !self.function_param_types.contains_key(name)
                && registry.get_type_name(*t) != Some(name)
                && registry.lookup(name).is_none()
                && !name.contains('.')
                && !self.const_primitive_globals.contains(name);
            candidate && (*t == target || self.type_reaches(*t, target))
        })
    }

    /// True when `ty` is a builtin container whose read-only query methods
    /// cannot mutate user structs or fields.
    pub(super) fn is_builtin_container(&self, ty: TypeId) -> bool {
        self.type_registry.is_some_and(|registry| {
            matches!(
                registry.get(ty),
                Some(
                    crate::hir::HirType::Array { .. }
                        | crate::hir::HirType::Dict { .. }
                        | crate::hir::HirType::String
                )
            )
        })
    }

    /// True when values of type `ty` can transitively hold a value of type `target`.
    /// Memoized per type registry in `stored_array_reach_memo`.
    /// Conservative on `TypeId::ANY`, unknown types, and `Mixin`/`Promise` containers.
    pub(super) fn type_reaches(&self, ty: TypeId, target: TypeId) -> bool {
        if ty == TypeId::ANY || target == TypeId::ANY || !ty.is_known() || !target.is_known() {
            return true;
        }
        let Some(registry) = self.type_registry else {
            return true;
        };
        if let Some(hit) = self.stored_array_reach_memo.borrow().get(&(ty, target)) {
            return *hit;
        }
        let mut seen = HashSet::new();
        let mut stack = vec![ty];
        let mut hit = false;
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if t == TypeId::ANY || !t.is_known() {
                hit = true;
                break;
            }
            let inner: Vec<TypeId> = match registry.get(t) {
                Some(crate::hir::HirType::Struct {
                    name,
                    fields,
                    is_generic_template,
                    type_bindings,
                    ..
                }) => {
                    if *is_generic_template
                        || self.trait_infos.is_some_and(|ti| ti.contains_key(name.as_str()))
                    {
                        hit = true;
                        break;
                    }
                    let mut out: Vec<TypeId> = fields.iter().map(|(_, f)| *f).collect();
                    out.extend(type_bindings.values().copied());
                    out
                }
                Some(crate::hir::HirType::Enum {
                    variants,
                    is_generic_template,
                    type_bindings,
                    ..
                }) => {
                    if *is_generic_template {
                        hit = true;
                        break;
                    }
                    let mut out: Vec<TypeId> = variants
                        .iter()
                        .flat_map(|(_, v)| v.iter().flatten().copied())
                        .collect();
                    out.extend(type_bindings.values().copied());
                    out
                }
                Some(crate::hir::HirType::Array { element, .. }) => vec![*element],
                Some(crate::hir::HirType::Dict { key, value }) => vec![*key, *value],
                Some(crate::hir::HirType::Tuple(items)) | Some(crate::hir::HirType::Union { variants: items }) => {
                    items.clone()
                }
                Some(crate::hir::HirType::LabeledTuple(items)) => items.iter().map(|(_, t)| *t).collect(),
                Some(crate::hir::HirType::Pointer { inner, .. })
                | Some(crate::hir::HirType::Promise { inner }) => vec![*inner],
                Some(
                    crate::hir::HirType::Function { .. }
                    | crate::hir::HirType::Mixin { .. }
                    | crate::hir::HirType::ExternClass { .. }
                    | crate::hir::HirType::Any
                    | crate::hir::HirType::Unknown,
                )
                | None => {
                    hit = true;
                    break;
                }
                _ => Vec::new(),
            };
            if inner.contains(&target) {
                hit = true;
                break;
            }
            stack.extend(inner);
        }
        self.stored_array_reach_memo.borrow_mut().insert((ty, target), hit);
        hit
    }

    /// True when values of type `ty` could hold or dynamically produce a handle
    /// to class `target` (conservatively true for `target` itself, same-name
    /// generic instantiations, trait/interface types in `trait_infos`, closures
    /// `HirType::Function`, `Mixin`, `ExternClass`, raw `Pointer`, `Any`,
    /// `Unknown`, generic templates, or any container transitively reaching one).
    pub(super) fn type_may_alias_class(&self, ty: TypeId, target: TypeId) -> bool {
        if ty == target || ty == TypeId::ANY || target == TypeId::ANY || !ty.is_known() || !target.is_known() {
            return true;
        }
        let Some(registry) = self.type_registry else {
            return true;
        };
        let target_name = match registry.get(target) {
            Some(crate::hir::HirType::Struct { name, .. }) => Some(name.as_str()),
            _ => None,
        };
        let mut seen = HashSet::new();
        let mut stack = vec![ty];
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if t == target || t == TypeId::ANY || !t.is_known() {
                return true;
            }
            match registry.get(t) {
                Some(crate::hir::HirType::Void)
                | Some(crate::hir::HirType::Bool)
                | Some(crate::hir::HirType::Char)
                | Some(crate::hir::HirType::Int { .. })
                | Some(crate::hir::HirType::Float { .. })
                | Some(crate::hir::HirType::String)
                | Some(crate::hir::HirType::Nil)
                | Some(crate::hir::HirType::Simd { .. })
                | Some(crate::hir::HirType::UnitType { .. })
                | Some(crate::hir::HirType::Bitfield { .. }) => {}
                Some(crate::hir::HirType::Struct {
                    name,
                    fields,
                    is_generic_template,
                    type_bindings,
                    ..
                }) => {
                    let is_trait_or_opaque = self
                        .trait_infos
                        .map_or(fields.is_empty(), |ti| ti.contains_key(name.as_str()));
                    if *is_generic_template
                        || is_trait_or_opaque
                        || target_name.is_some_and(|tn| tn == name.as_str())
                    {
                        return true;
                    }
                    for (_, f) in fields {
                        stack.push(*f);
                    }
                    stack.extend(type_bindings.values().copied());
                }
                Some(crate::hir::HirType::Enum {
                    variants,
                    is_generic_template,
                    type_bindings,
                    ..
                }) => {
                    if *is_generic_template {
                        return true;
                    }
                    for (_, payload) in variants {
                        if let Some(tys) = payload {
                            stack.extend(tys.iter().copied());
                        }
                    }
                    stack.extend(type_bindings.values().copied());
                }
                Some(crate::hir::HirType::Array { element, .. }) => stack.push(*element),
                Some(crate::hir::HirType::Dict { key, value }) => {
                    stack.push(*key);
                    stack.push(*value);
                }
                Some(crate::hir::HirType::Tuple(items)) | Some(crate::hir::HirType::Union { variants: items }) => {
                    stack.extend(items.iter().copied());
                }
                Some(crate::hir::HirType::LabeledTuple(items)) => {
                    for (_, f) in items {
                        stack.push(*f);
                    }
                }
                Some(crate::hir::HirType::Promise { inner }) => stack.push(*inner),
                Some(crate::hir::HirType::Function { .. })
                | Some(crate::hir::HirType::Mixin { .. })
                | Some(crate::hir::HirType::ExternClass { .. })
                | Some(crate::hir::HirType::Pointer { .. })
                | Some(crate::hir::HirType::Any)
                | Some(crate::hir::HirType::Unknown)
                | None => return true,
            }
        }
        false
    }

    /// True when mutating through a `mut` parameter (or local) of type `mut_ty`
    /// could observe or alter any heap storage reachable from a value-struct
    /// parameter of type `struct_ty`.
    ///
    /// Pure scalars, `text`, `void`, and `nil` carry no mutable heap storage
    /// (in Simple, `mut` scalar write-backs occur in the caller after return).
    /// For composite types, collects every transitively reachable mutable
    /// storage identity (`Struct`/`Class` by nominal name, `Array` by element
    /// type ignoring fixed size, `Dict` by `(key, value)`), treating `Any`,
    /// `Unknown`, raw non-optional `Pointer`, `ExternClass`, `Promise`, `Mixin`,
    /// and unregistered types conservatively as aliasing anything.
    /// Bug: seed_value_struct_param_copied_when_sibling_param_is_mut_2026-12-23
    pub(super) fn mut_param_may_reach_struct_storage(&self, mut_ty: TypeId, struct_ty: TypeId) -> bool {
        #[derive(Hash, PartialEq, Eq)]
        enum StorageKey {
            StructName(String),
            ArrayElem(TypeId),
            Dict(TypeId, TypeId),
        }

        let is_immutable_leaf = |t: TypeId| {
            Self::is_pure_primitive_scalar(t) || matches!(t, TypeId::STRING | TypeId::VOID | TypeId::NIL)
        };
        if is_immutable_leaf(mut_ty) {
            return false;
        }
        if mut_ty == TypeId::ANY || struct_ty == TypeId::ANY || !mut_ty.is_known() || !struct_ty.is_known() {
            return true;
        }
        if mut_ty == struct_ty {
            return true;
        }
        let Some(registry) = self.type_registry else {
            return true;
        };

        let collect = |root: TypeId| -> Option<HashSet<StorageKey>> {
            let mut keys = HashSet::new();
            let mut seen = HashSet::new();
            let mut stack = vec![root];
            while let Some(t) = stack.pop() {
                if !seen.insert(t) || is_immutable_leaf(t) {
                    continue;
                }
                if t == TypeId::ANY || !t.is_known() {
                    return None;
                }
                // `T?` is lowered as a shared `HirType::Pointer` registered in
                // `optional_inner`; traverse its payload rather than treating
                // optional fields as opaque raw pointers.
                if let Some(inner) = registry.optional_inner(t) {
                    stack.push(inner);
                    continue;
                }
                match registry.get(t) {
                    Some(crate::hir::HirType::Struct { name, fields, .. }) => {
                        keys.insert(StorageKey::StructName(name.clone()));
                        for (_, fty) in fields {
                            stack.push(*fty);
                        }
                    }
                    Some(crate::hir::HirType::Array { element, .. }) => {
                        keys.insert(StorageKey::ArrayElem(*element));
                        stack.push(*element);
                    }
                    Some(crate::hir::HirType::Dict { key, value }) => {
                        keys.insert(StorageKey::Dict(*key, *value));
                        stack.push(*key);
                        stack.push(*value);
                    }
                    Some(crate::hir::HirType::Enum { variants, .. }) => {
                        for (_, payload) in variants {
                            if let Some(fields) = payload {
                                stack.extend(fields.iter().copied());
                            }
                        }
                    }
                    Some(crate::hir::HirType::Tuple(items)) | Some(crate::hir::HirType::Union { variants: items }) => {
                        stack.extend(items.iter().copied());
                    }
                    Some(crate::hir::HirType::LabeledTuple(items)) => {
                        stack.extend(items.iter().map(|(_, ty)| *ty));
                    }
                    Some(crate::hir::HirType::UnitType { repr, .. }) => {
                        stack.push(*repr);
                    }
                    Some(crate::hir::HirType::Function { .. }) => {}
                    Some(
                        crate::hir::HirType::Int { .. }
                        | crate::hir::HirType::Float { .. }
                        | crate::hir::HirType::Bool
                        | crate::hir::HirType::Char
                        | crate::hir::HirType::String
                        | crate::hir::HirType::Void
                        | crate::hir::HirType::Nil,
                    ) => {}
                    Some(
                        crate::hir::HirType::Pointer { .. }
                        | crate::hir::HirType::ExternClass { .. }
                        | crate::hir::HirType::Promise { .. }
                        | crate::hir::HirType::Mixin { .. }
                        | crate::hir::HirType::Any
                        | crate::hir::HirType::Unknown
                        | _,
                    )
                    | None => return None,
                }
            }
            Some(keys)
        };

        let Some(mut_keys) = collect(mut_ty) else {
            return true;
        };
        if mut_keys.is_empty() {
            return false;
        }
        let Some(struct_keys) = collect(struct_ty) else {
            return true;
        };
        mut_keys.iter().any(|k| struct_keys.contains(k))
    }

    /// `true` when `copy_if_value_type` copies a value of type `ty`: a
    /// declared `struct` with a concrete, non-empty field list.
    pub(super) fn copies_as_value_struct(&self, ty: TypeId) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        let Some(name) = registry.get_type_name(ty) else {
            return false;
        };
        self.type_value_kinds.get(name) == Some(&true)
            && matches!(registry.get(ty), Some(crate::hir::HirType::Struct { fields, .. }) if !fields.is_empty())
    }

    /// `true` unless `ty` is known NOT to copy as a value struct: a value
    /// struct ([`Self::copies_as_value_struct`]), `ANY` (which is also what an
    /// erased generic parameter lowers to), an unknown or unregistered id, or a
    /// struct whose declaration kind was never recorded. Conservative gate for
    /// keeping a copy that protects a possible value-struct receiver.
    pub(super) fn may_copy_as_value_struct(&self, ty: TypeId) -> bool {
        if self.copies_as_value_struct(ty) || ty == TypeId::ANY || !ty.is_known() {
            return true;
        }
        let Some(registry) = self.type_registry else {
            return true;
        };
        match registry.get(ty) {
            None | Some(crate::hir::HirType::Any) | Some(crate::hir::HirType::Unknown) => true,
            Some(crate::hir::HirType::Struct { name, .. }) => !self.type_value_kinds.contains_key(name),
            Some(_) => false,
        }
    }

    /// `ty` is an array of structs: its element type, and whether that struct is
    /// a value struct ([`Self::copies_as_value_struct`]), so a literal snapshots
    /// the places it reads and owns every element. `None` for any other array
    /// (scalars, text, ANY, generic templates).
    pub(super) fn struct_array_elem(&self, ty: TypeId) -> Option<(TypeId, bool)> {
        let registry = self.type_registry?;
        let Some(crate::hir::HirType::Array { element, .. }) = registry.get(ty) else {
            return None;
        };
        matches!(registry.get(*element), Some(crate::hir::HirType::Struct { is_generic_template: false, .. }))
            .then(|| (*element, self.copies_as_value_struct(*element)))
    }

    /// `ty` is an array of structs ([`Self::struct_array_elem`]) or of ints, floats
    /// and bools: nothing inside a primitive element needs freeing, so the flag is
    /// `false` (buffer only). Arrays of text, arrays or ANY are not releasable.
    pub(super) fn release_array_elem(&self, ty: TypeId) -> Option<(TypeId, bool)> {
        if let Some(info) = self.struct_array_elem(ty) {
            return Some(info);
        }
        let registry = self.type_registry?;
        let Some(crate::hir::HirType::Array { element, .. }) = registry.get(ty) else {
            return None;
        };
        super::returned_struct_free::release_primitive_elem(*element).then_some((*element, false))
    }

    /// `ty` is the builtin `Result<S, E>` / `Option<S>` (by name, with its
    /// variants materialized) whose `Ok` / `Some` payload `S` is a value
    /// struct ([`Self::copies_as_value_struct`]).
    pub(super) fn same_wrapped_type(&self, a: TypeId, b: TypeId) -> bool {
        if a == b {
            return true;
        }
        let Some(registry) = self.type_registry else {
            return false;
        };
        match (registry.get(a), registry.get(b)) {
            (
                Some(crate::hir::HirType::Enum {
                    name: na,
                    variants: va,
                    ..
                }),
                Some(crate::hir::HirType::Enum {
                    name: nb,
                    variants: vb,
                    ..
                }),
            ) => na == nb && (na == "Option" || na == "Result") && va == vb,
            _ => false,
        }
    }

    pub(super) fn is_unparameterized_builtin_wrapper(&self, ty: TypeId, expected_name: &str) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        let Some(crate::hir::HirType::Enum {
            name,
            variants,
            generic_params,
            is_generic_template,
            type_bindings,
        }) = registry.get(ty)
        else {
            return false;
        };
        if name != expected_name || self.wrapped_value_struct(ty).is_some() {
            return false;
        }
        if *is_generic_template || (!generic_params.is_empty() && type_bindings.is_empty()) {
            return true;
        }
        let has_any_payload = |variant_name: &str| {
            variants
                .iter()
                .find(|(v, _)| v == variant_name)
                .and_then(|(_, payload)| payload.as_ref())
                .is_some_and(|fields| fields.len() == 1 && fields[0] == TypeId::ANY)
        };
        match expected_name {
            "Option" => has_any_payload("Some") || type_bindings.get("T") == Some(&TypeId::ANY),
            "Result" => {
                (has_any_payload("Ok") && has_any_payload("Err"))
                    || (type_bindings.get("T") == Some(&TypeId::ANY)
                        && type_bindings.get("E") == Some(&TypeId::ANY))
            }
            _ => false,
        }
    }

    pub(super) fn wrapped_expr_type_ok(&self, slot_ty: TypeId, is_option: bool, expr_ty: TypeId) -> bool {
        let expected_name = if is_option { "Option" } else { "Result" };
        expr_ty == TypeId::ANY
            || self.same_wrapped_type(slot_ty, expr_ty)
            || self.is_unparameterized_builtin_wrapper(expr_ty, expected_name)
    }

    pub(super) fn wrapped_proof_matches_slot(
        &self,
        proof: WrappedConfirmProof,
        slot_ty: TypeId,
        allow_none: bool,
    ) -> bool {
        if let Some(shape) = self.wrapped_value_struct(slot_ty) {
            return match proof {
                WrappedConfirmProof::Concrete(t) => self.same_wrapped_type(slot_ty, t),
                WrappedConfirmProof::PolymorphicOption(payload) => shape.is_option && shape.payload == payload,
                WrappedConfirmProof::PolymorphicNone => shape.is_option,
                WrappedConfirmProof::PolymorphicResult {
                    payload,
                    requires_err_gated,
                } => !shape.is_option && shape.payload == payload && (!requires_err_gated || shape.err_gated),
                WrappedConfirmProof::PolymorphicResultErr { scalar_err } => {
                    !shape.is_option && (shape.err_gated || scalar_err)
                }
                WrappedConfirmProof::PolymorphicPanic => true,
            };
        }
        if !allow_none {
            return false;
        }
        if slot_ty == TypeId::ANY {
            return true;
        }
        if slot_ty == TypeId::NIL {
            return matches!(
                proof,
                WrappedConfirmProof::PolymorphicNone | WrappedConfirmProof::PolymorphicPanic
            );
        }
        if self.is_unparameterized_builtin_wrapper(slot_ty, "Option") {
            return match proof {
                WrappedConfirmProof::Concrete(t) => self.wrapped_value_struct(t).is_some_and(|s| s.is_option),
                WrappedConfirmProof::PolymorphicOption(_)
                | WrappedConfirmProof::PolymorphicNone
                | WrappedConfirmProof::PolymorphicPanic => true,
                _ => false,
            };
        }
        if self.is_unparameterized_builtin_wrapper(slot_ty, "Result") {
            return match proof {
                WrappedConfirmProof::Concrete(t) => self.wrapped_value_struct(t).is_some_and(|s| !s.is_option),
                WrappedConfirmProof::PolymorphicResult { .. }
                | WrappedConfirmProof::PolymorphicResultErr { .. }
                | WrappedConfirmProof::PolymorphicPanic => true,
                _ => false,
            };
        }
        false
    }

    pub(super) fn merge_wrapped_confirm_proof(
        &self,
        a: WrappedConfirmProof,
        b: WrappedConfirmProof,
    ) -> Option<WrappedConfirmProof> {
        match (a, b) {
            (p, WrappedConfirmProof::PolymorphicPanic) | (WrappedConfirmProof::PolymorphicPanic, p) => Some(p),
            (WrappedConfirmProof::Concrete(t1), WrappedConfirmProof::Concrete(t2)) => {
                self.same_wrapped_type(t1, t2).then_some(WrappedConfirmProof::Concrete(t1))
            }
            (WrappedConfirmProof::Concrete(t), other) | (other, WrappedConfirmProof::Concrete(t)) => self
                .wrapped_proof_matches_slot(other, t, true)
                .then_some(WrappedConfirmProof::Concrete(t)),
            (WrappedConfirmProof::PolymorphicOption(p1), WrappedConfirmProof::PolymorphicOption(p2)) => {
                (p1 == p2).then_some(WrappedConfirmProof::PolymorphicOption(p1))
            }
            (WrappedConfirmProof::PolymorphicOption(p), WrappedConfirmProof::PolymorphicNone)
            | (WrappedConfirmProof::PolymorphicNone, WrappedConfirmProof::PolymorphicOption(p)) => {
                Some(WrappedConfirmProof::PolymorphicOption(p))
            }
            (WrappedConfirmProof::PolymorphicNone, WrappedConfirmProof::PolymorphicNone) => {
                Some(WrappedConfirmProof::PolymorphicNone)
            }
            (
                WrappedConfirmProof::PolymorphicResult {
                    payload: p1,
                    requires_err_gated: r1,
                },
                WrappedConfirmProof::PolymorphicResult {
                    payload: p2,
                    requires_err_gated: r2,
                },
            ) => (p1 == p2).then_some(WrappedConfirmProof::PolymorphicResult {
                payload: p1,
                requires_err_gated: r1 || r2,
            }),
            (
                WrappedConfirmProof::PolymorphicResult {
                    payload,
                    requires_err_gated,
                },
                WrappedConfirmProof::PolymorphicResultErr { scalar_err },
            )
            | (
                WrappedConfirmProof::PolymorphicResultErr { scalar_err },
                WrappedConfirmProof::PolymorphicResult {
                    payload,
                    requires_err_gated,
                },
            ) => Some(WrappedConfirmProof::PolymorphicResult {
                payload,
                requires_err_gated: requires_err_gated || !scalar_err,
            }),
            (
                WrappedConfirmProof::PolymorphicResultErr { scalar_err: s1 },
                WrappedConfirmProof::PolymorphicResultErr { scalar_err: s2 },
            ) => Some(WrappedConfirmProof::PolymorphicResultErr { scalar_err: s1 && s2 }),
            _ => None,
        }
    }

    pub(super) fn scalar_option_payload(&self, ty: TypeId) -> Option<TypeId> {
        let registry = self.type_registry?;
        if let Some(inner) = registry.optional_inner(ty) {
            return super::returned_struct_free::is_direct_scalar_option_payload(inner).then_some(inner);
        }
        if registry.get_type_name(ty)? != "Option" {
            return None;
        }
        let Some(crate::hir::HirType::Enum { variants, .. }) = registry.get(ty) else {
            return None;
        };
        variants
            .iter()
            .find(|(name, _)| name == "Some")
            .and_then(|(_, payload)| payload.as_ref())
            .filter(|fields| fields.len() == 1)
            .map(|fields| fields[0])
            .filter(|&p| super::returned_struct_free::is_direct_scalar_option_payload(p))
    }

    pub(super) fn same_scalar_option_slot_type(&self, slot_ty: TypeId, expr_ty: TypeId) -> bool {
        if slot_ty == TypeId::ANY {
            return expr_ty == TypeId::ANY
                || expr_ty == TypeId::NIL
                || self.scalar_option_payload(expr_ty).is_some();
        }
        let Some(slot_payload) = self.scalar_option_payload(slot_ty) else {
            return false;
        };
        if expr_ty == TypeId::ANY || expr_ty == TypeId::NIL {
            return true;
        }
        self.same_wrapped_type(slot_ty, expr_ty)
            || self.scalar_option_payload(expr_ty) == Some(slot_payload)
    }

    pub(super) fn wrapped_value_struct(&self, ty: TypeId) -> Option<super::returned_struct_free::WrappedStruct> {
        if self.variant_tests_shadowed || self.option_payload_helpers_shadowed {
            return None;
        }
        let registry = self.type_registry?;
        let is_option = match registry.get_type_name(ty)? {
            "Result" => false,
            "Option" => true,
            _ => return None,
        };
        let Some(crate::hir::HirType::Enum { variants, .. }) = registry.get(ty) else {
            return None;
        };
        let wanted = if is_option { "Some" } else { "Ok" };
        let payload = variants
            .iter()
            .find(|(name, _)| name == wanted)
            .and_then(|(_, payload)| payload.as_ref())
            .filter(|fields| fields.len() == 1)
            .map(|fields| fields[0])?;
        // The declared `Err` payload; anything but a single never-heap scalar
        // makes the caller gate its payload free on the variant.
        let err_scalar = variants
            .iter()
            .find(|(name, _)| name == "Err")
            .and_then(|(_, payload)| payload.as_ref())
            .is_some_and(|fields| fields.len() == 1 && super::returned_struct_free::scalar_payload(fields[0]));
        self.copies_as_value_struct(payload)
            .then_some(super::returned_struct_free::WrappedStruct {
                payload,
                is_option,
                err_gated: !is_option && !err_scalar,
            })
    }

    /// `ty` is the builtin `Result<[S], E>` / `Option<[S]>` whose `Ok` / `Some`
    /// payload is a releasable array ([`Self::release_array_elem`]). The
    /// returned shape's `payload` is that ARRAY type.
    pub(super) fn wrapped_release_array(&self, ty: TypeId) -> Option<super::returned_struct_free::WrappedStruct> {
        let registry = self.type_registry?;
        // `[S]?` is registered as an optional pointer type, not by the name
        // `Option`; its `Some(x)` is the same builtin Option box.
        if let Some(payload) = registry.optional_inner(ty) {
            return self
                .release_array_elem(payload)
                .map(|_| super::returned_struct_free::WrappedStruct {
                    payload,
                    is_option: true,
                    err_gated: false,
                });
        }
        let is_option = match registry.get_type_name(ty)? {
            "Result" => false,
            "Option" => true,
            _ => return None,
        };
        let Some(crate::hir::HirType::Enum { variants, .. }) = registry.get(ty) else {
            return None;
        };
        let wanted = if is_option { "Some" } else { "Ok" };
        let payload = variants
            .iter()
            .find(|(name, _)| name == wanted)
            .and_then(|(_, payload)| payload.as_ref())
            .filter(|fields| fields.len() == 1)
            .map(|fields| fields[0])?;
        let err_scalar = variants
            .iter()
            .find(|(name, _)| name == "Err")
            .and_then(|(_, payload)| payload.as_ref())
            .is_some_and(|fields| fields.len() == 1 && super::returned_struct_free::scalar_payload(fields[0]));
        self.release_array_elem(payload)
            .map(|_| super::returned_struct_free::WrappedStruct {
                payload,
                is_option,
                err_gated: !is_option && !err_scalar,
            })
    }

    /// Build the recursive deep-copy descriptor for a struct's fields. A field
    /// participates only under the SAME fail-closed gate as the outer copy:
    /// resolvable name, `type_value_kinds == Some(true)` (declared `struct`),
    /// and a concrete non-empty `HirType::Struct` field list. Class/actor,
    /// array, text, dict and every unknown type stay shallow — arrays/text
    /// already copy correctly through their own paths and classes must alias.
    ///
    /// Termination: `path` carries the type names on the current descent and a
    /// repeated name stops recursion (a by-value self-referential struct is
    /// ill-formed anyway — infinite size — but we fail closed rather than
    /// loop). A depth cap of 16 bounds pathological chains.
    fn struct_deep_fields(
        registry: &crate::hir::TypeRegistry,
        type_value_kinds: &std::collections::HashMap<String, bool>,
        fields: &[(String, TypeId)],
        path: &mut Vec<String>,
    ) -> Vec<crate::mir::AggregateFieldCopy> {
        if path.len() >= 16 {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (i, (_fname, fty)) in fields.iter().enumerate() {
            let Some(fname_ty) = registry.get_type_name(*fty).map(str::to_owned) else {
                continue;
            };
            if type_value_kinds.get(&fname_ty) != Some(&true) {
                continue;
            }
            if path.iter().any(|p| *p == fname_ty) {
                continue;
            }
            let Some(crate::hir::HirType::Struct { fields: inner, .. }) = registry.get(*fty) else {
                continue;
            };
            if inner.is_empty() {
                continue;
            }
            path.push(fname_ty.clone());
            let nested = Self::struct_deep_fields(registry, type_value_kinds, inner, path);
            path.pop();
            out.push(crate::mir::AggregateFieldCopy {
                word_index: i as u32,
                byte_size: (inner.len() as u32) * 8,
                type_name: Some(fname_ty),
                // Resolved later by `qualify_native_struct_layouts`.
                owner_has_vtable: None,
                nested,
            });
        }
        out
    }

    /// F1/S6 — site J: an incoming struct-typed parameter is caller-owned
    /// storage (the same tagged heap pointer the caller holds). Without this,
    /// mutations to the parameter inside the callee body are visible to the
    /// caller — exactly the alias case sites F/G/H/I/K already close for
    /// struct-literal init, local binding, field store, and return.
    ///
    /// Reuses the `copy_if_value_type` gate verbatim: Some(true) (declared
    /// `struct`) copies, Some(false)/None (class, actor, unknown) leaves the
    /// parameter's local slot untouched. Checking the gate before emitting the
    /// load avoids a wasted Load/AggregateCopy/Store triple on every
    /// non-struct parameter (the overwhelming common case).
    /// Returns `(incoming, copy)` when a copy was emitted, for the
    /// free-on-exit pass (`emit_param_copy_frees`).
    pub(super) fn copy_param_if_value_type(&mut self, local_idx: usize, ty: TypeId) -> MirLowerResult<Option<(VReg, VReg)>> {
        let should_copy = self
            .type_registry
            .and_then(|registry| registry.get_type_name(ty))
            .is_some_and(|name| self.type_value_kinds.get(name) == Some(&true));
        if !should_copy {
            return Ok(None);
        }
        let vreg = self.lower_local_expr(local_idx, ty)?;
        let copied = self.copy_if_value_type(vreg, ty)?;
        if copied == vreg {
            // Gate declined at the stricter checks inside copy_if_value_type
            // (e.g. no concrete field list) — leave the slot untouched.
            return Ok(None);
        }
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: local_idx,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: copied,
                ty,
            });
        })?;
        Ok(Some((vreg, copied)))
    }

    /// `w = v` where `w` is an aliased value-struct parameter
    /// (`aliased_struct_params`): copy every field of `value` into the
    /// caller's storage `w` points at, leaving the slot bound to it. `value`
    /// is fully evaluated (and, for a place, already snapshotted by
    /// `copy_if_value_type`), so `w = T(n: w.n + 1, ..)` and `w = other` read
    /// before anything is written and never alias `other`.
    pub(super) fn overwrite_aliased_struct_param(
        &mut self,
        local_idx: usize,
        ty: TypeId,
        value: VReg,
    ) -> MirLowerResult<bool> {
        let Some(registry) = self.type_registry else {
            return Ok(false);
        };
        let Some(name) = registry.get_type_name(ty).map(str::to_owned) else {
            return Ok(false);
        };
        let Some(crate::hir::HirType::Struct { fields, .. }) = registry.get(ty) else {
            return Ok(false);
        };
        let field_types: Vec<TypeId> = fields.iter().map(|(_, fty)| *fty).collect();
        if field_types.is_empty() {
            return Ok(false);
        }
        let storage = self.lower_local_expr(local_idx, ty)?;
        self.with_func(|func, current_block| {
            for (i, field_type) in field_types.iter().enumerate() {
                let byte_offset = (i as u32) * 8;
                let field = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::FieldGet {
                    dest: field,
                    object: value,
                    owner_name: Some(name.clone()),
                    owner_has_vtable: None,
                    byte_offset,
                    field_type: *field_type,
                });
                block.instructions.push(MirInst::FieldSet {
                    object: storage,
                    owner_name: Some(name.clone()),
                    owner_has_vtable: None,
                    byte_offset,
                    field_type: *field_type,
                    value: field,
                });
            }
        })?;
        Ok(true)
    }

    /// Site J at the CALL site, for a generic parameter.
    ///
    /// A type parameter `T` erases to `ANY`, so the callee's entry copy
    /// (`copy_param_if_value_type`) cannot tell that `x: T` holds a struct and
    /// `fn gen<T>(x: T) -> T: x` handed back the caller's own storage. The
    /// caller still knows the argument's type, so the copy is made here, with
    /// the callee's site-J rules: only a non-`mut` parameter, not when the
    /// callee's body leaves the copy unobservable (read-only leaf, #13342),
    /// and `copy_if_value_type` declines class, scalar and text arguments.
    /// The tree interpreter copies every value-type argument at bind
    /// (`copy_value_type_params`), whatever the declared parameter type.
    ///
    /// Only callees whose HIR is in this module are handled: mutability and
    /// the body are needed. `callee_name` may be a `$__spec_N` specialization.
    /// Indirect calls (closures) are not handled.
    /// Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
    pub(super) fn copy_struct_args_for_erased_params(
        &mut self,
        callee_name: &str,
        args: &[HirExpr],
        arg_regs: &mut [VReg],
    ) -> MirLowerResult<()> {
        let base_name = callee_name.split("$__spec_").next().unwrap_or(callee_name);
        if super::stored_array_copy::is_pointer_identity_callee(base_name) {
            return Ok(());
        }
        // Co-compiled same-name definitions share one `hir_functions_by_name`
        // slot (last wins), so the body and mutability read here may not be
        // the callee's: decline.
        if self.private_dup_overloads.contains_key(base_name) {
            return Ok(());
        }
        let Some(callee) = self.hir_functions_by_name.get(base_name) else {
            return Ok(());
        };
        let any_mut_param = callee.params.iter().any(|p| p.is_mutable());
        // A `$__spec_N` whose `T` is a value struct retypes those parameters,
        // so its entry copy (`copy_param_if_value_type`) is the only copy.
        let spec_struct_params: HashMap<usize, TypeId> = match self.specialization_targets.get(callee_name) {
            Some(targets) => super::generic_type_subst::struct_param_types(callee, targets, &|ty| {
                self.copies_as_value_struct(ty)
            }),
            None => HashMap::new(),
        };
        // Argument index of every erased, non-`mut` parameter whose body can
        // observe a copy (`self` is not an argument but is local 0).
        let candidates: Vec<(usize, usize)> = callee
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.name != "self")
            .enumerate()
            .filter(|(_, (local_idx, p))| {
                // A declared type parameter (`x: T`, incl. an impl/class `T`).
                // `any` and unannotated parameters also erase to ANY but are
                // left as they were.
                !spec_struct_params.contains_key(local_idx)
                    && p.ty == TypeId::ANY
                    && p
                        .type_name_hint
                        .as_deref()
                        .is_some_and(|hint| callee.generic_params.iter().any(|g| g == hint))
                    && !p.is_mutable()
                    && !(!any_mut_param && self.struct_param_is_read_only_leaf(&callee.body, *local_idx))
            })
            .map(|(arg_idx, (local_idx, _))| (arg_idx, local_idx))
            .collect();
        for (arg_idx, local_idx) in candidates {
            let (Some(arg), Some(reg)) = (args.get(arg_idx), arg_regs.get(arg_idx).copied()) else {
                continue;
            };
            let arg_ty = self.recover_receiver_type(arg).unwrap_or(arg.ty);
            if any_mut_param {
                let skip_disjoint_mut = self.hir_functions_by_name.get(base_name).is_some_and(|callee| {
                    let mut_sibling_may_alias = callee.params.iter().enumerate().any(|(j, q)| {
                        j != local_idx && q.is_mutable() && self.mut_param_may_reach_struct_storage(q.ty, arg_ty)
                    });
                    !mut_sibling_may_alias
                        && self.struct_param_is_read_only_with_disjoint_mut(&callee.body, local_idx, arg_ty)
                });
                if skip_disjoint_mut {
                    continue;
                }
            }
            arg_regs[arg_idx] = self.copy_if_value_type(reg, arg_ty)?;
        }
        Ok(())
    }

    /// Consume planned value-struct array copies (`pending_struct_array_copies`)
    /// at a call or method-call argument boundary when an escaping parameter
    /// was passed an observable value-struct place (`stored_array_copy.rs`).
    ///
    /// Pointer-identity / in-place runtime callees (`transient_promote`,
    /// `transient_adopt`, etc.) must see the live pointer intact, so their
    /// planned copies are dropped without emitting `copy_if_value_type`.
    pub(super) fn copy_pending_struct_array_args(
        &mut self,
        callee_name: Option<&str>,
        args: &[HirExpr],
        arg_regs: &mut [VReg],
    ) -> MirLowerResult<()> {
        if self.pending_struct_array_copies.is_empty() {
            return Ok(());
        }
        if callee_name.is_some_and(super::stored_array_copy::is_pointer_identity_callee) {
            for reg in arg_regs.iter() {
                self.pending_struct_array_copies.remove(reg);
            }
            return Ok(());
        }
        for (arg, reg) in args.iter().zip(arg_regs.iter_mut()) {
            if self.pending_struct_array_copies.contains_key(reg) {
                let arg_ty = self.recover_receiver_type(arg).unwrap_or(arg.ty);
                *reg = self.copy_if_value_type(*reg, arg_ty)?;
            }
        }
        Ok(())
    }

    /// Site-J free-on-exit: before every `return` of the current function,
    /// release each listed entry copy's OUTER block with `rt_free`.
    ///
    /// The caller has established (`returned_struct_free::param_copy_exit_plan`)
    /// that only field chains and confirmed lends to copying parameters
    /// mention the parameter, so no pointer to the outer block leaves the
    /// frame. The deep-copied inner blocks listed in `ParamCopyFree::inner`
    /// are freed first; they are listed only when no mention can have handed
    /// one out or replaced it (every field chain ends in a primitive scalar).
    ///
    /// Guarded at runtime: `AggregateCopy` returns its source unchanged for a
    /// non-heap handle, and then `copy == incoming` and nothing is freed. The
    /// pointer is untagged (`& !7`) because the struct ABI tags bit 0.
    fn emit_param_copy_free_branch(&mut self, tail: BlockId, c: &ParamCopyFree, move_ret: bool) -> MirLowerResult<BlockId> {
        let (incoming, copy) = (c.incoming, c.copy);
        let (free_block, next) = self.with_func(|func, _| {
            let ret = if move_ret {
                Some(func.block_mut(tail).unwrap().terminator.clone())
            } else {
                None
            };
            let (distinct, one, unscoped) = (func.new_vreg(), func.new_vreg(), func.new_vreg());
            let ok = func.new_vreg();
            let owned_block = func.new_block();
            let free_block = func.new_block();
            let next = func.new_block();
            // Todo 1149: only a copy no transient scope owned at entry; a
            // scope ended in this body already freed a scoped copy.
            let block = func.block_mut(tail).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(ok),
                target: crate::mir::CallTarget::from_name("rt_object_release_ok"),
                args: vec![c.unscoped],
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: unscoped,
                op: BinOp::Eq,
                left: ok,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: unscoped,
                then_block: owned_block,
                else_block: next,
            };
            let block = func.block_mut(owned_block).unwrap();
            // Pointer-identity check (`copy is incoming`), NEVER `BinOp::NotEq`:
            // `BinOp::NotEq` on struct-typed VRegs lowers to `rt_native_neq`,
            // which performs structural equality on value structs and returns
            // false whenever the body did not mutate the entry copy, leaking
            // the outer copy and every inner deep-copied block.
            block.instructions.push(MirInst::BinOp {
                dest: distinct,
                op: BinOp::Is,
                left: copy,
                right: incoming,
            });
            block.terminator = Terminator::Branch {
                cond: distinct,
                then_block: next,
                else_block: free_block,
            };
            if let Some(ret) = ret {
                func.block_mut(next).unwrap().terminator = ret;
            }
            (free_block, next)
        })?;
        if c.inner.is_empty() {
            self.with_func(|func, _| {
                let mask = func.new_vreg();
                let untagged = func.new_vreg();
                let fb = func.block_mut(free_block).unwrap();
                fb.instructions.push(MirInst::ConstInt { dest: mask, value: !7i64 });
                fb.instructions.push(MirInst::BinOp {
                    dest: untagged,
                    op: BinOp::BitAnd,
                    left: copy,
                    right: mask,
                });
                fb.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_free"),
                    args: vec![untagged],
                });
                fb.terminator = Terminator::Jump(next);
            })?;
        } else {
            // Inner blocks first, each behind its own heap-tag check,
            // then the outer block; lowering ends in a join block.
            self.set_current_block(free_block)?;
            self.emit_guarded_struct_free_with_inner(copy, c.ty, &c.inner)?;
            self.with_func(|func, current_block| {
                func.block_mut(current_block).unwrap().terminator = Terminator::Jump(next);
            })?;
        }
        Ok(next)
    }

    pub(super) fn emit_lambda_param_copy_frees(&mut self, lambda_depth: usize) -> MirLowerResult<()> {
        let copies: Vec<ParamCopyFree> = self
            .lambda_param_copy_frees
            .iter()
            .filter(|(d, _)| *d == lambda_depth)
            .map(|(_, c)| c.clone())
            .collect();
        for c in &copies {
            let tail = self.with_func(|_, current_block| current_block)?;
            let next = self.emit_param_copy_free_branch(tail, c, false)?;
            self.set_current_block(next)?;
        }
        // Todo 1139: the call-entry copies of captured arrays.
        let captures: Vec<(usize, VReg)> = self
            .capture_copy_frees
            .iter()
            .filter(|(d, ..)| *d == lambda_depth)
            .map(|&(_, local, owner)| (local, owner))
            .collect();
        for (local, owner) in captures {
            self.emit_capture_free(CaptureCleanup { value: owner, owner, release_fn: "rt_array_free" }, Some(local))?;
        }
        Ok(())
    }

    /// Blocks in the current function that exit the frame with `Return`
    /// (excluding outlined lambda / generator / future / actor bodies).
    fn returning_blocks(&mut self) -> MirLowerResult<Vec<BlockId>> {
        self.with_func(|func, _| {
            let outlined: HashSet<BlockId> = func
                .blocks
                .iter()
                .flat_map(|b| b.instructions.iter())
                .filter_map(|i| crate::codegen::shared::get_body_kind(i).map(|k| k.0))
                .flat_map(|bb| crate::mir::state_machine_utils::reachable_from(func, bb))
                .collect();
            func.blocks
                .iter()
                .filter(|b| matches!(b.terminator, Terminator::Return(_)) && !outlined.contains(&b.id))
                .map(|b| b.id)
                .collect()
        })
    }

    fn emit_param_copy_frees(&mut self, copies: &[ParamCopyFree]) -> MirLowerResult<()> {
        if copies.is_empty() {
            return Ok(());
        }
        // A lambda / generator / future / actor body is lowered inline and
        // outlined into its own function later: its `Return`s are not exits
        // of this frame, and the copy registers are not live there.
        let returning = self.returning_blocks()?;
        for block_id in returning {
            let mut tail = block_id;
            for c in copies {
                tail = self.emit_param_copy_free_branch(tail, c, true)?;
            }
        }
        Ok(())
    }

    fn emit_array_param_copy_frees(&mut self, copies: &[ArrayParamCopyFree]) -> MirLowerResult<()> {
        if copies.is_empty() {
            return Ok(());
        }
        let returning = self.returning_blocks()?;
        for block_id in returning {
            let mut tail = block_id;
            for c in copies {
                tail = self.emit_array_param_copy_free_branch(tail, c)?;
            }
        }
        Ok(())
    }

    fn emit_array_param_copy_free_branch(
        &mut self,
        tail: BlockId,
        c: &ArrayParamCopyFree,
    ) -> MirLowerResult<BlockId> {
        let (incoming, copy, unscoped_tok) = (c.incoming, c.copy, c.unscoped);
        self.with_func(|func, _| {
            let ret = func.block_mut(tail).unwrap().terminator.clone();
            let ok = func.new_vreg();
            let one = func.new_vreg();
            let unscoped = func.new_vreg();
            let same = func.new_vreg();
            let owned_block = func.new_block();
            let free_block = func.new_block();
            let next = func.new_block();

            let block = func.block_mut(tail).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(ok),
                target: CallTarget::from_name("rt_object_release_ok"),
                args: vec![unscoped_tok],
            });
            block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            block.instructions.push(MirInst::BinOp {
                dest: unscoped,
                op: BinOp::Eq,
                left: ok,
                right: one,
            });
            block.terminator = Terminator::Branch {
                cond: unscoped,
                then_block: owned_block,
                else_block: next,
            };

            let ob = func.block_mut(owned_block).unwrap();
            ob.instructions.push(MirInst::BinOp {
                dest: same,
                op: BinOp::Is,
                left: copy,
                right: incoming,
            });
            ob.terminator = Terminator::Branch {
                cond: same,
                then_block: next,
                else_block: free_block,
            };

            let fb = func.block_mut(free_block).unwrap();
            fb.instructions.push(MirInst::Call {
                dest: None,
                target: CallTarget::from_name("rt_array_free"),
                args: vec![copy],
            });
            fb.terminator = Terminator::Jump(next);

            func.block_mut(next).unwrap().terminator = ret;
            next
        })
    }

    fn assign_target_mentions_local(target: &HirExpr, local_idx: usize) -> bool {
        match &target.kind {
            HirExprKind::Local(idx) => *idx == local_idx,
            HirExprKind::Array(elems) | HirExprKind::Tuple(elems) => {
                elems.iter().any(|e| Self::assign_target_mentions_local(e, local_idx))
            }
            _ => false,
        }
    }

    fn expr_assigns_local(expr: &HirExpr, local_idx: usize) -> bool {
        match &expr.kind {
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => false,
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                Self::body_assigns_local(stmts, local_idx)
            }
            _ => {
                let mut children = Vec::new();
                super::array_move::expr_children(expr, &mut children);
                children.into_iter().any(|c| Self::expr_assigns_local(c, local_idx))
            }
        }
    }

    pub(super) fn body_assigns_local(body: &[HirStmt], local_idx: usize) -> bool {
        body.iter().any(|stmt| {
            let direct_assign = matches!(
                stmt,
                HirStmt::Assign { target, .. } if Self::assign_target_mentions_local(target, local_idx)
            );
            direct_assign
                || super::array_move::stmt_direct_exprs(stmt)
                    .into_iter()
                    .any(|e| Self::expr_assigns_local(e, local_idx))
                || super::array_move::child_stmt_lists(stmt)
                    .into_iter()
                    .any(|sub| Self::body_assigns_local(sub, local_idx))
        })
    }

    /// Leave the final value of every `p: &mut T` parameter for the caller
    /// (`write_back_borrowed_args`). A list or a value struct was written in
    /// the caller's own block; only the caller of a generic function, which
    /// does not know that, takes it from here.
    fn emit_borrowed_param_results(&mut self, func: &HirFunction) -> MirLowerResult<()> {
        for (index, param) in func.params.iter().enumerate() {
            let is_array = self
                .type_registry
                .and_then(|tr| tr.get_array_element(param.ty))
                .is_some();
            let in_place = is_array || self.copies_as_value_struct(param.ty);
            if !param.borrowed_mut || in_place && !func.name.contains("$__spec_") {
                continue;
            }
            for block_id in self.returning_blocks()? {
                self.set_current_block(block_id)?;
                let value = self.lower_local_expr(index, param.ty)?;
                let boxed = self.box_scalar_for_tagged_slot(TypeId::ANY, param.ty, value)?;
                self.with_func(|func, current_block| {
                    let index_reg = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt {
                        dest: index_reg,
                        value: index as i64,
                    });
                    block.instructions.push(MirInst::Call {
                        dest: None,
                        target: CallTarget::from_name("rt_mut_param_set"),
                        args: vec![index_reg, boxed],
                    });
                })?;
            }
        }
        Ok(())
    }

    fn emit_mut_array_param_writebacks(&mut self, writebacks: &[MutArrayParamWriteback]) -> MirLowerResult<()> {
        if writebacks.is_empty() {
            return Ok(());
        }
        let returning = self.returning_blocks()?;
        for block_id in returning {
            if writebacks.len() == 1 {
                self.emit_mut_array_writeback_branch(block_id, &writebacks[0])?;
                continue;
            }
            // Snapshot every replaced `mut` collection parameter before clearing
            // any caller buffer, so exchanges like `(r, s) = (s, r)` do not read
            // a buffer that an earlier writeback already overwrote.
            let mut tail = block_id;
            let mut snapshots = Vec::with_capacity(writebacks.len());
            for wb in writebacks {
                let (next_tail, snap_locals) = self.emit_mut_array_writeback_snapshot(tail, wb)?;
                tail = next_tail;
                snapshots.push(snap_locals);
            }
            for (wb, snap_locals) in writebacks.iter().zip(snapshots) {
                tail = self.emit_mut_array_writeback_commit(tail, wb, snap_locals)?;
            }
        }
        Ok(())
    }

    fn emit_dict_replace_from_kv(
        func: &mut MirFunction,
        start_block: BlockId,
        dst: VReg,
        keys: VReg,
        vals: VReg,
        next: BlockId,
    ) {
        let idx_local = func.params.len() + func.locals.len();
        func.locals.push(MirLocal {
            name: format!("$mut_dict_wb_idx_{idx_local}"),
            ty: TypeId::I64,
            kind: LocalKind::Local,
            is_ghost: false,
        });
        let len_reg = func.new_vreg();
        let zero = func.new_vreg();
        let init_addr = func.new_vreg();
        let loop_head = func.new_block();
        let loop_body = func.new_block();
        let loop_done = func.new_block();

        let sb = func.block_mut(start_block).unwrap();
        sb.instructions.push(MirInst::Call {
            dest: None,
            target: CallTarget::from_name("rt_dict_clear"),
            args: vec![dst],
        });
        sb.instructions.push(MirInst::Call {
            dest: Some(len_reg),
            target: CallTarget::from_name("rt_array_len"),
            args: vec![keys],
        });
        sb.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
        sb.instructions.push(MirInst::LocalAddr {
            dest: init_addr,
            local_index: idx_local,
        });
        sb.instructions.push(MirInst::Store {
            addr: init_addr,
            value: zero,
            ty: TypeId::I64,
        });
        sb.terminator = Terminator::Jump(loop_head);

        let idx_addr = func.new_vreg();
        let idx = func.new_vreg();
        let cond = func.new_vreg();
        let hb = func.block_mut(loop_head).unwrap();
        hb.instructions.push(MirInst::LocalAddr {
            dest: idx_addr,
            local_index: idx_local,
        });
        hb.instructions.push(MirInst::Load {
            dest: idx,
            addr: idx_addr,
            ty: TypeId::I64,
        });
        hb.instructions.push(MirInst::BinOp {
            dest: cond,
            op: BinOp::Lt,
            left: idx,
            right: len_reg,
        });
        hb.terminator = Terminator::Branch {
            cond,
            then_block: loop_body,
            else_block: loop_done,
        };

        let k_reg = func.new_vreg();
        let v_reg = func.new_vreg();
        let one = func.new_vreg();
        let next_idx = func.new_vreg();
        let store_addr = func.new_vreg();
        let bb = func.block_mut(loop_body).unwrap();
        bb.instructions.push(MirInst::Call {
            dest: Some(k_reg),
            target: CallTarget::from_name("rt_array_get"),
            args: vec![keys, idx],
        });
        bb.instructions.push(MirInst::Call {
            dest: Some(v_reg),
            target: CallTarget::from_name("rt_array_get"),
            args: vec![vals, idx],
        });
        bb.instructions.push(MirInst::Call {
            dest: None,
            target: CallTarget::from_name("rt_dict_set"),
            args: vec![dst, k_reg, v_reg],
        });
        bb.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
        bb.instructions.push(MirInst::BinOp {
            dest: next_idx,
            op: BinOp::Add,
            left: idx,
            right: one,
        });
        bb.instructions.push(MirInst::LocalAddr {
            dest: store_addr,
            local_index: idx_local,
        });
        bb.instructions.push(MirInst::Store {
            addr: store_addr,
            value: next_idx,
            ty: TypeId::I64,
        });
        bb.terminator = Terminator::Jump(loop_head);

        let db = func.block_mut(loop_done).unwrap();
        db.instructions.push(MirInst::Call {
            dest: None,
            target: CallTarget::from_name("rt_array_free"),
            args: vec![keys],
        });
        db.instructions.push(MirInst::Call {
            dest: None,
            target: CallTarget::from_name("rt_array_free"),
            args: vec![vals],
        });
        db.terminator = Terminator::Jump(next);
    }

    fn emit_mut_array_writeback_snapshot(
        &mut self,
        tail: BlockId,
        wb: &MutArrayParamWriteback,
    ) -> MirLowerResult<(BlockId, (usize, Option<usize>))> {
        self.with_func(|func, _| {
            let ret = func.block_mut(tail).unwrap().terminator.clone();
            let snap_local = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$mut_wb_snap_{snap_local}"),
                ty: TypeId::ANY,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let snap_vals_local = if wb.is_dict {
                let idx = func.params.len() + func.locals.len();
                func.locals.push(MirLocal {
                    name: format!("$mut_wb_snap_vals_{idx}"),
                    ty: TypeId::ANY,
                    kind: LocalKind::Local,
                    is_ghost: false,
                });
                Some(idx)
            } else {
                None
            };
            let addr = func.new_vreg();
            let current = func.new_vreg();
            let distinct = func.new_vreg();
            let snap_addr_then = func.new_vreg();
            let snap_copy = func.new_vreg();
            let snap_vals_copy = snap_vals_local.map(|_| (func.new_vreg(), func.new_vreg()));
            let snap_addr_else = func.new_vreg();
            let snap_vals_else = snap_vals_local.map(|_| func.new_vreg());
            let zero = func.new_vreg();
            let copy_block = func.new_block();
            let keep_block = func.new_block();
            let next = func.new_block();

            let block = func.block_mut(tail).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: wb.local_idx,
            });
            block.instructions.push(MirInst::Load {
                dest: current,
                addr,
                ty: wb.ty,
            });
            block.instructions.push(MirInst::BinOp {
                dest: distinct,
                op: BinOp::NotEq,
                left: current,
                right: wb.incoming,
            });
            block.terminator = Terminator::Branch {
                cond: distinct,
                then_block: copy_block,
                else_block: keep_block,
            };

            let cb = func.block_mut(copy_block).unwrap();
            if wb.is_dict {
                cb.instructions.push(MirInst::Call {
                    dest: Some(snap_copy),
                    target: CallTarget::from_name("rt_dict_keys"),
                    args: vec![current],
                });
                cb.instructions.push(MirInst::LocalAddr {
                    dest: snap_addr_then,
                    local_index: snap_local,
                });
                cb.instructions.push(MirInst::Store {
                    addr: snap_addr_then,
                    value: snap_copy,
                    ty: TypeId::ANY,
                });
                if let (Some(vals_local), Some((vals_reg, vals_addr))) = (snap_vals_local, snap_vals_copy) {
                    cb.instructions.push(MirInst::Call {
                        dest: Some(vals_reg),
                        target: CallTarget::from_name("rt_dict_values"),
                        args: vec![current],
                    });
                    cb.instructions.push(MirInst::LocalAddr {
                        dest: vals_addr,
                        local_index: vals_local,
                    });
                    cb.instructions.push(MirInst::Store {
                        addr: vals_addr,
                        value: vals_reg,
                        ty: TypeId::ANY,
                    });
                }
            } else {
                cb.instructions.push(MirInst::Call {
                    dest: Some(snap_copy),
                    target: CallTarget::from_name("rt_array_copy"),
                    args: vec![current],
                });
                cb.instructions.push(MirInst::LocalAddr {
                    dest: snap_addr_then,
                    local_index: snap_local,
                });
                cb.instructions.push(MirInst::Store {
                    addr: snap_addr_then,
                    value: snap_copy,
                    ty: TypeId::ANY,
                });
            }
            cb.terminator = Terminator::Jump(next);

            let kb = func.block_mut(keep_block).unwrap();
            kb.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            kb.instructions.push(MirInst::LocalAddr {
                dest: snap_addr_else,
                local_index: snap_local,
            });
            kb.instructions.push(MirInst::Store {
                addr: snap_addr_else,
                value: zero,
                ty: TypeId::ANY,
            });
            if let (Some(vals_local), Some(vals_addr)) = (snap_vals_local, snap_vals_else) {
                kb.instructions.push(MirInst::LocalAddr {
                    dest: vals_addr,
                    local_index: vals_local,
                });
                kb.instructions.push(MirInst::Store {
                    addr: vals_addr,
                    value: zero,
                    ty: TypeId::ANY,
                });
            }
            kb.terminator = Terminator::Jump(next);

            func.block_mut(next).unwrap().terminator = ret;
            (next, (snap_local, snap_vals_local))
        })
    }

    fn emit_mut_array_writeback_commit(
        &mut self,
        tail: BlockId,
        wb: &MutArrayParamWriteback,
        snap_locals: (usize, Option<usize>),
    ) -> MirLowerResult<BlockId> {
        let (snap_local, snap_vals_local) = snap_locals;
        self.with_func(|func, _| {
            let ret = func.block_mut(tail).unwrap().terminator.clone();
            let snap_addr = func.new_vreg();
            let snap = func.new_vreg();
            let zero = func.new_vreg();
            let present = func.new_vreg();
            let commit_block = func.new_block();
            let next = func.new_block();

            let block = func.block_mut(tail).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: snap_addr,
                local_index: snap_local,
            });
            block.instructions.push(MirInst::Load {
                dest: snap,
                addr: snap_addr,
                ty: TypeId::ANY,
            });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::BinOp {
                dest: present,
                op: BinOp::NotEq,
                left: snap,
                right: zero,
            });
            block.terminator = Terminator::Branch {
                cond: present,
                then_block: commit_block,
                else_block: next,
            };

            if wb.is_dict {
                let vals_addr = func.new_vreg();
                let vals = func.new_vreg();
                let cb = func.block_mut(commit_block).unwrap();
                cb.instructions.push(MirInst::LocalAddr {
                    dest: vals_addr,
                    local_index: snap_vals_local.unwrap(),
                });
                cb.instructions.push(MirInst::Load {
                    dest: vals,
                    addr: vals_addr,
                    ty: TypeId::ANY,
                });
                Self::emit_dict_replace_from_kv(func, commit_block, wb.incoming, snap, vals, next);
            } else {
                let len_reg = func.new_vreg();
                let cb = func.block_mut(commit_block).unwrap();
                cb.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_array_clear"),
                    args: vec![wb.incoming],
                });
                cb.instructions.push(MirInst::Call {
                    dest: Some(len_reg),
                    target: CallTarget::from_name("rt_array_len"),
                    args: vec![snap],
                });
                cb.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_array_extend_i64"),
                    args: vec![wb.incoming, snap, len_reg],
                });
                cb.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_array_free"),
                    args: vec![snap],
                });
                cb.terminator = Terminator::Jump(next);
            }

            func.block_mut(next).unwrap().terminator = ret;
            next
        })
    }

    fn emit_mut_array_writeback_branch(
        &mut self,
        tail: BlockId,
        wb: &MutArrayParamWriteback,
    ) -> MirLowerResult<BlockId> {
        self.with_func(|func, _| {
            let ret = func.block_mut(tail).unwrap().terminator.clone();
            let addr = func.new_vreg();
            let current = func.new_vreg();
            let distinct = func.new_vreg();
            let copy_block = func.new_block();
            let next = func.new_block();

            let block = func.block_mut(tail).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: wb.local_idx,
            });
            block.instructions.push(MirInst::Load {
                dest: current,
                addr,
                ty: wb.ty,
            });
            block.instructions.push(MirInst::BinOp {
                dest: distinct,
                op: BinOp::NotEq,
                left: current,
                right: wb.incoming,
            });
            block.terminator = Terminator::Branch {
                cond: distinct,
                then_block: copy_block,
                else_block: next,
            };

            if wb.is_dict {
                let keys = func.new_vreg();
                let vals = func.new_vreg();
                let cb = func.block_mut(copy_block).unwrap();
                cb.instructions.push(MirInst::Call {
                    dest: Some(keys),
                    target: CallTarget::from_name("rt_dict_keys"),
                    args: vec![current],
                });
                cb.instructions.push(MirInst::Call {
                    dest: Some(vals),
                    target: CallTarget::from_name("rt_dict_values"),
                    args: vec![current],
                });
                Self::emit_dict_replace_from_kv(func, copy_block, wb.incoming, keys, vals, next);
            } else {
                let len_reg = func.new_vreg();
                let cb = func.block_mut(copy_block).unwrap();
                cb.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_array_clear"),
                    args: vec![wb.incoming],
                });
                cb.instructions.push(MirInst::Call {
                    dest: Some(len_reg),
                    target: CallTarget::from_name("rt_array_len"),
                    args: vec![current],
                });
                cb.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_array_extend_i64"),
                    args: vec![wb.incoming, current, len_reg],
                });
                cb.terminator = Terminator::Jump(next);
            }

            func.block_mut(next).unwrap().terminator = ret;
            next
        })
    }

    pub(super) fn is_narrow_int_array_element(ty: TypeId) -> bool {
        matches!(
            ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32
        )
    }

    /// Wrap an integer return value to a declared narrow integer return type
    /// (`i8`/`i16`/`i32`/`u8`/`u16`/`u32`). Always emits `MirInst::Cast` for
    /// narrow integer return types — even when `from_ty == ret_ty` — because
    /// arithmetic in the body runs in 64-bit registers and can leave high bits
    /// set.
    pub(super) fn narrow_int_for_return(
        &mut self,
        ret_ty: TypeId,
        from_ty: TypeId,
        raw_reg: VReg,
    ) -> MirLowerResult<VReg> {
        if !Self::is_narrow_int_array_element(ret_ty) {
            return Ok(raw_reg);
        }
        let source_ty = if matches!(
            from_ty,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
        ) {
            from_ty
        } else {
            TypeId::I64
        };
        self.with_func(|func, current_block| {
            let narrowed = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Cast {
                dest: narrowed,
                source: raw_reg,
                from_ty: source_ty,
                to_ty: ret_ty,
            });
            narrowed
        })
    }

    fn optional_narrow_int_inner(&self, ty: TypeId) -> Option<TypeId> {
        let registry = self.type_registry?;
        let inner = match registry.get(ty)? {
            crate::hir::HirType::Pointer { inner, .. } => *inner,
            crate::hir::HirType::Enum { name, variants, .. } if name == "Option" => variants
                .iter()
                .find(|(variant, _)| variant == "Some")
                .and_then(|(_, fields)| fields.as_deref()?.first().copied())?,
            _ => return None,
        };
        Self::is_narrow_int_array_element(inner).then_some(inner)
    }

    pub(super) fn narrow_int_for_array_element(
        &mut self,
        elem_ty: TypeId,
        raw_reg: VReg,
        from_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        if !Self::is_narrow_int_array_element(elem_ty) {
            return Ok(raw_reg);
        }
        let source_ty = if matches!(
            from_ty,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
        ) {
            from_ty
        } else {
            TypeId::I64
        };
        if source_ty == elem_ty {
            return Ok(raw_reg);
        }
        self.with_func(|func, current_block| {
            let narrowed = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Cast {
                dest: narrowed,
                source: raw_reg,
                from_ty: source_ty,
                to_ty: elem_ty,
            });
            narrowed
        })
    }

    /// Append every element of `src` into `dst`, truncating each integer
    /// element to the narrow element type `elem_ty` (`u8`/`i8`/`u16`/`i16`/
    /// `u32`/`i32`). Works on both byte-packed and boxed arrays.
    pub(super) fn emit_narrow_int_array_extend(
        &mut self,
        dst: VReg,
        src: VReg,
        elem_ty: TypeId,
    ) -> MirLowerResult<()> {
        let (idx_local, len_reg, head_block, body_block, done_block) = self.with_func(|func, current_block| {
            let idx_local = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$narrow_ext_idx_{idx_local}"),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let len_reg = func.new_vreg();
            let zero = func.new_vreg();
            let init_addr = func.new_vreg();
            let head_block = func.new_block();
            let body_block = func.new_block();
            let done_block = func.new_block();

            let cur = func.block_mut(current_block).unwrap();
            cur.instructions.push(MirInst::Call {
                dest: Some(len_reg),
                target: CallTarget::from_name("rt_array_len"),
                args: vec![src],
            });
            cur.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            cur.instructions.push(MirInst::LocalAddr {
                dest: init_addr,
                local_index: idx_local,
            });
            cur.instructions.push(MirInst::Store {
                addr: init_addr,
                value: zero,
                ty: TypeId::I64,
            });
            cur.terminator = Terminator::Jump(head_block);
            (idx_local, len_reg, head_block, body_block, done_block)
        })?;

        self.set_current_block(head_block)?;
        let idx_reg = self.with_func(|func, current_block| {
            let idx_addr = func.new_vreg();
            let idx = func.new_vreg();
            let cond = func.new_vreg();
            let hb = func.block_mut(current_block).unwrap();
            hb.instructions.push(MirInst::LocalAddr {
                dest: idx_addr,
                local_index: idx_local,
            });
            hb.instructions.push(MirInst::Load {
                dest: idx,
                addr: idx_addr,
                ty: TypeId::I64,
            });
            hb.instructions.push(MirInst::BinOp {
                dest: cond,
                op: BinOp::Lt,
                left: idx,
                right: len_reg,
            });
            hb.terminator = Terminator::Branch {
                cond,
                then_block: body_block,
                else_block: done_block,
            };
            idx
        })?;

        self.set_current_block(body_block)?;
        let raw_item = self.with_func(|func, current_block| {
            let tagged = func.new_vreg();
            let unboxed = func.new_vreg();
            let bb = func.block_mut(current_block).unwrap();
            bb.instructions.push(MirInst::Call {
                dest: Some(tagged),
                target: CallTarget::from_name("rt_array_get"),
                args: vec![src, idx_reg],
            });
            bb.instructions.push(MirInst::UnboxInt {
                dest: unboxed,
                value: tagged,
            });
            unboxed
        })?;
        let narrowed = self.narrow_int_for_array_element(elem_ty, raw_item, TypeId::I64)?;
        self.with_func(|func, current_block| {
            let boxed = (elem_ty != TypeId::U8).then(|| func.new_vreg());
            let one = func.new_vreg();
            let next_idx = func.new_vreg();
            let store_addr = func.new_vreg();
            let bb = func.block_mut(current_block).unwrap();
            if let Some(boxed) = boxed {
                bb.instructions.push(MirInst::BoxInt {
                    dest: boxed,
                    value: narrowed,
                });
                bb.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_array_push"),
                    args: vec![dst, boxed],
                });
            } else {
                bb.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_typed_bytes_u8_push"),
                    args: vec![dst, narrowed],
                });
            }
            bb.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
            bb.instructions.push(MirInst::BinOp {
                dest: next_idx,
                op: BinOp::Add,
                left: idx_reg,
                right: one,
            });
            bb.instructions.push(MirInst::LocalAddr {
                dest: store_addr,
                local_index: idx_local,
            });
            bb.instructions.push(MirInst::Store {
                addr: store_addr,
                value: next_idx,
                ty: TypeId::I64,
            });
            bb.terminator = Terminator::Jump(head_block);
        })?;

        self.set_current_block(done_block)
    }

    /// The call `expr` lowered to `result`. Confirm the entry-copy lends
    /// planned on it (`param_copy_lends`): the plain call arm emitted
    /// `Call <callee>` into exactly `result`, with one operand per argument
    /// and, at the planned position, a register loaded from the parameter's
    /// own slot. Anything else marks the parameter bad, and its entry copy is
    /// then not freed on exit.
    pub(super) fn confirm_param_copy_lends(&mut self, expr: &HirExpr, result: VReg) -> MirLowerResult<()> {
        if self.param_copy_lends.is_empty() {
            return Ok(());
        }
        let key = expr as *const HirExpr as usize;
        let Some(planned) = self.param_copy_lends.get(&key).cloned() else {
            return Ok(());
        };
        let nargs = match &expr.kind {
            HirExprKind::Call { args, .. } => args.len(),
            _ => usize::MAX,
        };
        let plain = self.last_plain_call.clone();
        let verdicts: Vec<bool> = self.with_func(|func, _| {
            let insts = || func.blocks.iter().flat_map(|b| &b.instructions);
            planned
                .iter()
                .map(|(param, callee, pos, _)| {
                    if !plain.as_ref().is_some_and(|(n, r)| n == callee && *r == result) {
                        return false;
                    }
                    let Some(operands) = insts().find_map(|inst| match inst {
                        MirInst::Call {
                            dest: Some(dest),
                            target,
                            args,
                        } if *dest == result && target.name() == callee.as_str() => Some(args),
                        _ => None,
                    }) else {
                        return false;
                    };
                    if operands.len() != nargs {
                        return false;
                    }
                    let Some(addr) = insts().find_map(|inst| match inst {
                        MirInst::Load { dest, addr, .. } if *dest == operands[*pos] => Some(*addr),
                        _ => None,
                    }) else {
                        return false;
                    };
                    insts().any(
                        |inst| matches!(inst, MirInst::LocalAddr { dest, local_index } if *dest == addr && local_index == param),
                    )
                })
                .collect()
        })?;
        let entry = self.param_copy_lends.get_mut(&key).unwrap();
        for (site, ok) in entry.iter_mut().zip(verdicts) {
            if ok {
                site.3 = true;
            } else {
                self.param_copy_lend_bad.insert(site.0);
            }
        }
        Ok(())
    }

    /// Site-J elision gate. `true` only when the site-J entry copy of
    /// parameter `param` is unobservable, so skipping it is exact:
    ///
    /// * every mention of the parameter is the root of a field-read chain
    ///   whose result is not a declared value type (no bare use: returned,
    ///   bound, passed, stored, captured, put in a literal);
    /// * no field store, reassignment, or store through anything but a plain
    ///   local (or an index into a plain local array);
    /// * the body runs no user code (no call, closure, user method, generator
    ///   or actor form), so the caller's original cannot be written while the
    ///   callee still reads it.
    /// * enum-box reads (`match` tests and payload bindings) only go through
    ///   words the copy shares with the caller's block, so they see the same
    ///   values either way.
    ///
    /// The walk is a whitelist: any statement or expression form not listed
    /// returns `false` and the copy is kept.
    /// Site J: whether `lower_function` keeps the entry copy of parameter
    /// `i` of `func` (the copy itself is then made by
    /// `copy_param_if_value_type` when the type is a value struct). A `mut`
    /// parameter aliases by contract; a read-only leaf, call-tree read-only
    /// use (including immutable `self` methods), or a read-before-side-effect
    /// prefix where `i` is never mutated, escaped, or mentioned after the
    /// first non-leaf statement elides the copy.
    ///
    /// The returned-struct release (`returned_struct_free`) reads this same
    /// predicate to decide that a returned parameter is the callee's private
    /// copy. Changing the elision here changes that proof with it.
    pub(super) fn site_j_keeps_entry_copy(&self, func: &HirFunction, i: usize) -> bool {
        if super::stored_array_copy::is_pointer_identity_callee(&func.name) {
            return false;
        }
        let Some(param) = func.params.get(i) else {
            return false;
        };
        if param.is_mutable() {
            return false;
        }
        let any_mut_param = func.params.iter().any(|p| p.is_mutable());
        if !any_mut_param
            && (self.struct_param_is_read_only_leaf(&func.body, i)
                || self
                    .call_tree_read_only_params
                    .get(func.name.as_str())
                    .and_then(|flags| flags.get(i))
                    .is_some_and(Option::is_some))
        {
            return false;
        }
        if any_mut_param {
            let mut_sibling_may_alias = func.params.iter().enumerate().any(|(j, p)| {
                j != i && p.is_mutable() && self.mut_param_may_reach_struct_storage(p.ty, param.ty)
            });
            if !mut_sibling_may_alias
                && self.struct_param_is_read_only_with_disjoint_mut(&func.body, i, param.ty)
            {
                return false;
            }
        }
        !self.struct_param_reads_precede_side_effects(&func.body, i)
    }

    pub(super) fn struct_param_is_read_only_leaf(&self, body: &[HirStmt], param: usize) -> bool {
        body.iter().all(|s| self.leaf_stmt_ok(s, param, None))
    }

    /// Read-only gate for a by-value struct parameter `param` (of type
    /// `param_ty`) in a function that has sibling `mut` parameters proven
    /// disjoint from `param_ty`: admits calls to store-free call-tree-admitted
    /// callees and mutations to plain non-`param` locals whose types cannot
    /// reach `param_ty`'s storage.
    pub(super) fn struct_param_is_read_only_with_disjoint_mut(
        &self,
        body: &[HirStmt],
        param: usize,
        param_ty: TypeId,
    ) -> bool {
        let ctx = CallTreeReadOnlyCtx {
            admitted: &self.call_tree_read_only_params,
            disjoint_mut_target: Some(param_ty),
        };
        body.iter().all(|s| self.leaf_stmt_ok(s, param, Some(&ctx)))
    }

    pub(super) fn is_pure_primitive_scalar(ty: TypeId) -> bool {
        matches!(
            ty,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::F32
                | TypeId::F64
                | TypeId::BOOL
                | TypeId::CHAR
        )
    }

    pub(super) fn expr_mentions_local(expr: &HirExpr, target: usize) -> bool {
        super::array_move::expr_mentions_local(expr, target)
    }

    pub(super) fn stmt_mentions_local(stmt: &HirStmt, target: usize) -> bool {
        super::array_move::stmt_mentions_local(stmt, target)
    }

    /// TODO `#1001`: `stored_array_copy` wraps returned-call result holders with
    /// an extra `Pat::Any` segment, which misses direct pass-through array
    /// returns such as `fn id(r: [i64]) -> [i64]: r; var b = id(a); b.push(1)`.
    /// When `b` (or `d != a` in `d = id(a)`) or `a` is mutated in place, copy
    /// the passed array argument at the call site without affecting `h = hp(h, v)`
    /// or read-only `var b = id(a); b.len()`.
    fn augment_direct_return_param_copies(&mut self, body: &[HirStmt]) {
        self.augment_direct_return_param_copies_in(body, body);
    }

    fn augment_direct_return_param_copies_in(&mut self, stmts: &[HirStmt], full_body: &[HirStmt]) {
        for (idx, stmt) in stmts.iter().enumerate() {
            let (holder, rhs) = match stmt {
                HirStmt::Let {
                    local_index,
                    value: Some(rhs),
                    ..
                } => (Some(*local_index), Some(rhs)),
                HirStmt::Assign { target, value } => {
                    let local = match &target.kind {
                        HirExprKind::Local(l) => Some(*l),
                        _ => None,
                    };
                    (local, Some(value))
                }
                _ => (None, None),
            };
            if let (Some(holder_local), Some(rhs)) = (holder, rhs) {
                if let HirExprKind::Call { func, args } = &rhs.kind {
                    if let HirExprKind::Global(callee) = &func.kind {
                        if let Some(params) = self.direct_returned_array_params(callee, args.len()) {
                            let holder_mutated = Self::stmts_mutate_array_local(full_body, holder_local);
                            for pos in params {
                                let arg = &args[pos];
                                let is_array = self
                                    .type_registry
                                    .is_some_and(|tr| tr.get_array_element(arg.ty).is_some());
                                let Some(arg_root) = super::array_move::place_root_local_pub(arg) else {
                                    continue;
                                };
                                if !is_array || arg_root == holder_local {
                                    continue;
                                }
                                let arg_mutated_after = Self::stmts_mutate_array_local(&stmts[idx + 1..], arg_root);
                                if holder_mutated || arg_mutated_after {
                                    self.stored_array_copies.insert(arg as *const HirExpr as usize);
                                }
                            }
                        }
                    }
                }
            }
            for child in super::array_move::child_stmt_lists(stmt) {
                self.augment_direct_return_param_copies_in(child, full_body);
            }
        }
    }

    fn direct_returned_array_params(&self, callee: &str, arity: usize) -> Option<Vec<usize>> {
        if self.extern_fn_name_set.contains(callee)
            || self.imported_function_names.contains(callee)
            || self.private_dup_overloads.contains_key(callee)
            || self.function_value_globals.contains(callee)
            || callee.starts_with("rt_")
        {
            return None;
        }
        let func = self.hir_functions_by_name.get(callee)?;
        if func.params.len() != arity
            || !super::array_move::borrow_summary_def_ok(func)
            || func.params.iter().any(|p| p.is_mutable())
            || func.body.len() != 1
        {
            return None;
        }
        let mut out = Vec::new();
        if !Self::collect_stmt_direct_returned_params(&func.body[0], arity, &mut out) || out.is_empty() {
            return None;
        }
        out.sort_unstable();
        out.dedup();
        Some(out)
    }

    fn collect_stmt_direct_returned_params(stmt: &HirStmt, arity: usize, out: &mut Vec<usize>) -> bool {
        match stmt {
            HirStmt::Expr(e) | HirStmt::Return(Some(e)) => {
                Self::collect_direct_returned_params(e, arity, out)
            }
            HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            } if then_block.len() == 1 && else_block.len() == 1 => {
                Self::collect_stmt_direct_returned_params(&then_block[0], arity, out)
                    && Self::collect_stmt_direct_returned_params(&else_block[0], arity, out)
            }
            _ => false,
        }
    }

    fn collect_direct_returned_params(expr: &HirExpr, arity: usize, out: &mut Vec<usize>) -> bool {
        match &expr.kind {
            HirExprKind::Local(idx) if *idx < arity => {
                out.push(*idx);
                true
            }
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                Self::collect_direct_returned_params(then_branch, arity, out)
                    && Self::collect_direct_returned_params(else_branch, arity, out)
            }
            _ => false,
        }
    }

    fn stmts_mutate_array_local(stmts: &[HirStmt], local: usize) -> bool {
        stmts.iter().any(|s| Self::stmt_mutates_array_local(s, local))
    }

    fn stmt_mutates_array_local(stmt: &HirStmt, local: usize) -> bool {
        if let HirStmt::Assign { target, .. } = stmt {
            if matches!(target.kind, HirExprKind::Index { .. })
                && super::array_move::place_root_local_pub(target) == Some(local)
            {
                return true;
            }
        }
        if super::array_move::stmt_direct_exprs(stmt)
            .into_iter()
            .any(|e| Self::expr_mutates_array_local(e, local))
        {
            return true;
        }
        super::array_move::child_stmt_lists(stmt)
            .into_iter()
            .flatten()
            .any(|s| Self::stmt_mutates_array_local(s, local))
    }

    fn expr_mutates_array_local(expr: &HirExpr, local: usize) -> bool {
        if let HirExprKind::MethodCall {
            receiver, method, ..
        } = &expr.kind
        {
            if super::array_move::place_root_local_pub(receiver) == Some(local)
                && matches!(
                    method.as_str(),
                    "push" | "pop" | "insert" | "remove" | "remove_at" | "clear" | "sort" | "sort_by"
                        | "reverse" | "set" | "append" | "extend" | "push_all" | "fill" | "swap"
                        | "truncate" | "resize" | "retain" | "dedup" | "shift" | "unshift" | "splice"
                        | "write_span" | "drain"
                )
            {
                return true;
            }
        }
        if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &expr.kind {
            if Self::stmts_mutate_array_local(stmts, local) {
                return true;
            }
        }
        let mut children = Vec::new();
        super::array_move::expr_children(expr, &mut children);
        children
            .into_iter()
            .any(|c| Self::expr_mutates_array_local(c, local))
    }

    fn is_prefix_safe_non_value_word(&self, ty: TypeId) -> bool {
        Self::is_pure_primitive_scalar(ty)
            || ty == TypeId::STRING
            || self
                .type_registry
                .and_then(|tr| tr.get(ty))
                .is_some_and(|t| matches!(t, crate::hir::HirType::Enum { .. }))
    }

    fn is_prefix_safe_enum_payload_expr(expr: &HirExpr) -> bool {
        matches!(&expr.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_enum_payload")
    }

    fn prefix_stmt_binds_only_non_deep_words_from_param(&self, stmt: &HirStmt, param: usize) -> bool {
        match stmt {
            HirStmt::Let { ty, value, .. } => {
                if value.as_ref().is_some_and(|v| {
                    Self::expr_mentions_local(v, param)
                        && !Self::is_prefix_safe_enum_payload_expr(v)
                        && (!self.is_prefix_safe_non_value_word(*ty) || !self.is_prefix_safe_non_value_word(v.ty))
                }) {
                    return false;
                }
                true
            }
            HirStmt::Assign { target, value } => {
                if Self::expr_mentions_local(value, param)
                    && !Self::is_prefix_safe_enum_payload_expr(value)
                    && (!self.is_prefix_safe_non_value_word(target.ty)
                        || !self.is_prefix_safe_non_value_word(value.ty))
                {
                    return false;
                }
                true
            }
            _ => super::array_move::child_stmt_lists(stmt)
                .into_iter()
                .flatten()
                .all(|s| self.prefix_stmt_binds_only_non_deep_words_from_param(s, param)),
        }
    }

    fn expr_definitely_diverges(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::BuiltinCall { name, .. } => name == "rt_panic",
            HirExprKind::LetIn { body, .. } => Self::expr_definitely_diverges(body),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => Self::expr_definitely_diverges(then_branch) && Self::expr_definitely_diverges(else_branch),
            HirExprKind::Block(stmts) => Self::stmts_definitely_exit_function(stmts),
            _ => false,
        }
    }

    fn stmt_definitely_exits_function(stmt: &HirStmt) -> bool {
        match stmt {
            HirStmt::Return(_) => true,
            HirStmt::Expr(expr) => Self::expr_definitely_diverges(expr),
            HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            } => Self::stmts_definitely_exit_function(then_block) && Self::stmts_definitely_exit_function(else_block),
            _ => false,
        }
    }

    fn stmts_definitely_exit_function(stmts: &[HirStmt]) -> bool {
        stmts.iter().any(Self::stmt_definitely_exits_function)
    }

    fn is_assignable_place_expr(expr: &HirExpr) -> bool {
        matches!(
            expr.kind,
            HirExprKind::Local(_)
                | HirExprKind::FieldAccess { .. }
                | HirExprKind::Index { .. }
                | HirExprKind::LetIn { .. }
                | HirExprKind::Block(_)
                | HirExprKind::If { .. }
        )
    }

    fn call_param_known_immutable(&self, callee_name: &str, arity: usize, pos: usize) -> bool {
        !self.private_dup_overloads.contains_key(callee_name)
            && !self.extern_fn_name_set.contains(callee_name)
            && !self.imported_function_names.contains(callee_name)
            && !self.function_value_globals.contains(callee_name)
            && self
                .hir_functions_by_name
                .get(callee_name)
                .is_some_and(|f| f.params.len() == arity && f.params.get(pos).is_some_and(|p| !p.is_mutable()))
    }

    fn stmts_reads_precede_side_effects(
        &self,
        body: &[HirStmt],
        param: usize,
        ctx: &CallTreeReadOnlyCtx<'_>,
    ) -> (bool, bool, bool) {
        let mut saw_side_effect = false;
        let mut definitely_returns = false;
        for stmt in body {
            if !saw_side_effect {
                if self.leaf_stmt_ok(stmt, param, Some(ctx)) {
                    if super::array_move::count_mentions_stmt(stmt, param) > 0
                        && !self.prefix_stmt_binds_only_non_deep_words_from_param(stmt, param)
                    {
                        return (false, true, false);
                    }
                    if Self::stmt_definitely_exits_function(stmt) {
                        definitely_returns = true;
                    }
                    continue;
                }
                if let HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } = stmt
                {
                    let (c_ok, c_se) = self.expr_reads_precede_side_effects(condition, param, ctx);
                    if !c_ok {
                        return (false, true, false);
                    }
                    if c_se {
                        let branches_mention = then_block
                            .iter()
                            .any(|s| super::array_move::count_mentions_stmt(s, param) > 0)
                            || else_block
                                .as_ref()
                                .is_some_and(|eb| eb.iter().any(|s| super::array_move::count_mentions_stmt(s, param) > 0));
                        if branches_mention {
                            return (false, true, false);
                        }
                        if Self::stmt_definitely_exits_function(stmt) {
                            definitely_returns = true;
                        } else {
                            saw_side_effect = true;
                        }
                        continue;
                    }
                    let (t_ok, t_se, t_ret) = self.stmts_reads_precede_side_effects(then_block, param, ctx);
                    let (e_ok, e_se, e_ret) = else_block
                        .as_ref()
                        .map_or((true, false, false), |eb| self.stmts_reads_precede_side_effects(eb, param, ctx));
                    if !t_ok || !e_ok {
                        return (false, true, false);
                    }
                    if t_ret && e_ret {
                        definitely_returns = true;
                    } else if (!t_ret && t_se) || (!e_ret && e_se) {
                        saw_side_effect = true;
                    }
                    continue;
                }
                if let HirStmt::Return(opt_expr) = stmt {
                    if let Some(expr) = opt_expr {
                        let (e_ok, _) = self.expr_reads_precede_side_effects(expr, param, ctx);
                        if !e_ok {
                            return (false, true, false);
                        }
                    }
                    definitely_returns = true;
                    continue;
                }
                if let HirStmt::Expr(expr) = stmt {
                    let (e_ok, e_se) = self.expr_reads_precede_side_effects(expr, param, ctx);
                    if !e_ok {
                        return (false, true, false);
                    }
                    if Self::expr_definitely_diverges(expr) {
                        definitely_returns = true;
                    } else if e_se {
                        saw_side_effect = true;
                    }
                    continue;
                }
                if let HirStmt::Let {
                    local_index,
                    ty,
                    value: Some(expr),
                } = stmt
                {
                    if *local_index != param
                        && (!Self::expr_mentions_local(expr, param)
                            || (self.is_prefix_safe_non_value_word(*ty) && self.is_prefix_safe_non_value_word(expr.ty)))
                    {
                        let (e_ok, e_se) = self.expr_reads_precede_side_effects(expr, param, ctx);
                        if !e_ok {
                            return (false, true, false);
                        }
                        if Self::expr_definitely_diverges(expr) {
                            definitely_returns = true;
                        } else if e_se {
                            saw_side_effect = true;
                        }
                        continue;
                    }
                }
                if let HirStmt::Assign { target, value } = stmt {
                    if matches!(target.kind, HirExprKind::Local(idx) if idx != param)
                        && (!Self::expr_mentions_local(value, param)
                            || (self.is_prefix_safe_non_value_word(target.ty)
                                && self.is_prefix_safe_non_value_word(value.ty)))
                    {
                        let (e_ok, e_se) = self.expr_reads_precede_side_effects(value, param, ctx);
                        if !e_ok {
                            return (false, true, false);
                        }
                        if Self::expr_definitely_diverges(value) {
                            definitely_returns = true;
                        } else if e_se {
                            saw_side_effect = true;
                        }
                        continue;
                    }
                }
                if super::array_move::count_mentions_stmt(stmt, param) > 0 {
                    return (false, true, false);
                }
                if Self::stmt_definitely_exits_function(stmt) {
                    definitely_returns = true;
                } else {
                    saw_side_effect = true;
                }
            } else {
                if super::array_move::count_mentions_stmt(stmt, param) > 0 {
                    return (false, true, false);
                }
                if Self::stmt_definitely_exits_function(stmt) {
                    definitely_returns = true;
                }
            }
        }
        let fallthrough_se = !definitely_returns && saw_side_effect;
        (true, fallthrough_se, definitely_returns)
    }

    fn expr_reads_precede_side_effects(
        &self,
        expr: &HirExpr,
        param: usize,
        ctx: &CallTreeReadOnlyCtx<'_>,
    ) -> (bool, bool) {
        if self.leaf_expr_ok(expr, param, Some(ctx)) {
            return (true, false);
        }
        match &expr.kind {
            HirExprKind::LetIn { local_idx, value, body } => {
                if *local_idx == param {
                    return (false, true);
                }
                if self.leaf_expr_ok(value, param, Some(ctx)) {
                    if Self::expr_mentions_local(value, param)
                        && !self.is_prefix_safe_non_value_word(value.ty)
                        && !Self::is_prefix_safe_enum_payload_expr(value)
                    {
                        return (false, true);
                    }
                    return self.expr_reads_precede_side_effects(body, param, ctx);
                }
                if !Self::expr_mentions_local(value, param) || self.is_prefix_safe_non_value_word(value.ty) {
                    let (v_ok, v_se) = self.expr_reads_precede_side_effects(value, param, ctx);
                    if !v_ok {
                        return (false, true);
                    }
                    if v_se {
                        return (!Self::expr_mentions_local(body, param), true);
                    }
                    return self.expr_reads_precede_side_effects(body, param, ctx);
                }
                (false, true)
            }
            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let (c_ok, c_se) = self.expr_reads_precede_side_effects(condition, param, ctx);
                if !c_ok {
                    return (false, true);
                }
                if c_se {
                    let branches_mention = Self::expr_mentions_local(then_branch, param)
                        || else_branch
                            .as_ref()
                            .is_some_and(|eb| Self::expr_mentions_local(eb, param));
                    return (!branches_mention, true);
                }
                let (t_ok, t_se) = self.expr_reads_precede_side_effects(then_branch, param, ctx);
                let (e_ok, e_se) = else_branch
                    .as_ref()
                    .map_or((true, false), |eb| self.expr_reads_precede_side_effects(eb, param, ctx));
                let t_div = Self::expr_definitely_diverges(then_branch);
                let e_div = else_branch.as_ref().is_some_and(|eb| Self::expr_definitely_diverges(eb));
                (t_ok && e_ok, (!t_div && t_se) || (!e_div && e_se))
            }
            HirExprKind::Block(stmts) => {
                let (ok, se, _) = self.stmts_reads_precede_side_effects(stmts, param, ctx);
                (ok, se)
            }
            HirExprKind::Call { func, args } => {
                if let HirExprKind::Global(callee_name) = &func.kind {
                    let all_args_ok = args.iter().enumerate().all(|(pos, a)| {
                        self.leaf_expr_ok(a, param, Some(ctx))
                            && (!Self::expr_mentions_local(a, param)
                                || (self.is_prefix_safe_non_value_word(a.ty)
                                    && (!Self::is_assignable_place_expr(a)
                                        || self.call_param_known_immutable(callee_name, args.len(), pos))))
                    });
                    if all_args_ok {
                        return (true, true);
                    }
                }
                (!Self::expr_mentions_local(expr, param), true)
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                if !Self::expr_mentions_local(receiver, param) && self.leaf_expr_ok(receiver, param, Some(ctx)) {
                    let owner_name = self
                        .type_registry
                        .and_then(|r| match r.get(receiver.ty) {
                            Some(crate::hir::HirType::Struct { name, .. } | crate::hir::HirType::Enum { name, .. })
                                if self.trait_infos.is_none_or(|ti| !ti.contains_key(name)) =>
                            {
                                Some(name.as_str())
                            }
                            _ => None,
                        });
                    let all_args_ok = args.iter().enumerate().all(|(pos, a)| {
                        self.leaf_expr_ok(a, param, Some(ctx))
                            && (!Self::expr_mentions_local(a, param)
                                || (self.is_prefix_safe_non_value_word(a.ty)
                                    && (!Self::is_assignable_place_expr(a)
                                        || owner_name.is_some_and(|owner| {
                                            let qualified = format!("{owner}.{method}");
                                            self.call_param_known_immutable(&qualified, args.len() + 1, pos + 1)
                                        }))))
                    });
                    if all_args_ok {
                        return (true, true);
                    }
                }
                (!Self::expr_mentions_local(expr, param), true)
            }
            _ => {
                if Self::expr_mentions_local(expr, param) {
                    (false, true)
                } else {
                    (true, true)
                }
            }
        }
    }

    /// True when every read of `param` sits in a store-free acyclic prefix of
    /// `body` (admitting whole-module store-free `call_tree_read_only_params`
    /// helpers, returning guard branches whose non-returning fallthrough path
    /// is store-free, `Let`/`Assign` of non-deep-copied words, and mutating
    /// calls whose arguments read only non-deep-copied words from `param`
    /// before entering the callee), with no `Index` writes, closures, loop
    /// mentions, or deep-copied value-struct/container locals derived from
    /// `param` surviving into a side effect.
    pub(super) fn struct_param_reads_precede_side_effects(&self, body: &[HirStmt], param: usize) -> bool {
        if super::returned_struct_free::has_defer(body)
            || super::returned_struct_free::has_transient_scope_control(body)
        {
            return false;
        }
        let store_free_prefix_ctx = CallTreeReadOnlyCtx {
            admitted: &self.call_tree_read_only_params,
            disjoint_mut_target: None,
        };
        let (ok, _, _) = self.stmts_reads_precede_side_effects(body, param, &store_free_prefix_ctx);
        ok
    }

    /// Whole-module greatest-fixed-point extension of the site-J leaf gate:
    /// a non-`mut` value-struct parameter may also be passed BARE to a direct
    /// call of another admitted plain free function (`at64(b, i)` inside
    /// `wrap_at64`, `_seek(s, i)` inside `_unit_at_marked`).
    ///
    /// Every function participating in the call tree must be store-free with
    /// respect to caller-visible memory: no `mut` parameters, no field or
    /// index-element stores (a local array may alias a global), no defer,
    /// transient-scope control, closures, or suspension, and only scalar/text/
    /// array field chains, pure builtin reads, plain local slot rebinds, and
    /// calls to other admitted functions. Such a call tree can only allocate
    /// fresh blocks and touch its own stack frames, so it can neither mutate
    /// an aliased original across a call nor let the parameter escape.
    pub(super) fn compute_call_tree_read_only_params(
        &self,
        functions: &[HirFunction],
        excluded: &dyn Fn(&str) -> bool,
    ) -> HashMap<String, Vec<Option<TypeId>>> {
        let mut by_name: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
        for func in functions {
            by_name.entry(func.name.as_str()).or_default().push(func);
        }
        let mut eligible: HashMap<&str, Vec<&HirFunction>> = HashMap::new();
        let mut admitted: HashMap<String, Vec<Option<TypeId>>> = HashMap::new();
        for (name, defs) in &by_name {
            let is_plain_free = super::array_move::borrow_summary_name_ok(name);
            let is_imm_self_method = !is_plain_free
                && !name.contains([':', '$'])
                && name.split('.').count() == 2
                && defs.len() == 1
                && defs[0]
                    .params
                    .first()
                    .is_some_and(|p| p.name == "self" && !p.is_mutable())
                && defs[0].params.iter().skip(1).all(|p| p.name != "self")
                && {
                    let owner = name.split('.').next().unwrap_or("");
                    !owner.is_empty() && self.trait_infos.is_none_or(|ti| !ti.contains_key(owner))
                };
            if (!is_plain_free && !is_imm_self_method) || excluded(name) {
                continue;
            }
            let nparams = defs[0].params.len();
            if defs.iter().any(|d| {
                d.params.len() != nparams
                    || !super::array_move::borrow_summary_def_ok(d)
                    || d.params
                        .iter()
                        .any(|p| p.is_mutable() || (is_plain_free && p.name == "self"))
                    || super::returned_struct_free::has_defer(&d.body)
                    || super::returned_struct_free::has_transient_scope_control(&d.body)
            }) {
                continue;
            }
            let flags: Vec<Option<TypeId>> = (0..nparams)
                .map(|i| {
                    let ty = defs[0].params[i].ty;
                    (self.copies_as_value_struct(ty) && defs.iter().all(|d| d.params[i].ty == ty)).then_some(ty)
                })
                .collect();
            eligible.insert(name, defs.clone());
            admitted.insert((*name).to_string(), flags);
        }
        loop {
            let updates: Vec<(String, Option<Vec<Option<TypeId>>>)> = {
                let ctx = CallTreeReadOnlyCtx {
                    admitted: &admitted,
                    disjoint_mut_target: None,
                };
                let mut updates = Vec::new();
                for (name, defs) in &eligible {
                    let Some(current) = admitted.get(*name) else {
                        continue;
                    };
                    // `usize::MAX` matches no local slot: this checks that the
                    // function as a whole performs no field, index-element, or
                    // global stores and calls only admitted store-free callees
                    // (including callees that take only scalars/text/arrays).
                    let store_free = defs
                        .iter()
                        .all(|d| d.body.iter().all(|s| self.leaf_stmt_ok(s, usize::MAX, Some(&ctx))));
                    if !store_free {
                        updates.push(((*name).to_string(), None));
                        continue;
                    }
                    let next: Vec<Option<TypeId>> = (0..current.len())
                        .map(|i| {
                            current[i].filter(|_| {
                                defs.iter()
                                    .all(|d| d.body.iter().all(|s| self.leaf_stmt_ok(s, i, Some(&ctx))))
                            })
                        })
                        .collect();
                    if next != *current {
                        updates.push(((*name).to_string(), Some(next)));
                    }
                }
                updates
            };
            if updates.is_empty() {
                break;
            }
            for (name, flags) in updates {
                match flags {
                    Some(flags) => {
                        admitted.insert(name, flags);
                    }
                    None => {
                        admitted.remove(&name);
                    }
                }
            }
        }
        admitted
    }

    /// True when `e` is an array literal whose elements are all fresh literals
    /// (scalars, strings, fresh struct/array/tuple literals, or scalar locals),
    /// so no external alias can share any value-struct element stored inside.
    pub(super) fn is_fresh_struct_array_literal(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Array(elems) => elems.iter().all(Self::is_fresh_value_literal),
            _ => false,
        }
    }

    fn is_fresh_value_literal(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::String(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Nil => true,
            HirExprKind::Local(_) => Self::is_pure_primitive_scalar(e.ty) || e.ty == TypeId::STRING,
            HirExprKind::StructInit { fields, .. } => fields.iter().all(Self::is_fresh_value_literal),
            HirExprKind::Array(elems) | HirExprKind::Tuple(elems) => {
                elems.iter().all(Self::is_fresh_value_literal)
            }
            _ => false,
        }
    }

    /// Resolve single-assignment, non-reassigned locals through `Local` chains
    /// to their underlying shared storage place (`FieldAccess` / `Global`,
    /// peeling outer `Index` wrappers), and identify single-assignment local
    /// arrays bound to fresh struct-array literals that never escape.
    fn compute_local_place_origins_and_fresh_arrays(
        &self,
        params: usize,
        body: &[HirStmt],
    ) -> (HashMap<usize, HirExpr>, HashSet<usize>) {
        let mut def_count: HashMap<usize, usize> = HashMap::new();
        let mut bound_exprs: HashMap<usize, Option<&HirExpr>> = HashMap::new();
        let mut for_iterable_local_uses: HashMap<usize, usize> = HashMap::new();

        super::returned_struct_free::visit_lists(body, &mut |list| {
            for stmt in list {
                match stmt {
                    HirStmt::Let { local_index, value, .. } => {
                        *def_count.entry(*local_index).or_insert(0) += 1;
                        bound_exprs.insert(*local_index, value.as_ref());
                    }
                    HirStmt::For {
                        pattern_local,
                        iterable,
                        ..
                    } => {
                        if let Some(p) = pattern_local {
                            *def_count.entry(*p).or_insert(0) += 1;
                            bound_exprs.insert(*p, None);
                        }
                        if let HirExprKind::Local(l) = &iterable.kind {
                            *for_iterable_local_uses.entry(*l).or_insert(0) += 1;
                        }
                    }
                    _ => {}
                }
            }
        });
        super::returned_struct_free::visit_exprs(body, &mut |e| {
            if let HirExprKind::LetIn { local_idx, value, .. } = &e.kind {
                *def_count.entry(*local_idx).or_insert(0) += 1;
                bound_exprs.insert(*local_idx, Some(value.as_ref()));
            }
        });

        let mut total_uses: HashMap<usize, usize> = HashMap::new();
        let mut uses_buf = Vec::new();
        for stmt in body {
            uses_buf.clear();
            super::array_move::collect_local_uses_stmt(stmt, &mut uses_buf);
            for l in &uses_buf {
                *total_uses.entry(*l).or_insert(0) += 1;
            }
        }

        let mut origins = HashMap::new();
        let mut fresh_arrays = HashSet::new();

        for (&l, &count) in &def_count {
            if l < params || count != 1 || super::array_move::stmts_assign_local(body, l) {
                continue;
            }
            let Some(Some(val)) = bound_exprs.get(&l) else {
                continue;
            };
            if !self.array_move_sites.captured_locals.contains(&l)
                && Self::is_fresh_struct_array_literal(val)
            {
                let uses = total_uses.get(&l).copied().unwrap_or(0);
                let iter_uses = for_iterable_local_uses.get(&l).copied().unwrap_or(0);
                if uses == 1 + iter_uses {
                    fresh_arrays.insert(l);
                }
            }
            let mut cur: &HirExpr = val;
            let mut seen = HashSet::new();
            seen.insert(l);
            loop {
                match &cur.kind {
                    HirExprKind::Local(next) => {
                        if *next >= params
                            && def_count.get(next) == Some(&1)
                            && !super::array_move::stmts_assign_local(body, *next)
                            && seen.insert(*next)
                        {
                            if let Some(Some(next_val)) = bound_exprs.get(next) {
                                cur = next_val;
                                continue;
                            }
                        }
                        break;
                    }
                    HirExprKind::Index { receiver, .. } => {
                        cur = receiver;
                    }
                    HirExprKind::FieldAccess { .. } | HirExprKind::Global(_) => {
                        origins.insert(l, cur.clone());
                        break;
                    }
                    _ => break,
                }
            }
        }

        (origins, fresh_arrays)
    }

    fn place_contains_index(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Index { .. } => true,
            HirExprKind::FieldAccess { receiver, .. } => Self::place_contains_index(receiver),
            _ => false,
        }
    }

    /// Nearest shareable `FieldAccess` ancestor of a field-read place `e`
    /// (e.g. `wrap.h` for `val m = wrap.h.s` where `wrap` is a value struct
    /// holding a shareable class ref `h: H`). Returns `None` when the only
    /// shareable ancestor is the `Local`/`Global` root (already checked via
    /// `place_storage_root`) or when no shareable ancestor exists.
    fn shareable_field_owner<'e>(&self, e: &'e HirExpr) -> Option<&'e HirExpr> {
        let mut cur = match &e.kind {
            HirExprKind::FieldAccess { receiver, .. } => receiver.as_ref(),
            _ => return None,
        };
        loop {
            match &cur.kind {
                HirExprKind::FieldAccess { receiver, .. } => {
                    if self.is_shareable_ref_type(cur.ty) {
                        return Some(cur);
                    }
                    cur = receiver;
                }
                _ => return None,
            }
        }
    }

    /// Site-G copy elision for `val v = <computed struct place>` (`val v = arr[i]`,
    /// `val v = s.f`, tuple/dict destructuring in a loop): when `v` is only
    /// read through scalar field chains, is never mutated or handed out
    /// anywhere in the function, and the source place's storage root is not
    /// mutated after the `Let`, reading `v.x` observes the same word with or
    /// without the private `AggregateCopy` (`rt_alloc`). The payload of an
    /// `Option` / `Result` place (`if val v = opt`, the name `opt.is_some()`
    /// narrows, a match arm) follows the same rule, see
    /// [`Self::payload_place_steady`]. A bare local binding (`val b = a`) keeps its copy so two struct locals never alias
    /// (`class_identity_kind_propagation.rs`).
    /// Bug: doc/08_tracking/bug/for_loop_struct_copy_per_iteration_alloc_2026-11-05.md
    fn plan_struct_copy_elided_lets(&self, params: usize, body: &[HirStmt]) -> HashSet<usize> {
        let mut out = HashSet::new();
        let summary = &self.borrow_summary;
        let ro = |callee: &str, pos: usize, nargs: usize| summary.reads_param_only(callee, pos, nargs);
        super::returned_struct_free::visit_lists(body, &mut |list| {
            if list.iter().any(super::array_move::is_bdd_example_start) {
                return;
            }
            for (i, stmt) in list.iter().enumerate() {
                let HirStmt::Let {
                    local_index,
                    ty,
                    value: Some(val),
                } = stmt
                else {
                    continue;
                };
                // The type test is cheap, the scans below read the whole body.
                if !self.copies_as_value_struct(*ty) {
                    continue;
                }
                let payload_of = payload_extraction_arg(val).filter(|arg| self.holds_struct_payload(arg.ty, *ty));
                if payload_of.is_none()
                    && !matches!(val.kind, HirExprKind::Index { .. } | HirExprKind::FieldAccess { .. })
                {
                    continue;
                }
                let only_leaf_reads = if payload_of.is_some() {
                    super::returned_struct_free::mentions_are_scalar_or_text_field_reads(body, *local_index)
                } else {
                    super::returned_struct_free::mentions_are_scalar_field_reads(body, *local_index)
                };
                if !only_leaf_reads {
                    continue;
                }
                let ex = super::array_move::EscapeExempt {
                    exprs: HashSet::new(),
                    let_stmt: Some(stmt as *const HirStmt),
                };
                if !super::array_move::local_never_mutated_or_escaping(body, *local_index, &ex) {
                    continue;
                }
                if let Some(place) = payload_of {
                    if self.payload_place_steady(params, body, &list[i + 1..], place, *local_index, *ty) {
                        out.insert(stmt as *const HirStmt as usize);
                    }
                    continue;
                }
                let Some(root) = super::array_move::place_storage_root(val) else {
                    continue;
                };
                let harmless = |e: &HirExpr| self.call_leaves_alone(e, &[(*ty, true)]);
                let ro = super::array_move::CallFacts {
                    reads_param_only: &ro,
                    harmless: &harmless,
                };
                let origin = match &root.kind {
                    HirExprKind::Local(l) => self.local_place_origins.get(l),
                    _ => None,
                };
                let root_captured = super::array_move::place_root_local_pub(root)
                    .is_some_and(|r| self.array_move_sites.captured_locals.contains(&r));
                let reaches = |ty: TypeId, target: TypeId| self.type_reaches(ty, target);
                let is_builtin_container = |ty: TypeId| self.is_builtin_container(ty);
                let global_reaches = |target: TypeId| self.global_may_reach_type(target);
                let is_shareable = |ty: TypeId| self.is_shareable_ref_type(ty);
                let origin_changed = origin.is_some_and(|orig| {
                    let orig_captured = super::array_move::place_root_local_pub(orig)
                        .is_some_and(|r| self.array_move_sites.captured_locals.contains(&r));
                    super::array_move::stmts_may_change_place_with_reaches(
                        &list[i + 1..],
                        orig,
                        ro,
                        orig_captured,
                        Some(&reaches),
                        Some(&is_builtin_container),
                        Some(&global_reaches),
                        Some(&is_shareable),
                    )
                });
                let shareable_owner_changed = self.shareable_field_owner(val).is_some_and(|owner| {
                    let owner_captured = super::array_move::place_root_local_pub(owner)
                        .is_some_and(|r| self.array_move_sites.captured_locals.contains(&r));
                    super::array_move::stmts_may_change_place_with_reaches(
                        &list[i + 1..],
                        owner,
                        ro,
                        owner_captured,
                        Some(&reaches),
                        Some(&is_builtin_container),
                        Some(&global_reaches),
                        Some(&is_shareable),
                    )
                });
                let index_elem_aliased_write = Self::place_contains_index(val) && {
                    let root_is_fresh = origin.is_none()
                        && (Self::is_fresh_struct_array_literal(root)
                            || matches!(root.kind, HirExprKind::Local(l) if self.fresh_non_escaping_array_locals.contains(&l)));
                    super::array_move::stmts_may_write_struct_via_alias(
                        &list[i + 1..],
                        origin.unwrap_or(root),
                        *ty,
                        None,
                        ro,
                        &reaches,
                        &is_builtin_container,
                        Some(&global_reaches),
                        Some(&is_shareable),
                        root_is_fresh,
                    )
                };
                if super::array_move::stmts_may_change_place_with_reaches(
                    &list[i + 1..],
                    root,
                    ro,
                    root_captured,
                    Some(&reaches),
                    Some(&is_builtin_container),
                    Some(&global_reaches),
                    Some(&is_shareable),
                ) || origin_changed
                    || shareable_owner_changed
                    || index_elem_aliased_write
                    || self.stmts_run_hidden_code(&list[i + 1..])
                {
                    continue;
                }
                out.insert(stmt as *const HirStmt as usize);
            }
        });
        out
    }

    /// True when `ty` is `Option<payload>`, `Result<payload, E>` or `payload?`
    /// (a `?` on a struct is a shared pointer type here).
    fn holds_struct_payload(&self, ty: TypeId, payload: TypeId) -> bool {
        if self.variant_tests_shadowed || self.option_payload_helpers_shadowed {
            return false;
        }
        match self.type_registry.and_then(|registry| registry.get(ty)) {
            Some(crate::hir::HirType::Pointer { inner, .. }) => *inner == payload,
            _ => self.wrapped_value_struct(ty).is_some_and(|shape| shape.payload == payload),
        }
    }

    /// True when the struct inside the `Option` / `Result` held in `place` stays
    /// the same block with the same words for as long as `bound` is read in
    /// `rest`, the statements after its `Let`. Up to the last mention of
    /// `bound`, no statement may
    ///
    /// * change `place` or a place it was read from (`if val v = opt` binds a
    ///   hidden subject to `opt` first): assigning `opt` can free the payload;
    /// * store into a `payload_ty` block, or into a list or dict slot that may
    ///   hold one, by any road: `s.f = 9` after `opt = Some(s)`, a method, a
    ///   closure, a call that gets or can reach such a block;
    /// * call code this function cannot see, unless `place` comes from a local
    ///   the release plan proved private (`wrapped_locals`: only fresh values
    ///   go in, nothing hands it out).
    ///
    /// An origin that is none of these known shapes keeps the copy.
    fn payload_place_steady(
        &self,
        params: usize,
        body: &[HirStmt],
        rest: &[HirStmt],
        place: &HirExpr,
        bound: usize,
        payload_ty: TypeId,
    ) -> bool {
        let live = rest
            .iter()
            .rposition(|s| super::array_move::count_mentions_stmt(s, bound) > 0)
            .map_or(0, |last| last + 1);
        let rest = &rest[..live];
        let summary = &self.borrow_summary;
        let reads = |callee: &str, pos: usize, nargs: usize| summary.reads_param_only(callee, pos, nargs);
        // Every slot on the way to the payload holds its type.
        let harmless = |e: &HirExpr| self.call_leaves_alone(e, &[(payload_ty, true)]);
        let ro = super::array_move::CallFacts {
            reads_param_only: &reads,
            harmless: &harmless,
        };
        let reaches = |ty: TypeId, target: TypeId| self.type_reaches(ty, target);
        let is_builtin_container = |ty: TypeId| self.is_builtin_container(ty);
        let global_reaches = |target: TypeId| self.global_may_reach_type(target);
        let is_shareable = |ty: TypeId| self.is_shareable_ref_type(ty);

        let mut seen = HashSet::new();
        let mut from = place;
        let private = loop {
            if let Some(arg) = payload_extraction_arg(from) {
                from = arg;
                continue;
            }
            let Some(root) = super::array_move::place_storage_root(from) else {
                return false;
            };
            let root_local = super::array_move::place_root_local_pub(root);
            let captured = root_local.is_some_and(|r| self.array_move_sites.captured_locals.contains(&r));
            if super::array_move::stmts_may_change_place_with_reaches(
                rest,
                root,
                ro,
                captured,
                Some(&reaches),
                Some(&is_builtin_container),
                Some(&global_reaches),
                Some(&is_shareable),
            ) {
                return false;
            }
            let Some(l) = root_local else {
                break false;
            };
            if !seen.insert(l) {
                return false;
            }
            let owned = self.struct_return_releases.wrapped_locals.contains(&l);
            if l < params || owned || super::array_move::stmts_assign_local(body, l) {
                break owned;
            }
            let Some(value) = super::returned_struct_free::find_bound_value(body, l) else {
                return false;
            };
            if payload_extraction_arg(value).is_some() || super::array_move::place_storage_root(value).is_some() {
                from = value;
            } else if matches!(value.kind, HirExprKind::Call { .. } | HirExprKind::If { .. } | HirExprKind::Nil) {
                break false;
            } else {
                return false;
            }
        };
        if !private && !self.stmts_call_nothing_unknown(rest) {
            return false;
        }

        let mut slot_store = false;
        super::returned_struct_free::visit_lists(rest, &mut |list| {
            slot_store |= list.iter().any(|s| {
                matches!(s, HirStmt::Assign { target, .. }
                    if matches!(target.kind, HirExprKind::Index { .. })
                        && (target.ty == payload_ty || reaches(target.ty, payload_ty)))
            });
        });
        // The payload seen as a field of its box: what may write a loop
        // element of `h.items` may write this block.
        let slot = HirExpr {
            kind: HirExprKind::FieldAccess {
                receiver: Box::new(HirExpr {
                    kind: place.kind.clone(),
                    ty: payload_ty,
                }),
                field_index: 0,
            },
            ty: payload_ty,
        };
        !slot_store
            && !super::array_move::stmts_may_write_struct_via_alias(
                rest,
                &slot,
                payload_ty,
                None,
                ro,
                &reaches,
                &is_builtin_container,
                Some(&global_reaches),
                None,
                false,
            )
    }

    /// True when `stmts` runs no code from outside this function: only runtime
    /// builtins, `Some` / `Ok` / `Err`, and methods of scalars, text and builtin
    /// containers that get no closure. Any other expression shape counts as a
    /// call.
    fn stmts_call_nothing_unknown(&self, stmts: &[HirStmt]) -> bool {
        let mut known = !self.stmts_run_hidden_code(stmts);
        super::returned_struct_free::visit_lists(stmts, &mut |list| {
            for stmt in list {
                known &= match stmt {
                    HirStmt::For { iterable, .. } => {
                        self.is_builtin_container(iterable.ty)
                            || matches!(iterable.kind, HirExprKind::BuiltinCall { .. })
                    }
                    HirStmt::InlineAsm { .. } => false,
                    _ => true,
                };
                for e in super::array_move::stmt_direct_exprs(stmt) {
                    known = known && self.expr_calls_nothing_unknown(e);
                }
            }
        });
        known
    }

    fn expr_calls_nothing_unknown(&self, e: &HirExpr) -> bool {
        let plain = |ty: TypeId| Self::is_pure_primitive_scalar(ty) || self.is_builtin_container(ty);
        let known = match &e.kind {
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::String(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Nil
            | HirExprKind::Local(_)
            | HirExprKind::Global(_)
            | HirExprKind::FieldAccess { .. }
            | HirExprKind::BuiltinCall { .. }
            | HirExprKind::Tuple(_)
            | HirExprKind::Array(_)
            | HirExprKind::Cast { .. }
            | HirExprKind::LetIn { .. }
            | HirExprKind::If { .. } => true,
            // Its statements are visited as a list of their own.
            HirExprKind::Block(_) => return true,
            // `stmts_run_hidden_code` judged the operands.
            HirExprKind::Binary { .. } | HirExprKind::Unary { .. } | HirExprKind::Index { .. } => true,
            HirExprKind::MethodCall { receiver, .. } => plain(receiver.ty),
            HirExprKind::Call { .. } => super::returned_struct_free::wrapper_ctor(e).is_some(),
            _ => false,
        };
        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        known && children.into_iter().all(|c| self.expr_calls_nothing_unknown(c))
    }

    /// True when `stmts` may run code of the program without a call of it in
    /// the text: a builtin that gets a function (`xs.map(bump)`), an operator
    /// (`k == j` runs `K.__eq__`), `print` or interpolation of a struct, an
    /// iterator, an index. Such code can write anything a global, a parameter
    /// or a closure reaches. Decided by type: only operands that hold nothing
    /// but scalars and text run no code, and a type this module does not know
    /// counts as one that does.
    /// Bug: doc/08_tracking/bug/db/seed_struct_read_in_place_across_hidden_call_2026-12-31.sdn
    pub(super) fn stmts_run_hidden_code(&self, stmts: &[HirStmt]) -> bool {
        let mut hidden = false;
        super::returned_struct_free::visit_lists(stmts, &mut |list| {
            for stmt in list {
                hidden |= match stmt {
                    HirStmt::For { iterable, .. } => {
                        !self.is_builtin_container(iterable.ty)
                            && !matches!(iterable.kind, HirExprKind::BuiltinCall { .. })
                    }
                    HirStmt::If { condition, .. }
                    | HirStmt::While { condition, .. }
                    | HirStmt::Assert { condition, .. }
                    | HirStmt::Assume { condition, .. }
                    | HirStmt::Admit { condition, .. } => !self.holds_only_plain_data(condition.ty),
                    HirStmt::InlineAsm { .. } => true,
                    _ => false,
                };
                for e in super::array_move::stmt_direct_exprs(stmt) {
                    hidden = hidden || self.expr_runs_hidden_code(e);
                }
            }
        });
        hidden
    }

    fn expr_runs_hidden_code(&self, e: &HirExpr) -> bool {
        let plain = |e: &HirExpr| self.holds_only_plain_data(e.ty);
        let hidden = match &e.kind {
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::String(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Nil
            | HirExprKind::Local(_)
            | HirExprKind::Global(_)
            | HirExprKind::FieldAccess { .. }
            | HirExprKind::Tuple(_)
            | HirExprKind::Array(_)
            | HirExprKind::ArrayRepeat { .. }
            | HirExprKind::Dict(_)
            | HirExprKind::StructInit { .. }
            | HirExprKind::LetIn { .. }
            // The alias analysis sees a call and judges it itself.
            | HirExprKind::Call { .. } => false,
            // Its statements are visited as a list of their own.
            HirExprKind::Block(_) => return false,
            // Constructing a closure runs no code; passing it to a builtin
            // (`xs.map(\q: ...)`) is caught by `MethodCall`, and invoking it
            // is judged as a `Call` by the alias analysis.
            HirExprKind::Lambda { .. } => return false,
            HirExprKind::If { condition, .. } => !plain(condition),
            HirExprKind::Binary { op, left, right } => {
                let nil = |e: &HirExpr| matches!(e.kind, HirExprKind::Nil);
                let equality = matches!(op, crate::hir::BinOp::Eq | crate::hir::BinOp::NotEq);
                let scalar_arith = matches!(
                    op,
                    crate::hir::BinOp::Add
                        | crate::hir::BinOp::Sub
                        | crate::hir::BinOp::Mul
                        | crate::hir::BinOp::Div
                        | crate::hir::BinOp::Mod
                        | crate::hir::BinOp::BitAnd
                        | crate::hir::BinOp::BitOr
                        | crate::hir::BinOp::BitXor
                        | crate::hir::BinOp::ShiftLeft
                        | crate::hir::BinOp::ShiftRight
                        | crate::hir::BinOp::Lt
                        | crate::hir::BinOp::Gt
                        | crate::hir::BinOp::LtEq
                        | crate::hir::BinOp::GtEq
                ) && ((Self::is_pure_primitive_scalar(left.ty)
                    && (plain(right) || right.ty == TypeId::ANY))
                    || (Self::is_pure_primitive_scalar(right.ty)
                        && (plain(left) || left.ty == TypeId::ANY)));
                let data = |e: &HirExpr| plain(e) || (equality && self.equality_runs_no_code(e.ty));
                !(scalar_arith || data(left) && data(right) || nil(left) || nil(right))
            }
            HirExprKind::Unary { operand, .. } => !plain(operand),
            HirExprKind::Cast { expr, target } => expr.ty != *target && !plain(expr),
            // A dict compares its keys.
            HirExprKind::Index { receiver, index } => {
                !self.is_builtin_container(receiver.ty) || !(plain(index) || self.equality_runs_no_code(index.ty))
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                // A method of a user type is a visible call. The first builtin
                // ones only move elements, the second compare them.
                let moves = matches!(method.as_str(), "len" | "is_empty" | "push" | "append" | "pop" | "clear");
                let compares = matches!(method.as_str(), "contains" | "contains_key" | "index_of" | "get");
                let compared = |ty: TypeId| self.holds_only_plain_data(ty) || self.equality_runs_no_code(ty);
                let data = |e: &HirExpr| {
                    plain(e)
                        || (moves && self.is_struct_value(e.ty))
                        || (compares && compared(e.ty))
                        || self.function_value_writes_nothing(e)
                };
                let elements = || match self.type_registry.and_then(|r| r.get(receiver.ty)) {
                    Some(crate::hir::HirType::Array { element, .. }) => compared(*element),
                    Some(crate::hir::HirType::Dict { key, .. }) => compared(*key),
                    _ => false,
                };
                !self.is_user_type(receiver.ty)
                    && (!args.iter().all(data) || !(plain(receiver) || moves || (compares && elements())))
            }
            HirExprKind::BuiltinCall { name, args } => {
                // Tag tests and payload reads of an Option, Result or enum.
                let tag_or_payload = matches!(
                    name.as_str(),
                    "rt_is_some"
                        | "rt_is_none"
                        | "rt_is_none_variant"
                        | "rt_is_present"
                        | "rt_enum_id"
                        | "rt_enum_discriminant"
                        | "rt_enum_check_variant"
                        | "rt_enum_payload"
                        | "rt_unwrap_or_self"
                        | "rt_unwrap_or_trap"
                        | "rt_value_is_nil"
                );
                !tag_or_payload && !args.iter().all(plain)
            }
            _ => true,
        };
        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        hidden || children.into_iter().any(|c| self.expr_runs_hidden_code(c))
    }

    /// `==` on an enum without payloads, or on a struct without an `__eq__` or
    /// `__ne__` of its own.
    fn equality_runs_no_code(&self, ty: TypeId) -> bool {
        match self.type_registry.and_then(|r| r.get(ty)) {
            Some(crate::hir::HirType::Enum { variants, .. }) => variants.iter().all(|(_, fields)| fields.is_none()),
            Some(crate::hir::HirType::Struct { .. }) => !self.has_user_eq_method(ty),
            _ => false,
        }
    }

    fn is_struct_value(&self, ty: TypeId) -> bool {
        matches!(
            self.type_registry.and_then(|r| r.get(ty)),
            Some(crate::hir::HirType::Struct { .. })
        )
    }

    /// A struct, class or user enum, whose methods are calls in the text.
    fn is_user_type(&self, ty: TypeId) -> bool {
        match self.type_registry.and_then(|r| r.get(ty)) {
            Some(crate::hir::HirType::Struct { .. }) => true,
            Some(crate::hir::HirType::Pointer { inner, .. }) => self.is_struct_value(*inner),
            Some(crate::hir::HirType::Enum { name, .. }) => !matches!(name.as_str(), "Option" | "Result"),
            _ => false,
        }
    }

    /// Scalars, text, and arrays, dicts, tuples, `Option` and `Result` of them.
    /// Not a function, `any`, an unknown type or anything with methods of its
    /// own.
    fn holds_only_plain_data(&self, ty: TypeId) -> bool {
        use crate::hir::HirType;
        if ty == TypeId::ANY || !ty.is_known() {
            return false;
        }
        if Self::is_pure_primitive_scalar(ty) || ty == TypeId::STRING || ty == TypeId::NIL {
            return true;
        }
        let plain = |ty: &TypeId| self.holds_only_plain_data(*ty);
        match self.type_registry.and_then(|r| r.get(ty)) {
            Some(HirType::String) => true,
            Some(HirType::Array { element, .. }) => plain(element),
            Some(HirType::Dict { key, value }) => plain(key) && plain(value),
            Some(HirType::Tuple(items)) => items.iter().all(plain),
            Some(HirType::Pointer { inner, .. }) => plain(inner),
            Some(HirType::Enum { name, variants, .. }) => {
                matches!(name.as_str(), "Option" | "Result")
                    && variants.iter().all(|(_, fields)| fields.iter().flatten().all(plain))
            }
            _ => false,
        }
    }

    fn scan_push_elided_expr(&self, e: &HirExpr, body: &[HirStmt], out: &mut HashSet<usize>) {
        if let HirExprKind::MethodCall {
            receiver, method, args, ..
        } = &e.kind
        {
            if matches!(method.as_str(), "push" | "append") && args.len() == 1 {
                let arg = &args[0];
                if let HirExprKind::Index { receiver: src_arr, .. } = &arg.kind {
                    let copy_ty = if arg.ty == TypeId::ANY {
                        self.type_registry
                            .and_then(|r| r.get_array_element(src_arr.ty))
                            .unwrap_or(arg.ty)
                    } else {
                        arg.ty
                    };
                    let scalar_value_struct = self.copies_as_value_struct(copy_ty)
                        && self
                            .type_registry
                            .is_some_and(|r| super::stored_array_copy::holds_no_buffer(r, copy_ty, 0));
                    if scalar_value_struct {
                        if let (Some(src_local), Some(recv_local)) = (
                            super::array_move::place_storage_root(arg).and_then(super::array_move::place_root_local_pub),
                            super::array_move::place_storage_root(receiver)
                                .and_then(super::array_move::place_root_local_pub),
                        ) {
                            if !self.array_move_sites.captured_locals.contains(&src_local)
                                && !self.array_move_sites.captured_locals.contains(&recv_local)
                            {
                                let may_be_value_struct = |ty: TypeId| self.may_copy_as_value_struct(ty);
                                let src_origin = match &src_arr.kind {
                                    HirExprKind::Local(l) => self.local_place_origins.get(l),
                                    _ => None,
                                };
                                let effective_src = src_origin.unwrap_or(src_arr);
                                let src_is_fresh = src_origin.is_none()
                                    && (Self::is_fresh_struct_array_literal(src_arr)
                                        || matches!(src_arr.kind, HirExprKind::Local(l) if self.fresh_non_escaping_array_locals.contains(&l)));
                                let summary = &self.borrow_summary;
                                let reads = |callee: &str, pos: usize, nargs: usize| {
                                    summary.reads_param_only(callee, pos, nargs)
                                };
                                let harmless = |e: &HirExpr| self.call_leaves_alone(e, &[(copy_ty, true)]);
                                let ro = super::array_move::CallFacts {
                                    reads_param_only: &reads,
                                    harmless: &harmless,
                                };
                                let reaches = |ty: TypeId, target: TypeId| self.type_reaches(ty, target);
                                let is_builtin_container = |ty: TypeId| self.is_builtin_container(ty);
                                let global_reaches = |target: TypeId| self.global_may_reach_type(target);
                                let is_shareable = |ty: TypeId| self.is_shareable_ref_type(ty);
                                let alias_or_hidden_write = super::array_move::stmts_may_write_struct_via_alias(
                                    body,
                                    effective_src,
                                    copy_ty,
                                    None,
                                    ro,
                                    &reaches,
                                    &is_builtin_container,
                                    Some(&global_reaches),
                                    Some(&is_shareable),
                                    src_is_fresh,
                                ) || (!src_is_fresh && self.stmts_run_hidden_code(body));
                                if !alias_or_hidden_write
                                    && !super::array_move::stmts_mutate_struct_elem_of_local(
                                        body,
                                        src_local,
                                        &may_be_value_struct,
                                    )
                                    && !super::array_move::stmts_mutate_struct_elem_of_local(
                                        body,
                                        recv_local,
                                        &may_be_value_struct,
                                    )
                                {
                                    out.insert(arg as *const HirExpr as usize);
                                }
                            }
                        }
                    }
                }
            }
        }
        match &e.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.scan_push_elided_stmts(stmts, body, out);
            }
            _ => {
                let mut children = Vec::new();
                super::array_move::expr_children(e, &mut children);
                for child in children {
                    self.scan_push_elided_expr(child, body, out);
                }
            }
        }
    }

    fn scan_push_elided_stmts(&self, stmts: &[HirStmt], body: &[HirStmt], out: &mut HashSet<usize>) {
        if stmts.iter().any(super::array_move::is_bdd_example_start) {
            return;
        }
        for stmt in stmts {
            for e in super::array_move::stmt_direct_exprs(stmt) {
                self.scan_push_elided_expr(e, body, out);
            }
            for list in super::array_move::child_stmt_lists(stmt) {
                self.scan_push_elided_stmts(list, body, out);
            }
        }
    }

    /// Elide `AggregateCopy` for unmutated pure-scalar value-struct `Index` args
    /// in `.push(keys[i])` / `.append(keys[i])` so dict-key identity survives.
    fn plan_struct_push_elided_args(&self, body: &[HirStmt]) -> HashSet<usize> {
        let mut out = HashSet::new();
        self.scan_push_elided_stmts(body, body, &mut out);
        out
    }

    pub(super) fn leaf_stmt_ok(&self, stmt: &HirStmt, param: usize, call_tree: Option<&CallTreeReadOnlyCtx<'_>>) -> bool {
        match stmt {
            HirStmt::Let { local_index, value, .. } => {
                *local_index != param && value.as_ref().is_none_or(|v| self.leaf_expr_ok(v, param, call_tree))
            }
            HirStmt::Assign { target, value } => {
                let disjoint_target = call_tree.and_then(|c| c.disjoint_mut_target);
                let target_ok = match &target.kind {
                    HirExprKind::Local(idx) => *idx != param,
                    HirExprKind::Index { receiver, index }
                        if call_tree.is_none()
                            || disjoint_target
                                .is_some_and(|pt| !self.mut_param_may_reach_struct_storage(receiver.ty, pt)) =>
                    {
                        matches!(receiver.kind, HirExprKind::Local(idx) if idx != param)
                            && self.is_builtin_operand(receiver.ty)
                            && self.is_builtin_operand(index.ty)
                            && self.leaf_expr_ok(index, param, call_tree)
                    }
                    HirExprKind::FieldAccess { receiver, .. }
                        if disjoint_target
                            .is_some_and(|pt| !self.mut_param_may_reach_struct_storage(receiver.ty, pt)) =>
                    {
                        matches!(receiver.kind, HirExprKind::Local(idx) if idx != param)
                    }
                    _ => false,
                };
                target_ok && self.leaf_expr_ok(value, param, call_tree)
            }
            HirStmt::Return(value) => value.as_ref().is_none_or(|v| self.leaf_expr_ok(v, param, call_tree)),
            HirStmt::Expr(e) => self.leaf_expr_ok(e, param, call_tree),
            HirStmt::If {
                condition,
                then_block,
                else_block,
                ..
            } => {
                self.leaf_expr_ok(condition, param, call_tree)
                    && then_block.iter().all(|s| self.leaf_stmt_ok(s, param, call_tree))
                    && else_block
                        .as_ref()
                        .is_none_or(|b| b.iter().all(|s| self.leaf_stmt_ok(s, param, call_tree)))
            }
            HirStmt::While { condition, body, .. } => {
                self.leaf_expr_ok(condition, param, call_tree)
                    && body.iter().all(|s| self.leaf_stmt_ok(s, param, call_tree))
            }
            HirStmt::Loop { body, .. } => body.iter().all(|s| self.leaf_stmt_ok(s, param, call_tree)),
            HirStmt::Break | HirStmt::Continue => true,
            _ => false,
        }
    }

    pub(super) fn leaf_expr_ok(&self, expr: &HirExpr, param: usize, call_tree: Option<&CallTreeReadOnlyCtx<'_>>) -> bool {
        match &expr.kind {
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::String(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Nil
            | HirExprKind::Global(_) => true,
            HirExprKind::Local(idx) => *idx != param,
            HirExprKind::FieldAccess { receiver, .. } => {
                if super::array_move::place_root_local_pub(receiver) == Some(param) {
                    !self.is_declared_value_type(expr.ty)
                } else {
                    self.leaf_expr_ok(receiver, param, call_tree)
                }
            }
            // Operators on a user type may dispatch to user code (operator
            // overloads, `__getitem__`, conversions): builtin operands only,
            // plus nil-tag comparisons (`x == nil` / `x != nil`) and bare
            // enum-variant checks (`x is E.V` / `x == E.V`), which lower
            // directly without invoking user code.
            HirExprKind::Binary { op, left, right } => {
                use crate::hir::BinOp;
                if self.is_builtin_operand(left.ty)
                    && self.is_builtin_operand(right.ty)
                    && self.leaf_expr_ok(left, param, call_tree)
                    && self.leaf_expr_ok(right, param, call_tree)
                {
                    return true;
                }
                if matches!(op, BinOp::Eq | BinOp::Is | BinOp::NotEq) {
                    let nil_other = if matches!(right.kind, HirExprKind::Nil) {
                        Some(left.as_ref())
                    } else if matches!(left.kind, HirExprKind::Nil) {
                        Some(right.as_ref())
                    } else {
                        None
                    };
                    if let Some(other) = nil_other {
                        if ((self.is_tagged_optional_slot(other.ty)
                            || matches!(other.ty, TypeId::F32 | TypeId::F64))
                            && self.leaf_expr_ok(other, param, call_tree))
                            || self
                                .exists_check_value_struct_subject(other)
                                .is_some_and(|subj| self.leaf_presence_arg_ok(subj, param, call_tree))
                        {
                            return true;
                        }
                    }
                }
                if matches!(op, BinOp::Is | BinOp::Eq) {
                    let rhs_variant = match &right.kind {
                        HirExprKind::Global(name) => Some(name.as_str()),
                        HirExprKind::Call { func, args } if *op == BinOp::Is && args.is_empty() => {
                            if let HirExprKind::Global(name) = &func.kind {
                                Some(name.as_str())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(gname) = rhs_variant {
                        let has_sep = gname.contains("::") || gname.contains('.');
                        let is_enum_rhs = has_sep
                            && self
                                .type_registry
                                .and_then(|tr| tr.get(right.ty))
                                .is_some_and(|ty| matches!(ty, crate::hir::HirType::Enum { .. }));
                        if is_enum_rhs && self.leaf_expr_ok(left, param, call_tree) {
                            return true;
                        }
                    }
                }
                false
            }
            HirExprKind::Unary { operand, .. } => {
                self.is_builtin_operand(operand.ty) && self.leaf_expr_ok(operand, param, call_tree)
            }
            HirExprKind::Cast { expr: inner, target } => {
                self.is_builtin_operand(inner.ty)
                    && self.is_builtin_operand(*target)
                    && self.leaf_expr_ok(inner, param, call_tree)
            }
            HirExprKind::Index { receiver, index } => {
                self.is_builtin_operand(receiver.ty)
                    && self.is_builtin_operand(index.ty)
                    && self.leaf_expr_ok(receiver, param, call_tree)
                    && self.leaf_expr_ok(index, param, call_tree)
            }
            HirExprKind::Tuple(items) | HirExprKind::Array(items) | HirExprKind::StructInit { fields: items, .. } => {
                items.iter().all(|e| self.leaf_expr_ok(e, param, call_tree))
            }
            HirExprKind::ArrayRepeat { value, count } => {
                self.leaf_expr_ok(value, param, call_tree) && self.leaf_expr_ok(count, param, call_tree)
            }
            HirExprKind::Dict(pairs) => pairs
                .iter()
                .all(|(k, v)| self.leaf_expr_ok(k, param, call_tree) && self.leaf_expr_ok(v, param, call_tree)),
            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.leaf_expr_ok(condition, param, call_tree)
                    && self.leaf_expr_ok(then_branch, param, call_tree)
                    && else_branch.as_ref().is_none_or(|e| self.leaf_expr_ok(e, param, call_tree))
            }
            HirExprKind::LetIn { local_idx, value, body } => {
                *local_idx != param
                    && self.leaf_expr_ok(value, param, call_tree)
                    && self.leaf_expr_ok(body, param, call_tree)
            }
            HirExprKind::Block(stmts) => stmts.iter().all(|s| self.leaf_stmt_ok(s, param, call_tree)),
            // Pure runtime reads of an enum box / string equality / array len (no user code, no store).
            // `rt_enum_payload` admits `match p.kind: case V(x): ..` payload
            // bindings (todo 1468). It is exact without the copy because
            // `AggregateCopy` deep-copies only declared value-struct fields
            // (`struct_deep_fields`): an enum word is the SAME shared pointer
            // in the caller's block and in the copy, so every payload read
            // through it is identical either way. (`rt_unwrap_or_self` is NOT
            // admitted: it returns a non-enum argument unchanged.) The argument itself
            // must still pass this gate, so a param-rooted chain ending in a
            // deep-copied value struct is still rejected.
            HirExprKind::BuiltinCall { name, args } => {
                matches!(
                    name.as_str(),
                    "rt_enum_check_variant"
                        | "rt_enum_discriminant"
                        | "rt_enum_id"
                        | "rt_enum_payload"
                        | "rt_is_some"
                        | "rt_is_none"
                        | "rt_is_none_variant"
                        | "rt_is_present"
                        | "rt_string_eq"
                        | "rt_array_len"
                        | "rt_value_is_array"
                        | "rt_panic"
                ) && args.iter().all(|a| {
                    if name == "rt_is_present" {
                        self.leaf_presence_arg_ok(a, param, call_tree)
                    } else {
                        self.leaf_expr_ok(a, param, call_tree)
                    }
                })
            }
            HirExprKind::MethodCall { receiver, method, args, .. } => {
                let builtin_receiver = receiver.ty == TypeId::STRING
                    || matches!(
                        self.type_registry.and_then(|r| r.get(receiver.ty)),
                        Some(crate::hir::HirType::Array { .. })
                    );
                let pure_builtin = builtin_receiver && Self::is_pure_builtin_read_method(method);
                let pure_opt_res = args.is_empty()
                    && match method.as_str() {
                        "is_some" => {
                            self.enum_has_variant_for_method_receiver(receiver.ty, "Some")
                                || self.receiver_is_builtin_result_or_option(receiver.ty, None)
                                || self.receiver_is_source_optional(receiver.ty, receiver.ty)
                        }
                        "is_none" => {
                            self.enum_has_variant_for_method_receiver(receiver.ty, "None")
                                || self.receiver_is_builtin_result_or_option(receiver.ty, None)
                                || self.receiver_is_source_optional(receiver.ty, receiver.ty)
                        }
                        "is_ok" | "is_err" => {
                            let variant = if method == "is_ok" { "Ok" } else { "Err" };
                            self.enum_has_variant_for_method_receiver(receiver.ty, variant)
                                || self.receiver_is_builtin_result_or_option(receiver.ty, None)
                        }
                        _ => false,
                    };
                if (pure_builtin || pure_opt_res)
                    && self.leaf_expr_ok(receiver, param, call_tree)
                    && args.iter().all(|a| self.leaf_expr_ok(a, param, call_tree))
                {
                    return true;
                }
                if let Some(target_ty) = call_tree.and_then(|c| c.disjoint_mut_target) {
                    let is_disjoint_array_push = matches!(method.as_str(), "push" | "append")
                        && matches!(receiver.kind, HirExprKind::Local(idx) if idx != param)
                        && matches!(
                            self.type_registry.and_then(|r| r.get(receiver.ty)),
                            Some(crate::hir::HirType::Array { .. })
                        )
                        && !self.mut_param_may_reach_struct_storage(receiver.ty, target_ty)
                        && args.iter().all(|a| self.leaf_expr_ok(a, param, call_tree));
                    if is_disjoint_array_push {
                        return true;
                    }
                }
                let Some(ctx) = call_tree else {
                    return false;
                };
                if self.is_declared_value_type(expr.ty) {
                    return false;
                }
                let is_concrete_type = self
                    .type_registry
                    .and_then(|r| r.get(receiver.ty))
                    .is_some_and(|ty| {
                        matches!(ty, crate::hir::HirType::Struct { .. })
                            || matches!(ty, crate::hir::HirType::Enum { name, .. } if !matches!(name.as_str(), "Option" | "Result"))
                    });
                let Some(owner_name) = is_concrete_type
                    .then(|| self.type_registry.and_then(|r| r.get_type_name(receiver.ty)))
                    .flatten()
                else {
                    return false;
                };
                let qualified = format!("{owner_name}.{method}");
                let Some(flags) = ctx.admitted.get(qualified.as_str()).filter(|f| f.len() == args.len() + 1) else {
                    return false;
                };
                let recv_ok = if matches!(receiver.kind, HirExprKind::Local(idx) if idx == param) {
                    flags[0] == Some(receiver.ty)
                } else {
                    self.leaf_expr_ok(receiver, param, call_tree)
                };
                recv_ok
                    && args.iter().enumerate().all(|(pos, a)| {
                        if matches!(a.kind, HirExprKind::Local(idx) if idx == param) {
                            flags[pos + 1] == Some(a.ty)
                        } else {
                            self.leaf_expr_ok(a, param, call_tree)
                        }
                    })
            }
            HirExprKind::Call { func, args } => {
                if !self.is_declared_value_type(expr.ty) {
                    if let HirExprKind::Global(callee) = &func.kind {
                        if !self.hir_functions_by_name.contains_key(callee.as_str())
                            && !self.imported_function_names.contains(callee.as_str())
                            && (super::stored_array_copy::is_wrap_ctor(func)
                                || self.is_pure_enum_variant_ctor(expr.ty, callee.as_str()))
                        {
                            return args.iter().all(|a| self.leaf_expr_ok(a, param, call_tree));
                        }
                    }
                }
                let Some(ctx) = call_tree else {
                    return false;
                };
                if self.is_declared_value_type(expr.ty) {
                    return false;
                }
                let HirExprKind::Global(callee) = &func.kind else {
                    return false;
                };
                let Some(flags) = ctx.admitted.get(callee.as_str()).filter(|f| f.len() == args.len()) else {
                    return false;
                };
                args.iter().enumerate().all(|(pos, a)| {
                    if matches!(a.kind, HirExprKind::Local(idx) if idx == param) {
                        flags[pos] == Some(a.ty)
                    } else {
                        self.leaf_expr_ok(a, param, call_tree)
                    }
                })
            }
            _ => false,
        }
    }

    /// True when `expr` is safe to inspect by a pure bool-returning presence
    /// probe (`rt_is_present` or `exists_check == Nil`) without an entry copy
    /// of `param`: the probe never stores, mutates, returns, or escapes the
    /// value, and reads only the runtime tag/header word.
    fn leaf_presence_arg_ok(
        &self,
        expr: &HirExpr,
        param: usize,
        call_tree: Option<&CallTreeReadOnlyCtx<'_>>,
    ) -> bool {
        match &expr.kind {
            HirExprKind::Local(idx) if *idx == param => true,
            HirExprKind::FieldAccess { receiver, .. } => {
                self.leaf_presence_arg_ok(receiver, param, call_tree)
            }
            HirExprKind::Index { receiver, index } => {
                self.is_builtin_operand(receiver.ty)
                    && self.is_builtin_operand(index.ty)
                    && self.leaf_presence_arg_ok(receiver, param, call_tree)
                    && self.leaf_expr_ok(index, param, call_tree)
            }
            _ => self.leaf_expr_ok(expr, param, call_tree),
        }
    }

    fn is_pure_enum_variant_ctor(&self, ty: TypeId, callee: &str) -> bool {
        let Some((_, variant_name)) = callee.rsplit_once("::").or_else(|| callee.rsplit_once('.')) else {
            return false;
        };
        matches!(
            self.type_registry.and_then(|r| r.get(ty)),
            Some(crate::hir::HirType::Enum { variants, .. })
                if variants.iter().any(|(name, _)| name == variant_name)
        )
    }


    fn is_declared_value_type(&self, ty: TypeId) -> bool {
        // `is_declared_value_type` must NOT strip `HirType::Pointer` via
        // `get_type_name`: an optional value-struct field `opt: Sub?` is a
        // pointer word that `AggregateCopy` does NOT deep-copy, matching
        // `copies_as_value_struct` and `struct_deep_fields`. Treating `Sub?`
        // as a value type forced `site_j_keeps_entry_copy` to copy the entire
        // struct (and leak its nested structs) whenever a callee inspected an
        // optional field with `is_some()` or `match`
        // (seed_struct_argument_copied_when_optional_field_read_2026-12-24).
        self.type_registry.is_some_and(|r| {
            matches!(r.get(ty), Some(crate::hir::HirType::Struct { .. }))
                && r.get_type_name(ty)
                    .is_some_and(|name| self.type_value_kinds.get(name) == Some(&true))
        })
    }

    /// Primitive scalar (not `any`), text, or array: no operator on it can
    /// run user code.
    fn is_builtin_operand(&self, ty: TypeId) -> bool {
        (ty.0 <= TypeId::CHAR.0 && ty != TypeId::ANY && ty != TypeId::VOID)
            || matches!(
                self.type_registry.and_then(|r| r.get(ty)),
                Some(crate::hir::HirType::Array { .. })
            )
    }

    /// Text/array methods that only read their receiver and run no user code.
    fn is_pure_builtin_read_method(method: &str) -> bool {
        matches!(
            method,
            "len"
                | "byte_len"
                | "is_empty"
                | "starts_with"
                | "ends_with"
                | "contains"
                | "index_of"
                | "byte_at"
                | "char_code_at"
                | "char_at"
        )
    }

    /// Set type registry reference for looking up unit type constraints
    pub fn with_type_registry(mut self, registry: &'a crate::hir::TypeRegistry) -> Self {
        self.type_registry = Some(registry);
        self.stored_array_reach_memo.borrow_mut().clear();
        self
    }

    /// Set trait infos reference for vtable slot resolution (static polymorphism)
    pub fn with_trait_infos(
        mut self,
        trait_infos: &'a std::collections::HashMap<String, crate::hir::HirTraitInfo>,
    ) -> Self {
        self.trait_infos = Some(trait_infos);
        self.stored_array_reach_memo.borrow_mut().clear();
        self
    }

    pub fn with_global_trait_impls(mut self, trait_impls: &'a std::collections::HashMap<String, Vec<String>>) -> Self {
        self.global_trait_impls = Some(trait_impls);
        self
    }

    /// Set the target push-return ABI: when true, `rt_array_push` (and the
    /// typed push family) returns the possibly realloc-moved array header
    /// (FAM freestanding C runtimes; see `Target::array_push_returns_header`),
    /// so push emissions must capture the call result as the post-grow array
    /// value. Defaults to false (canonical hosted bool-return, stable-header
    /// push ABI).
    /// Enable the S1 block-end `rt_array_free` emission (JIT lane only).
    pub fn with_block_array_release(mut self, enabled: bool) -> Self {
        self.block_array_release = enabled;
        self
    }

    /// Enable the returned-struct and literal-local `rt_free` releases
    /// (default on). The JIT sandbox turns them off: `rt_free` is not on its
    /// import allow-list, so any release would make the module uncompilable.
    pub fn with_struct_releases(mut self, enabled: bool) -> Self {
        self.struct_releases = enabled;
        self
    }

    /// Select the native array ABI supplied by `target_lowering_abi`.
    /// Hosted targets have the word lane, stable headers, and the runtime
    /// entry points used for capture copies and ownership-checked cleanup.
    pub fn with_native_array_abi(self, signed_word_lane: bool, array_push_returns_header: bool) -> Self {
        self.with_array_capture_snapshots(signed_word_lane && !array_push_returns_header)
            .with_signed_word_lane(signed_word_lane)
            .with_array_push_returns_header(array_push_returns_header)
    }

    pub(super) fn with_array_capture_snapshots(mut self, enabled: bool) -> Self {
        self.snapshot_captured_arrays = enabled;
        self
    }

    pub fn with_signed_word_lane(mut self, enabled: bool) -> Self {
        self.signed_word_lane = enabled;
        self
    }

    /// `ty` is exactly `[f64]` and the target runtime defines the packed
    /// `rt_typed_f64_*` lane. Hosted runtimes define it together with the
    /// `[i64]` word lane, so one flag gates both.
    pub(super) fn is_f64_lane_array(&self, ty: TypeId) -> bool {
        self.signed_word_lane
            && self
                .type_registry
                .and_then(|tr| tr.get(ty))
                .is_some_and(|ty| matches!(ty, crate::hir::HirType::Array { element, .. } if *element == TypeId::F64))
    }

    pub fn with_array_push_returns_header(mut self, returns_header: bool) -> Self {
        self.array_push_returns_header = returns_header;
        // FAM freestanding runtimes do not define the `[i64]` word lane.
        if returns_header {
            self.signed_word_lane = false;
        }
        self
    }

    /// Store a post-grow array header back into the pushed receiver's place
    /// (local slot, global, or field) after a push on a moving-header
    /// runtime. Non-place receivers (call results, temporaries) get no
    /// store-back: the fused `p.f = p.f.push(v)` form is already carried by
    /// the push expression's value, and a bare statement push on those
    /// shapes has no stable place to rebind.
    pub(super) fn store_array_push_receiver_back(&mut self, receiver: &HirExpr, value: VReg) -> MirLowerResult<()> {
        match &receiver.kind {
            HirExprKind::Local(local_index) => {
                let local_index = *local_index;
                self.with_func(|func, current_block| {
                    let addr = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::LocalAddr {
                        dest: addr,
                        local_index,
                    });
                    block.instructions.push(MirInst::Store {
                        addr,
                        value,
                        ty: receiver.ty,
                    });
                })
            }
            HirExprKind::Global(name) => {
                let global_name = name.clone();
                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::GlobalStore {
                        global_name,
                        value,
                        ty: receiver.ty,
                    });
                })
            }
            HirExprKind::FieldAccess { receiver: object, field_index } => {
                // Re-lower only side-effect-free object shapes (locals and
                // globals) for the store-back; anything fancier must use the
                // fused `p.f = p.f.push(v)` form.
                if !matches!(object.kind, HirExprKind::Local(_) | HirExprKind::Global(_)) {
                    return Ok(());
                }
                let object_reg = self.lower_expr(object)?;
                let field_index = *field_index;
                let byte_offset = (field_index as u32) * 8;
                let owner_name = self.field_owner_name(object, object.ty);
                self.with_func(|func, current_block| {
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::FieldSet {
                        object: object_reg,
                        owner_name,
                        // Mirrored from the assignment path: native-project
                        // lowering re-qualifies this authoritatively later.
                        owner_has_vtable: None,
                        byte_offset,
                        field_type: receiver.ty,
                        value,
                    });
                })
            }
            _ => Ok(()),
        }
    }

    /// Get vtable slot for a method on a trait
    /// Returns None if trait or method not found
    pub(super) fn get_vtable_slot(&self, trait_name: &str, method_name: &str) -> Option<u32> {
        self.trait_infos
            .and_then(|infos| infos.get(trait_name))
            .and_then(|info| info.get_vtable_slot(method_name))
    }

    /// Get method signature from a trait
    /// Returns param_types (excluding self) and return_type
    pub(super) fn get_trait_method_signature(
        &self,
        trait_name: &str,
        method_name: &str,
    ) -> Option<(Vec<crate::hir::TypeId>, crate::hir::TypeId)> {
        self.trait_infos
            .and_then(|infos| infos.get(trait_name))
            .and_then(|info| info.get_method(method_name))
            .map(|sig| (sig.param_types.clone(), sig.return_type))
    }

    /// Receiver-aware trait lookup for DispatchMode::Dynamic.
    ///
    /// A name-only trait match mis-lowers `e.name()` on a concrete class that
    /// merely SHARES a method name with some trait: the receiver has no
    /// vtable, so slot dispatch loads field data as a function pointer and
    /// segfaults (engine3d Engine3D delegation, 2026-07-03). Take the virtual
    /// path only when the receiver is statically the trait itself, is of
    /// unknown type, or actually implements a trait owning this method.
    /// Returns the sentinel slot [`crate::mir::DUCK_DISPATCH_UNSUPPORTED_SLOT`]
    /// when the call would go virtual through a trait that has NO recorded
    /// `impl Trait for Type` anywhere in the unit (duck-typing only, e.g.
    /// game2d's `App`/`GameBackend`): no constructor ever writes that vtable,
    /// so real slot dispatch would read field data as a function pointer and
    /// jump to garbage. Codegen lowers the sentinel to a named diagnostic +
    /// trap, so DEAD duck-typed sites cost nothing (unit stays JIT) and LIVE
    /// ones fail loudly instead of silently (bug
    /// jit_game2d_backend_method_dispatch_sigsegv_2026-07-02).
    /// Bare (undotted) owners in the unit that declare `method`, minus `exclude`.
    pub(super) fn method_owners(&self, method: &str, exclude: Option<&str>) -> Vec<&str> {
        let suffix = format!(".{method}");
        let mut owners: Vec<&str> = self
            .available_functions
            .iter()
            .filter_map(|name| name.strip_suffix(suffix.as_str()))
            .filter(|owner| !owner.contains('.') && Some(*owner) != exclude)
            .collect();
        owners.sort_unstable();
        owners.dedup();
        owners
    }

    /// Classes that provide EVERY method `trait_info` declares, whether or not
    /// they declare the trait. One that merely shares a method name is not one.
    pub(super) fn structural_trait_conformers(
        &self,
        trait_info: &crate::hir::HirTraitInfo,
        exclude: Option<&str>,
    ) -> Vec<String> {
        let Some(first) = trait_info.methods.keys().min() else {
            return Vec::new();
        };
        self.method_owners(first, exclude)
            .into_iter()
            .filter(|owner| {
                trait_info
                    .methods
                    .keys()
                    .all(|required| self.available_functions.contains(&format!("{owner}.{required}")))
            })
            .map(str::to_string)
            .collect()
    }

    /// Whether any type in the unit implements `trait_name` (and so carries
    /// its vtable).
    pub(super) fn trait_has_implementation(&self, trait_name: &str) -> bool {
        self.dependency_graph
            .get_implementations(trait_name)
            .is_some_and(|impls| !impls.is_empty())
    }

    pub(super) fn find_trait_for_method_on_receiver(
        &self,
        method_name: &str,
        receiver_type_name: Option<&str>,
        explicit_arg_count: usize,
    ) -> Option<(u32, Vec<crate::hir::TypeId>, crate::hir::TypeId, String)> {
        let infos = self.trait_infos?;
        let duck_dbg = std::env::var("SIMPLE_DEBUG_DUCK").is_ok();
        if duck_dbg {
            eprintln!(
                "[DUCK] fn-lookup method={} recv={:?} traits={:?} dep_impls={:?} local_impls={:?}",
                method_name,
                receiver_type_name,
                infos.keys().collect::<Vec<_>>(),
                infos
                    .keys()
                    .map(|t| (
                        t.as_str(),
                        self.dependency_graph
                            .get_implementations(t)
                            .map(|i| i.len())
                            .unwrap_or(0)
                    ))
                    .collect::<Vec<_>>(),
                self.local_trait_impls.keys().collect::<Vec<_>>()
            );
        }
        let trait_is_implemented = |trait_name: &str| {
            self.dependency_graph
                .get_implementations(trait_name)
                .is_some_and(|impls| !impls.is_empty())
        };
        let slot_for = |trait_name: &str, sig: &crate::hir::HirMethodSignature| {
            if trait_is_implemented(trait_name) {
                sig.vtable_slot
            } else {
                crate::mir::DUCK_DISPATCH_UNSUPPORTED_SLOT
            }
        };
        let Some(recv) = receiver_type_name else {
            // Unknown receiver type: name-based virtual dispatch.
            //
            // Do NOT take the first HashMap hit: iteration order is random per
            // process, so when several traits declare a same-named method the
            // winner used to be a coin flip. If an IMPL-LESS trait won, the
            // call lowered to the duck-dispatch sentinel and trapped at
            // runtime even though an implemented trait (whose vtable real
            // objects actually carry — only implemented traits ever get their
            // vtable written by a constructor) also declared the method.
            // Measured 6/12 pass vs 6/12 SIGILL on the same engine2d probe
            // before this fix (bug
            // jit_game2d_backend_method_dispatch_sigsegv_2026-07-02).
            // Prefer an implemented trait; tie-break lexicographically by
            // trait name so lowering is deterministic run to run.
            let mut best: Option<(&String, &crate::hir::HirMethodSignature)> = None;
            for (trait_name, info) in infos {
                if let Some(sig) = info.get_method(method_name) {
                    // Rust trait metadata excludes the implicit receiver, so
                    // its parameter count must equal the explicit call arity.
                    // This mirrors resolve_strategies.spl's +1 check on symbol
                    // signatures, which include the receiver at slot zero.
                    if sig.param_types.len() != explicit_arg_count {
                        continue;
                    }
                    let replace = match best {
                        None => true,
                        Some((best_name, _)) => {
                            let cand_impl = trait_is_implemented(trait_name);
                            let best_impl = trait_is_implemented(best_name);
                            (cand_impl && !best_impl) || (cand_impl == best_impl && trait_name < best_name)
                        }
                    };
                    if replace {
                        best = Some((trait_name, sig));
                    }
                }
            }
            if let Some((trait_name, sig)) = best {
                if duck_dbg {
                    eprintln!(
                        "[DUCK] path1 unknown-recv method={} matched_trait={} slot={} implemented={} SENTINEL={}",
                        method_name,
                        trait_name,
                        sig.vtable_slot,
                        trait_is_implemented(trait_name),
                        !trait_is_implemented(trait_name)
                    );
                }
                return Some((slot_for(trait_name, sig), sig.param_types.clone(), sig.return_type, trait_name.clone()));
            }
            return None;
        };
        // Receiver statically typed as the trait itself → virtual through it.
        if let Some(info) = infos.get(recv) {
            if let Some(sig) = info.get_method(method_name) {
                if sig.param_types.len() != explicit_arg_count {
                    return None;
                }
                if duck_dbg {
                    eprintln!(
                        "[DUCK] path2 recv-is-trait recv={} slot={} implemented={}",
                        recv,
                        sig.vtable_slot,
                        trait_is_implemented(recv)
                    );
                }
                // An explicitly trait-typed receiver already proves the ABI:
                // its authored trait declaration owns this slot even when
                // entry-closure pruning excludes every concrete impl from the
                // current native build. The impl-less sentinel is only for
                // UNKNOWN/duck-typed receivers, where no object ABI is known.
                return Some((sig.vtable_slot, sig.param_types.clone(), sig.return_type, recv.to_string()));
            }
        }
        // Concrete receiver with its own `Type.method` definition: devirtualize.
        // The static type is exact, so a direct call is always correct — and it
        // sidesteps JIT vtable dispatch, which SIGSEGVs for these units (bug
        // jit_game2d_backend_method_dispatch_sigsegv_2026-07-02: `b.init(...)`
        // on a statically-typed SoftwareBackend jumped through a bogus vtable).
        if self.available_functions.contains(&format!("{}.{}", recv, method_name)) {
            if duck_dbg {
                eprintln!("[DUCK] path3 devirtualize {}.{}", recv, method_name);
            }
            return None;
        }
        // Concrete receiver: virtual only via a trait it implements IN THIS
        // MODULE (e.g. inherited default trait methods with no concrete
        // definition). Cross-module (global) impls must NOT virtualize here:
        // the receiver's static type is exact, so the pre-existing direct
        // cross-module call is always correct, keeps the callee symbol
        // statically referenced (so --gc-sections cannot prune it), and
        // avoids vtable dispatch that faults in freestanding kernels (bug:
        // SimpleOS desktop fb-init triple-fault, regression from feeding
        // project-wide trait_impls into dependency_graph).
        for (trait_name, info) in infos {
            if let Some(sig) = info.get_method(method_name) {
                if sig.param_types.len() != explicit_arg_count {
                    continue;
                }
                let implements = self
                    .local_trait_impls
                    .get(trait_name)
                    .is_some_and(|impls| impls.contains(recv));
                if implements {
                    return Some((sig.vtable_slot, sig.param_types.clone(), sig.return_type, trait_name.clone()));
                }
            }
        }
        None
    }

    /// Get the current contract mode
    pub fn contract_mode(&self) -> ContractMode {
        self.contract_mode
    }

    /// Check if contracts should be emitted for the current function
    /// based on the contract mode and function visibility.
    pub(super) fn should_emit_contracts(&self) -> bool {
        match self.contract_mode {
            ContractMode::Off => false,
            ContractMode::Boundary => {
                // Only emit for public functions
                self.try_contract_ctx().map(|ctx| ctx.is_public).unwrap_or(false)
            }
            ContractMode::All | ContractMode::Test => true,
        }
    }

    /// Get current state for verification
    pub fn state(&self) -> &LowererState {
        &self.state
    }

    /// Transition from Idle to Lowering - explicit state transition
    pub(super) fn begin_function(&mut self, func: MirFunction, func_name: &str, is_public: bool) -> MirLowerResult<()> {
        match &self.state {
            LowererState::Idle => {
                self.state = LowererState::Lowering {
                    func,
                    current_block: BlockId(0),
                    loop_stack: Vec::new(),
                    contract_ctx: ContractContext {
                        old_captures: HashMap::new(),
                        old_expr_map: HashMap::new(),
                        return_value: None,
                        func_name: func_name.to_string(),
                        is_public,
                    },
                    defer_stack: Vec::new(),
                };
                Ok(())
            }
            LowererState::Lowering { .. } => Err(MirLowerError::InvalidState {
                expected: "Idle".to_string(),
                found: "Lowering".to_string(),
            }),
        }
    }

    /// Get contract context (returns error if idle)
    pub(super) fn try_contract_ctx(&self) -> MirLowerResult<&ContractContext> {
        match &self.state {
            LowererState::Lowering { contract_ctx, .. } => Ok(contract_ctx),
            LowererState::Idle => Err(MirLowerError::InvalidState {
                expected: "Lowering".to_string(),
                found: "Idle".to_string(),
            }),
        }
    }

    /// Get mutable contract context (returns error if idle)
    pub(super) fn try_contract_ctx_mut(&mut self) -> MirLowerResult<&mut ContractContext> {
        match &mut self.state {
            LowererState::Lowering { contract_ctx, .. } => Ok(contract_ctx),
            LowererState::Idle => Err(MirLowerError::InvalidState {
                expected: "Lowering".to_string(),
                found: "Idle".to_string(),
            }),
        }
    }

    /// Transition from Lowering to Idle - explicit state transition
    pub(super) fn end_function(&mut self) -> MirLowerResult<MirFunction> {
        match std::mem::replace(&mut self.state, LowererState::Idle) {
            LowererState::Lowering { mut func, .. } => {
                if !self.object_token_addresses.is_empty() {
                    // LocalAddr uses the combined [implicit slots, params, locals]
                    // space. Keep the implicit prefix unchanged as slots are added.
                    let implicit = crate::codegen::shared::implicit_local_param_slots(&func);
                    let mut slots = HashMap::new();
                    for (owner, addresses) in std::mem::take(&mut self.object_token_addresses) {
                        let slot = implicit + func.params.len() + func.locals.len();
                        func.locals.push(MirLocal {
                            name: format!("$obj_unscoped_{owner}"),
                            ty: TypeId::I64,
                            kind: LocalKind::Local,
                            is_ghost: false,
                        });
                        slots.extend(addresses.into_iter().map(|addr| (addr, slot)));
                    }
                    for inst in func.blocks.iter_mut().flat_map(|block| &mut block.instructions) {
                        if let MirInst::LocalAddr { dest, local_index } = inst {
                            if let Some(&slot) = slots.get(dest) {
                                *local_index = slot;
                            }
                        }
                    }
                }
                Ok(func)
            }
            LowererState::Idle => Err(MirLowerError::InvalidState {
                expected: "Lowering".to_string(),
                found: "Idle".to_string(),
            }),
        }
    }

    /// Get mutable access to current function (requires Lowering state)
    pub(super) fn with_func<T>(&mut self, f: impl FnOnce(&mut MirFunction, BlockId) -> T) -> MirLowerResult<T> {
        match &mut self.state {
            LowererState::Lowering {
                func, current_block, ..
            } => Ok(f(func, *current_block)),
            LowererState::Idle => Err(MirLowerError::InvalidState {
                expected: "Lowering".to_string(),
                found: "Idle".to_string(),
            }),
        }
    }

    /// True when a DECLARED slot type stores a tagged `RuntimeValue` rather
    /// than a raw machine scalar.
    ///
    /// `TypeId::ANY` is the obvious case. The one this exists for is a
    /// nullable scalar `T?`, which HIR lowers to `HirType::Pointer { inner: T }`
    /// (see `hir/lower/option_pattern_shape_diag.rs`). Its slot must be able to
    /// hold tagged nil (`3`), so it is a tagged-value slot exactly like `ANY` —
    /// but every boxing guard in MIR lowering used to test `== TypeId::ANY`
    /// only, so `val x: i64? = 42` stored the RAW word 42. `42 & 7 == 2` is
    /// `TAG_FLOAT`, so `rt_to_string` re-read it as an inline f64 and printed
    /// the denormal `~2.08e-322`; `return 7` from `-> i64?` gave `7 & 7 == 7`,
    /// no valid tag at all, printing `<value:0x7>`. Neither `!` nor `??` could
    /// see the corruption because the word was non-nil.
    /// Bug: `doc/08_tracking/bug/jit_optional_i64_payload_reinterpreted_2026-08-17.md`.
    ///
    /// `Any?` (`Pointer { inner: ANY }`) is the same case one level out: the
    /// slot must hold either tagged nil or a tagged `RuntimeValue`, so a raw
    /// scalar stored into it needs boxing exactly as for plain `ANY`. Before
    /// this arm accepted `inner == ANY`, `fn g() -> Any?: 7` returned the RAW
    /// word 7 and printed `<value:0x7>`, while the non-optional `-> Any` was
    /// correct. Only `Pointer{ANY}` is added; `Text?`, `list?` and other
    /// already-tagged inners are unaffected, and no double-boxing is possible
    /// because boxing only fires when the VALUE's static type is a raw scalar.
    pub(super) fn slot_holds_tagged_value(&self, ty: TypeId) -> bool {
        if ty == TypeId::ANY {
            return true;
        }
        match self.type_registry.and_then(|tr| tr.get(ty)) {
            Some(crate::hir::HirType::Pointer { inner, .. })
                if Self::is_raw_scalar_type(*inner) || *inner == TypeId::ANY =>
            {
                true
            }
            Some(crate::hir::HirType::Enum { name, variants, .. }) if name.as_str() == "Option" => variants
                .iter()
                .find(|(variant, _)| variant == "Some")
                .and_then(|(_, fields)| fields.as_deref()?.first().copied())
                .is_some_and(|inner| Self::is_raw_scalar_type(inner) || inner == TypeId::ANY),
            _ => false,
        }
    }

    /// `slot_holds_tagged_value`, plus the generic-enum optional form
    /// `Option<T>` (an explicit annotation on a local/field/return resolves to
    /// `HirType::Enum { name: "Option", .. }` rather than the `T?` Pointer
    /// form). Both hold a BoxInt-tagged payload, so `rt_unwrap_or_self` results
    /// typed as a raw scalar must be unboxed for either representation.
    pub(super) fn slot_holds_tagged_optional(&self, ty: TypeId) -> bool {
        self.slot_holds_tagged_value(ty)
            || matches!(
                self.type_registry.and_then(|tr| tr.get(ty)),
                Some(crate::hir::HirType::Enum { name, .. }) if name.as_str() == "Option"
            )
    }

    /// Primitive types whose machine representation is a raw (untagged) word.
    pub(super) fn is_raw_scalar_type(ty: TypeId) -> bool {
        matches!(
            ty,
            TypeId::BOOL
                | TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::F32
                | TypeId::F64
        )
    }

    /// The declared type of field `index` of a struct or class receiver.
    pub(super) fn declared_field_type(&self, receiver_ty: TypeId, index: usize) -> Option<TypeId> {
        let registry = self.type_registry?;
        let owner = match registry.get(receiver_ty)? {
            crate::hir::HirType::Pointer { inner, .. } => registry.get(*inner)?,
            owner => owner,
        };
        match owner {
            crate::hir::HirType::Struct { fields, .. } => fields.get(index).map(|(_, ty)| *ty),
            _ => None,
        }
    }

    /// Box a raw scalar `value` (of static type `value_ty`) into a tagged
    /// `RuntimeValue` when `declared_ty` is a tagged-value slot; otherwise
    /// return `value` unchanged. Consolidates the int / u64 / float / bool
    /// boxing choice that was previously open-coded at each call site.
    pub(super) fn box_scalar_for_tagged_slot(
        &mut self,
        declared_ty: TypeId,
        value_ty: TypeId,
        value: VReg,
    ) -> MirLowerResult<VReg> {
        if !self.slot_holds_tagged_value(declared_ty) {
            return Ok(value);
        }
        if let Some(boxed) = self.box_int_for_optional_float(declared_ty, value_ty, value)? {
            return Ok(boxed);
        }
        if self.is_optional_any(declared_ty) && self.is_f64_optional_type(value_ty) {
            return Ok(self.f64_option_some_as_tagged_float(value, false, true, false, false)?.0);
        }
        match value_ty {
            // Bool goes through `rt_value_bool`, not `BoxInt` -- see the note in
            // lowering_expr_call.rs::box_arg_for_any_param.
            TypeId::BOOL => self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(boxed),
                    target: CallTarget::from_name("rt_value_bool"),
                    args: vec![value],
                });
                boxed
            }),
            TypeId::U64 => self.box_u64_runtime_value(value),
            TypeId::F32 | TypeId::F64 => self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::BoxFloat { dest: boxed, value });
                boxed
            }),
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 => {
                let value = match self.optional_narrow_int_inner(declared_ty) {
                    Some(inner_ty) => self.narrow_int_for_return(inner_ty, value_ty, value)?,
                    None => value,
                };
                self.with_func(|func, current_block| {
                    let boxed = func.new_vreg();
                    func.block_mut(current_block)
                        .unwrap()
                        .instructions
                        .push(MirInst::BoxInt { dest: boxed, value });
                    boxed
                })
            }
            _ => Ok(value),
        }
    }

    /// An integer, or an optional integer, stored into an `f64?` / `f32?` is
    /// the same number as a float; nil stays nil. The readers of such a slot
    /// take the word for a float, so an integer tag read as 0.0.
    /// `None` for every other pair of types.
    /// seed_int_into_optional_float_reads_zero_2026-12-23
    pub(super) fn box_int_for_optional_float(
        &mut self,
        declared_ty: TypeId,
        value_ty: TypeId,
        value: VReg,
    ) -> MirLowerResult<Option<VReg>> {
        let Some(registry) = self.type_registry else {
            return Ok(None);
        };
        let to_ty = match registry.get(declared_ty) {
            Some(crate::hir::HirType::Pointer { inner, .. }) if matches!(*inner, TypeId::F32 | TypeId::F64) => *inner,
            Some(crate::hir::HirType::Enum { name, variants, .. }) if name == "Option" => {
                match variants
                    .iter()
                    .find(|(variant, _)| variant == "Some")
                    .and_then(|(_, fields)| fields.as_deref()?.first().copied())
                {
                    Some(inner) if matches!(inner, TypeId::F32 | TypeId::F64) => inner,
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        let optional_int = match registry.get(value_ty) {
            Some(crate::hir::HirType::Pointer { inner, .. }) => Some(*inner),
            Some(crate::hir::HirType::Enum { name, variants, .. }) if name == "Option" => variants
                .iter()
                .find(|(variant, _)| variant == "Some")
                .and_then(|(_, fields)| fields.as_deref()?.first().copied()),
            _ => None,
        }
        .filter(|inner| self.is_int_hir_type(*inner));

        let Some(inner) = optional_int else {
            if !self.is_int_hir_type(value_ty) {
                return Ok(None);
            }
            return self.box_int_as_float(value, value_ty, to_ty).map(Some);
        };
        let is_none = self.call_with_one_arg("rt_is_none", value)?;
        let payload = self.call_with_one_arg("rt_unwrap_or_self", value)?;
        let from_ty = if inner == TypeId::U64 { TypeId::U64 } else { TypeId::I64 };
        let raw = self.unbox_scalar_for_raw_slot(from_ty, TypeId::ANY, payload)?;
        let boxed = self.box_int_as_float(raw, from_ty, to_ty)?;
        let nil = self.lower_nil_expr()?;
        self.lower_select_from_regs(is_none, nil, boxed, TypeId::ANY).map(Some)
    }

    fn box_int_as_float(&mut self, source: VReg, from_ty: TypeId, to_ty: TypeId) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let number = func.new_vreg();
            let boxed = func.new_vreg();
            let instructions = &mut func.block_mut(current_block).unwrap().instructions;
            instructions.push(MirInst::Cast {
                dest: number,
                source,
                from_ty,
                to_ty,
            });
            instructions.push(MirInst::BoxFloat {
                dest: boxed,
                value: number,
            });
            boxed
        })
    }

    fn call_with_one_arg(&mut self, name: &str, arg: VReg) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name(name),
                args: vec![arg],
            });
            dest
        })
    }

    /// Exact mirror of `box_scalar_for_tagged_slot`: recover a RAW scalar from a
    /// tagged `RuntimeValue` when the DECLARED slot is a raw scalar but the
    /// value's static type is a tagged-value slot (`ANY`, or `T?` over a
    /// scalar).
    ///
    /// Without this, `fn f(l: list, i: i64) -> i64: return l[i] & 0xFF` returned
    /// the TAGGED word: `l[i]` is `ANY` (a `list` is `Array{element: ANY}`), so
    /// the ANY-binop path re-boxes its result by design, and the return slot —
    /// declared `i64`, hence raw — received `10 << 3 == 80`. `.len()` on the
    /// same array was fine, which is exactly why this class reads as a silently
    /// wrong number rather than a crash.
    /// Bug: `doc/08_tracking/bug/untyped_list_element_read_seed_rootcause_2026-07-30.md`.
    /// The slot type an expression statement's value flows into if it is a
    /// tail: the enclosing block EXPRESSION's type when one is being lowered
    /// in the current function, otherwise the function's return type.
    pub(super) fn expr_stmt_tail_ty(&mut self) -> MirLowerResult<TypeId> {
        let (name, ret) = self.with_func(|func, _| (func.name.clone(), func.return_type))?;
        Ok(match &self.block_expr_tail {
            Some((owner, ty)) if *owner == name => *ty,
            _ => ret,
        })
    }

    /// Lower a branch/logical condition to a RAW truth word (zero = false).
    ///
    /// `Branch`, `and`/`or` and `not` test the machine word directly. An
    /// `ANY`-typed condition — e.g. a generic field `Pair<_, bool>.second` —
    /// holds a TAGGED value, where `false` and `nil` are non-zero words, so
    /// `if pair.second:` was always taken under the JIT while the interpreter
    /// read it as false (h1_client's `read.second or ...` broke every https
    /// fetch). Decode through `rt_value_truthy`, the interpreter's semantics.
    pub(super) fn lower_condition_expr(&mut self, condition: &HirExpr) -> MirLowerResult<VReg> {
        let reg = self.lower_expr(condition)?;
        if condition.ty != TypeId::ANY {
            return Ok(reg);
        }
        self.unbox_scalar_for_raw_slot(TypeId::BOOL, TypeId::ANY, reg)
    }

    /// The numeric value of an integer literal (or its negation) — the only
    /// integer forms `float_slot_from_int_literal` rewrites.
    pub(super) fn int_literal_value(expr: &HirExpr) -> Option<i64> {
        match &expr.kind {
            HirExprKind::Integer(n) => Some(*n),
            HirExprKind::Unary {
                op: crate::hir::UnaryOp::Neg,
                operand,
            } => match operand.kind {
                HirExprKind::Integer(n) => Some(n.wrapping_neg()),
                _ => None,
            },
            _ => None,
        }
    }

    /// An integer literal flowing into a DECLARED `f32`/`f64` slot (call
    /// argument, annotated binding, assignment, `return`, function tail,
    /// struct field) is a float constant. HIR types the literal `i64`, so it
    /// lowered to `ConstInt 3` and codegen moved those raw bits into the f64
    /// slot: `fn takef(x: f64) -> f64: x * 2.0` / `takef(3)` printed the
    /// denormal 3e-323 under `simple run` (the JIT lane). Mirrors the
    /// pure-Simple MIR fix `lower_int_literal_for_float_slot` (PR #7416).
    /// Returns `value` unchanged when the slot or the expression does not match.
    pub(super) fn float_slot_from_int_literal(
        &mut self,
        declared_ty: TypeId,
        value_expr: &HirExpr,
        value: VReg,
    ) -> MirLowerResult<VReg> {
        if !matches!(declared_ty, TypeId::F32 | TypeId::F64) {
            return Ok(value);
        }
        // HIR wraps a numeric initializer whose type differs from an explicit
        // annotation in `Cast { target: declared }` (e0767613532), so
        // `val y: f64 = 3` arrives as `Cast(Integer 3)`; see through it.
        let value_expr = match &value_expr.kind {
            HirExprKind::Cast { expr, target } if *target == declared_ty => expr.as_ref(),
            _ => value_expr,
        };
        match Self::int_literal_value(value_expr) {
            Some(n) => self.lower_float_expr(n as f64),
            None => Ok(value),
        }
    }

    /// Convert a raw float to the width of the raw float slot it is assigned
    /// to, returning the value and the type its store must carry. `f32_slot =
    /// f32 + 1.5` has an F64 right side: storing it as F64 wrote 8 bytes into a
    /// 4-byte slot on LLVM, and into a module global on every backend.
    /// Anything but an f32/f64 width mismatch is returned unchanged.
    /// doc/08_tracking/bug/float_slot_assign_width_mismatch_2026-12-22.md
    pub(super) fn convert_float_for_slot(
        &mut self,
        slot_ty: TypeId,
        value_ty: TypeId,
        value: VReg,
    ) -> MirLowerResult<(VReg, TypeId)> {
        if !matches!((slot_ty, value_ty), (TypeId::F32, TypeId::F64) | (TypeId::F64, TypeId::F32)) {
            return Ok((value, value_ty));
        }
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                dest,
                source: value,
                from_ty: value_ty,
                to_ty: slot_ty,
            });
            (dest, slot_ty)
        })
    }

    pub(super) fn unbox_scalar_for_raw_slot(
        &mut self,
        declared_ty: TypeId,
        value_ty: TypeId,
        value: VReg,
    ) -> MirLowerResult<VReg> {
        // `if x != nil: x` of an `Option<bool>`: the box of a present false is a
        // true word, its payload is not.
        let is_option = matches!(self.type_registry.and_then(|tr| tr.get(value_ty)),
            Some(crate::hir::HirType::Enum { name, .. }) if name == "Option");
        let value = if is_option && Self::is_raw_scalar_type(declared_ty) {
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_unwrap_or_self"),
                    args: vec![value],
                });
                dest
            })?
        } else if !self.slot_holds_tagged_value(value_ty) {
            return Ok(value);
        } else {
            value
        };
        match declared_ty {
            // Bool is tagged through `rt_value_bool`, not `BoxInt`, so
            // `UnboxInt` is not its inverse. Without this arm a tagged FALSE
            // (a non-zero word) flowed raw into a `-> bool` return / bool local
            // and read as true under the JIT: `fn f(v: any) -> bool: v` with
            // `v = false` returned true (llm_caret claude_cli `_json_bool`).
            TypeId::BOOL => self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_value_truthy"),
                    args: vec![value],
                });
                dest
            }),
            TypeId::U64 => self.unbox_u64_runtime_value(value),
            TypeId::F32 | TypeId::F64 if value_ty == TypeId::ANY => {
                let bits = if declared_ty == TypeId::F32 { -32 } else { -64 };
                self.with_func(|func, current_block| {
                    let bits_reg = func.new_vreg();
                    let boxed = func.new_vreg();
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt {
                        dest: bits_reg,
                        value: bits,
                    });
                    block.instructions.push(MirInst::Call {
                        dest: Some(boxed),
                        target: CallTarget::from_name("rt_any_cast_float_checked"),
                        args: vec![value, bits_reg],
                    });
                    block.instructions.push(MirInst::UnboxFloat { dest, value: boxed });
                    dest
                })
            }
            TypeId::F32 | TypeId::F64 => self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::UnboxFloat { dest, value });
                dest
            }),
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 => self
                .with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block)
                        .unwrap()
                        .instructions
                        .push(MirInst::UnboxInt { dest, value });
                    dest
                }),
            _ => Ok(value),
        }
    }

    /// A statically integer HIR type: its MIR value is a RAW integer.
    pub(super) fn is_int_hir_type(&self, ty: TypeId) -> bool {
        matches!(
            ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
        ) || self
            .type_registry
            .is_some_and(|tr| matches!(tr.get(ty), Some(crate::hir::HirType::Int { .. })))
    }

    /// Whether `receiver_ty` is an array, tuple or text (behind any pointers):
    /// an index into it is a position, not a key.
    pub(super) fn is_indexed_by_position(&self, mut receiver_ty: TypeId) -> bool {
        use crate::hir::HirType;
        let Some(registry) = self.type_registry else {
            return receiver_ty == TypeId::STRING;
        };
        while let Some(HirType::Pointer { inner, .. }) = registry.get(receiver_ty) {
            if *inner == receiver_ty {
                return false;
            }
            receiver_ty = *inner;
        }
        receiver_ty == TypeId::STRING
            || matches!(
                registry.get(receiver_ty),
                Some(HirType::Array { .. } | HirType::Tuple(_) | HirType::LabeledTuple(_) | HirType::String)
            )
    }

    /// `index` as a position. Runtimes read a position as signed, and -1 is the
    /// last element; a u64 has no negative values. So a u64 of 2^60 and more
    /// becomes some value from 2^56 to 2^60 - 1: past the end of every array,
    /// and still a plain tagged integer. Smaller values stay as they are.
    pub(super) fn position_of_index(&mut self, index: &HirExpr, ty: TypeId, reg: VReg) -> MirLowerResult<VReg> {
        if ty != TypeId::U64 || matches!(index.kind, HirExprKind::Integer(0..=0xFFF_FFFF_FFFF_FFFF)) {
            return Ok(reg);
        }
        self.with_func(|func, current_block| {
            let [below, low, four, moved, high, top, position] = std::array::from_fn(|_| func.new_vreg());
            let binop = |dest, op, left, right| MirInst::BinOp { dest, op, left, right };
            func.block_mut(current_block).unwrap().instructions.extend([
                MirInst::ConstInt { dest: below, value: (1 << 60) - 1 },
                binop(low, BinOp::BitAnd, reg, below),
                MirInst::ConstInt { dest: four, value: 4 },
                binop(moved, BinOp::ShiftRight, reg, four),
                // The mask makes a signed and an unsigned shift the same.
                MirInst::ConstInt { dest: high, value: 0xF << 56 },
                binop(top, BinOp::BitAnd, moved, high),
                binop(position, BinOp::BitOr, low, top),
            ]);
            position
        })
    }

    /// Stamp a `u64` index VReg with `TypeId::U64` via an identity `MirInst::Cast`
    /// (zero machine instructions in Cranelift and LLVM).
    ///
    /// Inlined array readers and writers dispatch unsigned bounds checks on
    /// `vreg_types[index]`, whereas `ConstInt` (e.g. `18446744073709551615u64`),
    /// constant-folded `BinOp`s (`0u64 - 1u64`), and opaque call results do not
    /// carry `TypeId::U64` in `build_vreg_types`. Stamping here guarantees the
    /// backend uses `UnsignedLessThan` / `icmp ult` for every `u64` index without
    /// emitting `position_of_index`'s 4-instruction bit-twiddle.
    /// Bug: seed_u64_index_costs_four_instructions_per_loop_turn_2026-12-24
    pub(super) fn stamp_unsigned_index(&mut self, ty: TypeId, reg: VReg) -> MirLowerResult<VReg> {
        if ty != TypeId::U64 {
            return Ok(reg);
        }
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                dest,
                source: reg,
                from_ty: TypeId::U64,
                to_ty: TypeId::U64,
            });
            dest
        })
    }

    /// Whether a value of `ty` can never be a position in an array. The
    /// runtime has no way to report such an index: it would store nothing.
    pub(super) fn cannot_be_position(&self, ty: TypeId) -> bool {
        use crate::hir::HirType;
        matches!(ty, TypeId::F32 | TypeId::F64 | TypeId::BOOL | TypeId::STRING)
            || self.type_registry.and_then(|registry| registry.get(ty)).is_some_and(|ty| {
                matches!(
                    ty,
                    HirType::Struct { .. }
                        | HirType::Enum { .. }
                        | HirType::Array { .. }
                        | HirType::Tuple(_)
                        | HirType::LabeledTuple(_)
                        | HirType::Dict { .. }
                        | HirType::Function { .. }
                )
            })
    }

    /// Box a key/index by its HIR type for a runtime call that reads a TAGGED
    /// `RuntimeValue` (`rt_get`, `rt_dict_get`): u64 losslessly, other ints
    /// with `BoxInt`, bool with `rt_value_bool`. Anything else is passed
    /// as-is: a float key is stored raw, and an untyped value is already a
    /// `RuntimeValue`.
    pub(super) fn box_runtime_key_by_hir_type(&mut self, key: VReg, ty: TypeId) -> MirLowerResult<VReg> {
        if ty == TypeId::U64 {
            return self.box_u64_runtime_value(key);
        }
        if ty == TypeId::BOOL {
            return self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(boxed),
                    target: CallTarget::from_name("rt_value_bool"),
                    args: vec![key],
                });
                boxed
            });
        }
        if !matches!(
            ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32
        ) {
            return Ok(key);
        }
        self.with_func(|func, current_block| {
            let boxed = func.new_vreg();
            func.block_mut(current_block)
                .unwrap()
                .instructions
                .push(MirInst::BoxInt { dest: boxed, value: key });
            boxed
        })
    }

    /// Box a full-width unsigned integer before it crosses an erased
    /// `RuntimeValue` boundary. `BoxInt` only preserves signed 61-bit values;
    /// using it for u64 also lets low payload bits masquerade as value tags.
    pub(super) fn box_u64_runtime_value(&mut self, value: VReg) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let boxed = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(boxed),
                target: CallTarget::from_name("rt_value_u64"),
                args: vec![value],
            });
            boxed
        })
    }

    /// Recover a full-width unsigned integer after an erased `RuntimeValue`
    /// boundary. `UnboxInt` only understands the inline signed-integer tag;
    /// u64 values use the lossless `HeapUInt` representation instead.
    pub(super) fn unbox_u64_runtime_value(&mut self, value: VReg) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let unboxed = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(unboxed),
                target: CallTarget::from_name("rt_value_as_u64"),
                args: vec![value],
            });
            unboxed
        })
    }

    /// Read the float payload of a PRESENT typed `f32?` / `f64?` /
    /// `Option<f32|f64>` value `opt` exactly, as a native `float_ty`.
    ///
    /// A typed float optional reaches its readers as one of:
    /// - the Option enum holding the verbatim IEEE-754 bits (explicit typed
    ///   `Some(x)` through `rt_enum_new`; f32 is promoted to f64);
    /// - the Option enum holding a tagged heap float (generic / untyped
    ///   producers: `[f64].at`, `fn pick<T>(..) -> T?`, `fn w(x): Some(x)`);
    /// - the flat tagged float (`return x` into an `f64?` slot).
    ///
    /// `rt_unwrap_or_self` + `UnboxFloat` handed the raw bits of the first
    /// form to the tagged-float decoder, which shifts out the low 3 mantissa
    /// bits (`Some(0.1)` read back as 0.09999999999999998); a raw-bits
    /// reinterpret would misread the other two. `rt_option_float_bits` tells
    /// them apart in one enum lookup and returns the exact bits, which the
    /// lossless F64 self-cast (the typed enum-payload decode) turns into a
    /// float. Callers must have established presence.
    /// seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27
    pub(super) fn read_present_float_option_payload(&mut self, opt: VReg, float_ty: TypeId) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let bits = func.new_vreg();
            let float = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(bits),
                target: CallTarget::from_name("rt_option_float_bits"),
                args: vec![opt],
            });
            block.instructions.push(MirInst::Cast {
                dest: float,
                source: bits,
                from_ty: TypeId::F64,
                to_ty: TypeId::F64,
            });
            if float_ty != TypeId::F32 {
                return float;
            }
            let narrowed = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                dest: narrowed,
                source: float,
                from_ty: TypeId::F64,
                to_ty: TypeId::F32,
            });
            narrowed
        })
    }

    /// Set current block - explicit state mutation
    pub(super) fn set_current_block(&mut self, block: BlockId) -> MirLowerResult<()> {
        self.state.try_set_current_block(block)
    }

    /// Open a fresh block after the current one has been given an explicit
    /// terminator (`return` / `break` / `continue`).
    ///
    /// Without this, statements that textually follow such a terminator in the
    /// same source block are lowered into the block that was just terminated:
    /// they are appended to its instruction list and still execute, and a
    /// later terminator write OVERWRITES the one already stored (so the LAST
    /// `return` in a block wins instead of the first). The new block is
    /// unreachable by construction — nothing jumps to it — so it is dropped by
    /// later passes unless something is lowered into it.
    pub(super) fn start_unreachable_block(&mut self) -> MirLowerResult<()> {
        let next = self.with_func(|func, _| func.new_block())?;
        self.set_current_block(next)
    }

    /// Push loop context - for break/continue handling
    pub(super) fn push_loop(&mut self, ctx: LoopContext) -> MirLowerResult<()> {
        self.state.try_loop_stack_mut().map(|stack| stack.push(ctx))
    }

    /// Pop loop context
    pub(super) fn pop_loop(&mut self) -> MirLowerResult<LoopContext> {
        self.state
            .try_loop_stack_mut()?
            .pop()
            .ok_or(MirLowerError::BreakOutsideLoop)
    }

    /// Get current loop context (for break/continue)
    pub(super) fn current_loop(&self) -> Option<&LoopContext> {
        match &self.state {
            LowererState::Lowering { loop_stack, .. } => loop_stack.last(),
            LowererState::Idle => None,
        }
    }

    /// Push a defer body onto the defer stack
    pub(super) fn push_defer(&mut self, body: Vec<HirStmt>) -> MirLowerResult<()> {
        self.state.try_defer_stack_mut().map(|stack| stack.push(body))
    }

    /// Defer-stack length where a block scope (a loop body, an `if`/`else`
    /// branch, a block expression) begins; see `close_defer_scope`.
    pub(super) fn defer_scope_depth(&self) -> MirLowerResult<usize> {
        Ok(self.state.try_defer_stack()?.len())
    }

    /// A block falls through its end: run the defers it registered (LIFO)
    /// and pop them. Every block is a defer scope, as in the interpreter
    /// (`exit_block_scope`), so a loop-body defer runs once per iteration and
    /// an untaken branch's defer never runs. The stack used to be popped only
    /// at function exit, so such a defer ran once there, whether or not its
    /// block ever executed.
    pub(super) fn close_defer_scope(&mut self, depth: usize, contract: Option<&HirContract>) -> MirLowerResult<()> {
        self.emit_deferred_blocks_from(depth, contract)?;
        self.state.try_defer_stack_mut()?.truncate(depth);
        Ok(())
    }

    /// Return whether `target` is reachable from `start` via current MIR CFG edges.
    fn is_block_reachable_from(&self, start: BlockId, target: BlockId) -> MirLowerResult<bool> {
        if start == target {
            return Ok(true);
        }
        let LowererState::Lowering { func, .. } = &self.state else {
            return Err(LowererState::idle_state_error());
        };
        let mut visited = std::collections::HashSet::new();
        let mut stack = vec![start];
        visited.insert(start);
        while let Some(bb) = stack.pop() {
            if let Some(block) = func.block(bb) {
                for succ in block.terminator.successors() {
                    if succ == target {
                        return Ok(true);
                    }
                    if visited.insert(succ) {
                        stack.push(succ);
                    }
                }
            }
        }
        Ok(false)
    }

    /// Emit the defers registered at or above `depth` in LIFO order (reverse
    /// of registration order), keeping the tail value. `depth` 0 is every
    /// open scope (a `return`); a loop's depth is its body (`break`/`continue`);
    /// a lambda's depth is its own defers, never the enclosing function's.
    pub(super) fn emit_deferred_blocks_from(
        &mut self,
        depth: usize,
        contract: Option<&HirContract>,
    ) -> MirLowerResult<()> {
        let orig_tail: Vec<Vec<HirStmt>> = self
            .state
            .try_defer_stack()?
            .get(depth..)
            .map(|d| d.to_vec())
            .unwrap_or_default();
        if orig_tail.is_empty() {
            return Ok(());
        }

        // Deferred code runs AFTER the scope's value is computed and must not
        // replace it: the implicit-tail return reads `last_expr_value` after
        // this call, and lowering a deferred `cleanup()` used to overwrite it,
        // so `defer f(); r` returned f()'s result (nil -> 0, or a null struct
        // handle). See doc/08_tracking/bug/
        // seed_mir_defer_clobbers_implicit_tail_return_2026-11-06.md
        let tail_value = self.last_expr_value;
        let result = (|| -> MirLowerResult<()> {
            for idx in (1..=orig_tail.len()).rev() {
                let target_depth = depth + idx - 1;
                // Pop the currently-running defer (and any already-emitted
                // later defers) before lowering its body so `?` / `return`
                // inside it emits only earlier defers `[0..target_depth]` once
                // and never re-enters this defer (which overflowed the stack).
                // See doc/08_tracking/bug/
                // seed_question_mark_in_defer_block_overflows_stack_2026-12-24.md
                self.state.try_defer_stack_mut()?.truncate(target_depth);
                let start_bb = self.with_func(|_, bb| bb)?;
                for stmt in &orig_tail[idx - 1] {
                    self.lower_stmt(stmt, contract)?;
                }
                let after_body_bb = self.with_func(|_, bb| bb)?;
                if !self.is_block_reachable_from(start_bb, after_body_bb)? {
                    // This defer unconditionally diverged (`return`/`break`/`continue`),
                    // so its exit edge already emitted any nested and earlier defers.
                    break;
                }
                if self.state.try_defer_stack()?.len() > target_depth {
                    self.close_defer_scope(target_depth, contract)?;
                    let after_nested_bb = self.with_func(|_, bb| bb)?;
                    if !self.is_block_reachable_from(start_bb, after_nested_bb)? {
                        break;
                    }
                }
            }
            Ok(())
        })();

        // Always restore `[0..depth] + orig_tail` (on both Ok and Err paths) so
        // conditional exits (`if c: return`) preserve outer defers for
        // fallthrough code; `close_defer_scope` truncates to `depth` afterwards.
        if let Ok(stack) = self.state.try_defer_stack_mut() {
            stack.truncate(depth);
            stack.extend(orig_tail);
        }
        self.last_expr_value = tail_value;
        result
    }

    /// Emit all deferred blocks in LIFO order: the exit of every open scope
    /// (`return`, end of function).
    pub(super) fn emit_deferred_blocks(&mut self, contract: Option<&HirContract>) -> MirLowerResult<()> {
        self.emit_deferred_blocks_from(0, contract)
    }

    /// Helper to set jump target if block terminator is still Unreachable
    pub(super) fn finalize_block_jump(&mut self, target: BlockId) -> MirLowerResult<()> {
        self.with_func(|func, current_block| {
            if let Some(block) = func.block_mut(current_block) {
                if matches!(block.terminator, Terminator::Unreachable) {
                    block.terminator = Terminator::Jump(target);
                }
            }
        })
    }

    /// Lower HIR module to MIR module (main entry point)
    pub fn lower_module(mut self, hir: &'a HirModule) -> MirLowerResult<MirModule> {
        if crate::hir::analysis::unsafe_ffi_deny_enabled() && !hir.extern_fn_names.is_empty() {
            if let Some(violation) = crate::hir::analysis::check_unsafe_ffi(hir).first() {
                return Err(MirLowerError::Unsupported(format!(
                    "E-SFFI-002: raw extern call '{}' in '{}' requires lexical unsafe(ffi)",
                    violation.callee, violation.function
                )));
            }
        }
        self.di_config = crate::di::merge_di_config_with_hir_graphs(self.di_config.take(), &hir.inject_graphs)
            .map_err(MirLowerError::Unsupported)?;

        // Store reference to type registry for unit type bound checks
        self.type_registry = Some(&hir.types);
        self.stored_array_reach_memo.borrow_mut().clear();
        // F1/S5 — the declaration kind must be available DURING function
        // lowering, not merely copied onto the finished module afterwards.
        self.type_value_kinds = hir.type_value_kinds.clone();
        // Store reference to trait_infos for vtable slot resolution and vtable_impls construction
        if !hir.trait_infos.is_empty() {
            self.trait_infos = Some(&hir.trait_infos);
            self.stored_array_reach_memo.borrow_mut().clear();
        }
        self.inject_functions.clear();
        self.available_functions.clear();
        self.function_param_types.clear();
        self.imported_function_names = hir.imported_function_names.iter().cloned().collect();
        self.imported_readonly_params = hir.imported_readonly_params.clone();
        self.extern_link_names = hir.extern_link_names.keys().cloned().collect();
        self.hir_functions_by_name.clear();
        self.repeated_function_names.clear();
        self.unspecialized_template_fns.clear();
        self.pending_specializations.clear();
        self.specialization_cache.clear();
        self.specialization_targets.clear();
        self.spec_array_refine.clear();
        self.active_type_param_targets.clear();
        self.active_const_generic_values.clear();
        self.active_local_type_overrides.clear();
        self.container_copy_helpers.clear();
        self.pending_container_copy_helpers.clear();
        self.container_copy_module_prefix =
            Self::compute_container_copy_module_prefix(hir, self.current_file.as_deref());
        for func in &hir.functions {
            if self.hir_functions_by_name.insert(func.name.clone(), func.clone()).is_some() {
                self.repeated_function_names.insert(func.name.clone());
            }
        }
        self.global_types = hir.globals.iter().map(|(name, ty)| (name.clone(), *ty)).collect();
        self.const_primitive_globals = hir
            .immutable_globals
            .iter()
            .filter(|name| {
                hir.global_init_values.contains_key(*name)
                    || hir.global_init_strings.contains_key(*name)
                    || hir.global_init_functions.contains_key(*name)
                    || hir.global_init_arrays.get(*name).is_some_and(|arr| {
                        arr.element_type != TypeId::ANY
                            && super::stored_array_copy::holds_no_buffer(&hir.types, arr.element_type, 0)
                    })
            })
            .cloned()
            .collect();
        self.function_value_globals = hir.global_init_functions.keys().cloned().collect();
        self.singleton_cache.clear(); // Clear singleton cache for each module
        self.dependency_graph = crate::di::DependencyGraph::default(); // Reset dependency graph per module (#1009)
        if let Some(global_trait_impls) = self.global_trait_impls {
            for (trait_name, implementations) in global_trait_impls {
                for type_name in implementations {
                    self.dependency_graph
                        .add_implementation(trait_name.clone(), type_name.clone());
                }
            }
        }
        self.di_resolution_stack.clear(); // Clear DI resolution stack per module

        for func in &hir.functions {
            if func.name == "_append_bytes" {
                eprintln!("PROBE_MODPATH name={} module_path={:?}", func.name, func.module_path);
            }
            self.available_functions.insert(func.name.clone());
            self.function_param_types.insert(
                func.name.clone(),
                func.params.iter().filter(|p| p.name != "self").map(|p| p.ty).collect(),
            );
            // For per-parameter injection (#1013), we need to track which params are injectable
            // A function is injectable if it has @inject decorator OR any parameter has @inject
            let has_any_injectable = func.inject || func.params.iter().any(|p| p.inject);
            if has_any_injectable {
                // If function-level @inject, all params without explicit @inject are injectable
                // If no function-level @inject, only params with @inject are injectable
                let param_info: Vec<(TypeId, Option<String>, bool)> = func
                    .params
                    .iter()
                    .filter(|p| p.name != "self")
                    .map(|p| (p.ty, p.type_name_hint.clone(), func.inject || p.inject))
                    .collect();
                self.inject_functions.insert(func.name.clone(), param_info);
            }
        }

        // Extern declarations are not `hir.functions`, so their parameter
        // types would be invisible to the call-coercion pass below (raw
        // scalar -> Any boxing skipped, raw words crossing the extern ABI).
        // Merge them in, preferring a real function's signature on the rare
        // name collision. See `HirModule::extern_param_types`.
        for (name, params) in &hir.extern_param_types {
            self.function_param_types
                .entry(name.clone())
                .or_insert_with(|| params.clone());
        }
        for (name, params) in &hir.imported_method_param_types {
            self.function_param_types
                .entry(name.clone())
                .or_insert_with(|| params.clone());
        }

        self.local_trait_impls.clear();
        for hir_impl in &hir.impls {
            if let Some(trait_name) = &hir_impl.trait_name {
                self.dependency_graph
                    .add_implementation(trait_name.clone(), hir_impl.type_name.clone());
                self.local_trait_impls
                    .entry(trait_name.clone())
                    .or_default()
                    .insert(hir_impl.type_name.clone());
            }
        }

        // Detect cross-module private-helper name collisions (see the field doc
        // on `private_dup_overloads`) and assign each colliding definition a
        // mangled name. Only bare `_`-prefixed free functions are considered —
        // methods are `Type.method`-qualified and cannot collide this way.
        self.extern_fn_name_set = hir.extern_fn_names.iter().cloned().collect();
        {
            let mut sigs_by_name: HashMap<&str, Vec<Vec<TypeId>>> = HashMap::new();
            let mut returns_by_signature: HashMap<(&str, Vec<TypeId>), String> = HashMap::new();
            // Structural return-type identity key for C1 duplicate detection.
            // Equivalent aggregate registrations in distinct modules map to the
            // same key, while dynamic/unknown/generic types return `None` and stay exempt.
            fn canonical_return_type_key(
                registry: Option<&crate::hir::TypeRegistry>,
                ty: TypeId,
                depth: usize,
            ) -> Option<String> {
                if depth > 16 || ty == TypeId::ANY || ty == TypeId::NIL {
                    return None;
                }
                match ty {
                    TypeId::VOID => return Some("void".to_string()),
                    TypeId::BOOL => return Some("bool".to_string()),
                    TypeId::I8 => return Some("i8".to_string()),
                    TypeId::I16 => return Some("i16".to_string()),
                    TypeId::I32 => return Some("i32".to_string()),
                    TypeId::I64 => return Some("i64".to_string()),
                    TypeId::U8 => return Some("u8".to_string()),
                    TypeId::U16 => return Some("u16".to_string()),
                    TypeId::U32 => return Some("u32".to_string()),
                    TypeId::U64 => return Some("u64".to_string()),
                    TypeId::F32 => return Some("f32".to_string()),
                    TypeId::F64 => return Some("f64".to_string()),
                    TypeId::STRING => return Some("text".to_string()),
                    TypeId::CHAR => return Some("char".to_string()),
                    _ => {}
                }
                let reg = registry?;
                match reg.get(ty)? {
                    crate::hir::HirType::Void => Some("void".to_string()),
                    crate::hir::HirType::Bool => Some("bool".to_string()),
                    crate::hir::HirType::String => Some("text".to_string()),
                    crate::hir::HirType::Char => Some("char".to_string()),
                    crate::hir::HirType::Nil => None,
                    crate::hir::HirType::Int { bits, signedness } => {
                        let prefix = match signedness {
                            crate::hir::Signedness::Signed => 'i',
                            crate::hir::Signedness::Unsigned => 'u',
                        };
                        Some(format!("{prefix}{bits}"))
                    }
                    crate::hir::HirType::Float { bits } => Some(format!("f{bits}")),
                    crate::hir::HirType::Array { element, .. } => {
                        let elem = canonical_return_type_key(registry, *element, depth + 1)?;
                        Some(format!("[{elem}]"))
                    }
                    crate::hir::HirType::Tuple(elems) => {
                        let mut parts = Vec::with_capacity(elems.len());
                        for &e in elems {
                            parts.push(canonical_return_type_key(registry, e, depth + 1)?);
                        }
                        Some(format!("({})", parts.join(",")))
                    }
                    crate::hir::HirType::Pointer { kind, inner, .. } => {
                        let inner_k = canonical_return_type_key(registry, *inner, depth + 1)?;
                        Some(format!("{kind:?}*{inner_k}"))
                    }
                    crate::hir::HirType::Struct { name, .. } | crate::hir::HirType::Enum { name, .. } => {
                        Some(format!("nom:{name}"))
                    }
                    _ => None,
                }
            }
            let mut order: Vec<&str> = Vec::new();
            for func in &hir.functions {
                // Free functions and static methods; instance methods are
                // skipped below. Both `_`-prefixed private helpers AND
                // public functions are considered: the previous `_`-only gate
                // left every colliding PUBLIC name with no `$dupN` variants at
                // all, so its call sites fell through to plain last-write-wins.
                // That is a live silent wrong-dispatch — see
                // test/01_unit/compiler/driver/public_dup_signature_dispatch_spec.spl,
                // where a caller that selectively imports `m1.pick(i64)` and
                // passes an i64 executes `m2.pick(bool)`'s body instead.
                // Only INSTANCE methods (`Type.method` with a `self` parameter)
                // are skipped: they dispatch on the receiver. A static method
                // `Type.m` is called directly by name, so overloads of it
                // (`make(v: T)` beside `make(t: Thing)`) collide like free
                // functions and need the same per-call-site selection.
                if func.name.contains('.') && func.params.iter().any(|p| p.name == "self") {
                    continue;
                }
                let sig: Vec<TypeId> = func.params.iter().filter(|p| p.name != "self").map(|p| p.ty).collect();
                // Argument-only dispatch cannot distinguish proven distinct
                // concrete returns. Dynamic/unknown/generic types stay exempt.
                if let Some(return_key) = canonical_return_type_key(self.type_registry, func.return_type, 0) {
                    if let Some(previous_return) =
                        returns_by_signature.insert((func.name.as_str(), sig.clone()), return_key.clone())
                    {
                        if previous_return != return_key {
                            return Err(MirLowerError::Unsupported(format!(
                                "ambiguous co-compiled definitions of `{}`: identical parameter types \
                                 have different return types ({previous_return} vs {return_key}). \
                                 Rename the definitions to unique names. \
                                 [compiler_cross_module_private_symbol_collision]",
                                func.name,
                            )));
                        }
                    }
                }
                let entry = sigs_by_name.entry(func.name.as_str()).or_default();
                if entry.is_empty() {
                    order.push(func.name.as_str());
                }
                entry.push(sig);
            }
            for name in order {
                let sigs = &sigs_by_name[name];
                if sigs.len() < 2 || sigs.iter().all(|s| s == &sigs[0]) {
                    // Unique, or all signatures identical: last-write-wins stays
                    // observably equivalent — leave the name alone.
                    continue;
                }
                // For PUBLIC names the LAST definition deliberately keeps the
                // bare name. Only the direct-call branch of MIR lowering
                // consults `private_dup_overloads`; indirect calls (function
                // taken as a value), extern imports and any by-name symbol
                // lookup still resolve the bare name, so mangling every
                // definition would leave those references undefined. Keeping the
                // last one bare makes every such reference resolve exactly as it
                // does today (last-write-wins) while exact-signature direct
                // calls now reach the right body. `_`-prefixed helpers keep
                // their existing all-mangled scheme unchanged.
                let keep_last_bare = !name.starts_with('_');
                let last_idx = sigs.len() - 1;
                let candidates = sigs
                    .iter()
                    .enumerate()
                    .map(|(k, sig)| {
                        let mangled = if keep_last_bare && k == last_idx {
                            name.to_string()
                        } else {
                            format!("{name}$dup{k}")
                        };
                        (sig.clone(), mangled)
                    })
                    .collect();
                self.private_dup_overloads.insert(name.to_string(), candidates);
            }
        }

        let mut module = MirModule::new();
        module.name = hir.name.clone();
        module.type_registry = hir.types.clone();

        // Copy extern function names from HIR to MIR
        module.extern_fn_names = hir.extern_fn_names.clone();
        module.extern_system_abi = hir.extern_system_abi.clone();
        module.extern_link_names = hir.extern_link_names.clone();

        // Copy compile-time constant init values from HIR to MIR
        module.global_init_values = hir.global_init_values.clone();
        module.global_init_strings = hir.global_init_strings.clone();
        module.global_init_arrays = hir.global_init_arrays.clone();
        module.raw_data_items = hir.raw_data_items.clone();
        module.global_init_structs = hir.global_init_structs.clone();
        module.global_init_functions = hir.global_init_functions.clone();
        module.dynamic_init_globals = hir.dynamic_init_globals.clone();

        // Copy local globals set from HIR to MIR for codegen linkage decisions
        module.local_globals = hir.local_globals.clone();

        // F1/S3 — carry the struct-vs-class declaration kind into MIR so the
        // backends have something to branch on. Before this, HIR collapsed both
        // declarations into `HirType::Struct` and MIR/codegen could not tell a
        // value type from an identity type at all.
        module.type_value_kinds = hir.type_value_kinds.clone();

        // Copy global variables from HIR to MIR
        // IMPORTANT: HIR globals HashMap is used for name resolution and contains:
        // 1. Actual global variables (let/var at module scope)
        // 2. Static variables
        // 3. Const variables
        // 4. ALL function names (both regular and extern) with their RETURN TYPE
        //
        // We need to filter out function names to avoid declaring them as globals.
        // Functions are handled separately via HIR functions list.
        // Build a set of function names to exclude
        let function_names: std::collections::HashSet<&str> = hir.functions.iter().map(|f| f.name.as_str()).collect();

        for (name, ty) in &hir.globals {
            // Skip if this name is a function defined in this module
            if function_names.contains(name.as_str()) {
                continue;
            }
            // Skip function names imported via `use` statements — these are only
            // used for type resolution and should not become data globals (which
            // would conflict with function import declarations in codegen).
            if hir.imported_function_names.contains(name) {
                continue;
            }

            let is_mutable = !hir.immutable_globals.contains(name);
            module.globals.push((name.clone(), *ty, is_mutable));
        }

        self.reset_call_writes(hir);

        // S2 callee summary (JIT lane only). AOP advice can wrap any call, so
        // a module with advice keeps the S1 rule (no call argument released).
        self.borrow_summary = if self.block_array_release && hir.aop_advices.is_empty() {
            let extern_names = &self.extern_fn_name_set;
            let function_values = &self.function_value_globals;
            let this = &self;
            super::array_move::compute_borrow_summary(
                &hir.functions,
                self.type_registry,
                &self.type_value_kinds,
                &self.inject_functions,
                // Names some other path may dispatch: externs, function
                // values, method aliases, and every spelling codegen can
                // bind to a runtime builtin instead of the user body.
                &|name: &str| {
                    extern_names.contains(name)
                        || function_values.contains(name)
                        || crate::method_registry::GLOBAL_REGISTRY.compatibility_alias(name).is_some()
                        || name.starts_with("rt_")
                        || name.starts_with("__")
                        || crate::codegen::instr::calls::sffi_alias_target(name).is_some()
                        || crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&name)
                },
                // Todo 611: a receiver of this static type dispatches `method`
                // statically (no trait vtable), exactly as
                // `lower_method_call_expr_with_generics` decides it.
                &|type_name: &str, method: &str, nargs: usize| {
                    this.find_trait_for_method_on_receiver(method, Some(type_name), nargs).is_none()
                },
            )
        } else {
            Default::default()
        };
        // Todo 1125: every lane, so a scan without the JIT summary still
        // sees a user function that takes over a builtin name.
        self.borrow_summary.set_co_compiled(&hir.functions);
        self.builtin_capture_length = hir.aop_advices.is_empty()
            && !self.borrow_summary.shadows("rt_array_len") && !self.borrow_summary.shadows("len");
        // Which of those borrowed array parameters are only read: a `for`
        // loop that hands its array to such a callee walks it in place.
        if self.block_array_release {
            let read_only = super::array_move::compute_read_only_params(&hir.functions, &self.borrow_summary);
            self.borrow_summary.set_read_only_params(read_only);
        }
        if self.struct_releases && hir.aop_advices.is_empty() && self.borrow_summary.erased_operators_unshadowed() {
            let this = &self;
            let excluded_fn = |name: &str| {
                this.extern_fn_name_set.contains(name)
                    || this.function_value_globals.contains(name)
                    || this.private_dup_overloads.contains_key(name)
                    || crate::method_registry::GLOBAL_REGISTRY.compatibility_alias(name).is_some()
                    || name.starts_with("rt_")
                    || name.starts_with("__")
                    || crate::codegen::instr::calls::sffi_alias_target(name).is_some()
                    || crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&name)
            };
            let non_escaping = super::array_move::compute_non_escaping_any_params(&hir.functions, &excluded_fn);
            let non_escaping_float = self
                .type_registry
                .map(|registry| super::array_move::compute_non_escaping_float_opt_params(&hir.functions, registry, &excluded_fn));
            let answered = super::array_move::compute_answered_params(&hir.functions, &excluded_fn, &|ty| self.is_optional_any(ty));
            let option_answered = super::array_move::compute_option_answered_params(&hir.functions, &excluded_fn, &|ty| self.is_optional_any(ty));
            self.borrow_summary.set_non_escaping_any_params(non_escaping);
            self.borrow_summary.set_answered_params(answered);
            self.borrow_summary.set_option_answered_params(option_answered);
            if let Some(non_escaping_float) = non_escaping_float {
                self.borrow_summary.set_non_escaping_float_opt_params(non_escaping_float);
            }
        }
        // Todo 611: class factories that return a fresh, unaliased instance
        // (same lane and advice gate as the summary above). Classes only:
        // a value struct `copies_as_value_struct` belongs to the
        // returned-struct release below, so the two never claim one slot.
        // A type with an `@inject` constructor is excluded: its literal may
        // lower to a call that returns a held instance.
        if self.block_array_release && hir.aop_advices.is_empty() {
            if let Some(registry) = self.type_registry {
                let this = &self;
                let fresh = super::object_borrow::compute_fresh_objects(
                    &hir.functions,
                    registry,
                    &|name: &str| {
                        this.extern_fn_name_set.contains(name)
                            || this.function_value_globals.contains(name)
                            || this.private_dup_overloads.contains_key(name)
                            || crate::method_registry::GLOBAL_REGISTRY.compatibility_alias(name).is_some()
                            || name.starts_with("rt_")
                            || name.starts_with("__")
                            || crate::codegen::instr::calls::sffi_alias_target(name).is_some()
                            || crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&name)
                    },
                    &|ty| {
                        !this.copies_as_value_struct(ty)
                            && !registry
                                .get_type_name(ty)
                                .is_some_and(|name| this.inject_functions.contains_key(&format!("{name}.new")))
                    },
                    &|name, pos, nargs, ty| this.borrow_summary.object_param_borrows(name, pos, nargs, ty),
                    // A method factory `T.m` must be bound statically, as
                    // for the borrow summary above.
                    &|type_name: &str, method: &str, nargs: usize| {
                        this.find_trait_for_method_on_receiver(method, Some(type_name), nargs).is_none()
                    },
                );
                self.borrow_summary.set_fresh_objects(fresh);
                // Todo 611: the fields each of those factories fills with
                // fresh values (freed with a released result).
                let owned =
                    super::object_borrow::compute_fresh_owned(&hir.functions, registry, &self.borrow_summary, &|ty| {
                        self.owned_field_class_ok(registry, ty)
                    });
                self.borrow_summary.set_fresh_owned(owned);
            }
        }

        // Returned-struct release (all lanes): functions whose every result
        // is a fresh struct block. AOP advice can wrap a call and return
        // something else, so a module with advice frees nothing.
        // A module defining a body for `rt_is_some` / `rt_is_none` /
        // `rt_enum_check_variant` hijacks the variant tests the wrapped lanes
        // trust (todo 898 c): it frees no wrapped value.
        let variant_tests_shadowed = super::returned_struct_free::defines_variant_test_body(&hir.functions);
        self.variant_tests_shadowed = variant_tests_shadowed;
        let option_payload_helpers_shadowed = hir.functions.iter().any(|f| {
            matches!(
                f.name.rsplit("__").next().unwrap_or(&f.name),
                "rt_enum_new"
                    | "rt_unwrap_or_trap"
                    | "rt_unwrap_or_self"
                    | "rt_enum_payload"
                    | "rt_enum_id"
                    | "rt_option_release_local"
                    | "rt_enum_release_fresh"
                    | "rt_float_option_release_word"
                    | "rt_object_unscoped"
                    | "rt_object_release_ok"
                    | "rt_value_as_bool"
                    | "rt_value_as_u64"
                    | "rt_option_float_bits"
            )
        });
        self.option_payload_helpers_shadowed = option_payload_helpers_shadowed;
        self.scalar_option_releases = (self.block_array_release || self.snapshot_captured_arrays)
            && self.struct_releases
            && hir.aop_advices.is_empty()
            && !variant_tests_shadowed
            && !option_payload_helpers_shadowed;
        // Same exclusions as the S2 summary, plus co-compiled same-name
        // private definitions (`$dupN` dispatch).
        let excluded = |name: &str| {
            self.extern_fn_name_set.contains(name)
                || self.function_value_globals.contains(name)
                || self.private_dup_overloads.contains_key(name)
                || crate::method_registry::GLOBAL_REGISTRY.compatibility_alias(name).is_some()
                || name.starts_with("rt_")
                || name.starts_with("__")
                || crate::codegen::instr::calls::sffi_alias_target(name).is_some()
                || crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&name)
        };
        // Must be populated before `compute_fresh_struct_returns` and
        // `compute_entry_copy_params` query `site_j_keeps_entry_copy`, and
        // stay immutable for the rest of the module so every consumer agrees.
        self.call_tree_read_only_params = if hir.aop_advices.is_empty() && self.struct_releases {
            self.compute_call_tree_read_only_params(&hir.functions, &excluded)
        } else {
            HashMap::new()
        };
        (self.fresh_struct_returns, self.fresh_array_returns, self.fresh_wrapped_returns, self.fresh_wrapped_array_returns, self.entry_copy_params, self.literal_lend_params) = if hir.aop_advices.is_empty() && self.struct_releases {
            let this = &self;
            let fresh_structs = super::returned_struct_free::compute_fresh_struct_returns(
                &hir.functions,
                &excluded,
                &|ty| this.copies_as_value_struct(ty),
                &|def, i| this.site_j_keeps_entry_copy(def, i),
            );
            let fresh_arrays = super::returned_struct_free::compute_fresh_array_returns(
                &hir.functions,
                &excluded,
                &|ty| this.release_array_elem(ty),
                &fresh_structs,
                &|def, i| this.site_j_keeps_entry_copy(def, i),
                !this.array_push_returns_header,
            );
            let (fresh_wrapped, fresh_wrapped_arrays) = if variant_tests_shadowed || option_payload_helpers_shadowed {
                (HashMap::new(), HashMap::new())
            } else {
                (
                    super::returned_struct_free::compute_fresh_wrapped_returns(
                        &hir.functions,
                        &excluded,
                        &|ty| this.wrapped_value_struct(ty),
                        &|def, i| this.site_j_keeps_entry_copy(def, i),
                    ),
                    super::returned_struct_free::compute_fresh_wrapped_array_returns(
                        &hir.functions,
                        &excluded,
                        &|ty| this.wrapped_release_array(ty),
                        &|ty| this.release_array_elem(ty),
                        &fresh_structs,
                    ),
                )
            };
            (
                fresh_structs,
                fresh_arrays,
                fresh_wrapped,
                fresh_wrapped_arrays,
                super::returned_struct_free::compute_entry_copy_params(
                    &hir.functions,
                    &excluded,
                    &|ty| this.copies_as_value_struct(ty),
                    &|def, i| this.site_j_keeps_entry_copy(def, i),
                ),
                super::returned_struct_free::compute_leaf_borrow_params(
                    &hir.functions,
                    &excluded,
                    &|ty| this.copies_as_value_struct(ty),
                    &|def, i| !this.site_j_keeps_entry_copy(def, i),
                ),
            )
        } else {
            (HashMap::new(), HashMap::new(), HashMap::new(), HashMap::new(), HashMap::new(), HashMap::new())
        };
        self.fresh_float_opt_returns = if hir.aop_advices.is_empty()
            && self.struct_releases
            && (self.block_array_release || self.snapshot_captured_arrays)
            && !variant_tests_shadowed
            && !option_payload_helpers_shadowed
        {
            if let Some(registry) = self.type_registry {
                super::returned_struct_free::compute_fresh_float_option_returns(&hir.functions, registry, &excluded)
            } else {
                std::collections::HashSet::new()
            }
        } else {
            std::collections::HashSet::new()
        };
        self.fresh_scalar_opt_returns = if self.scalar_option_releases {
            let this = &self;
            super::returned_struct_free::compute_fresh_scalar_option_returns(
                &hir.functions,
                &excluded,
                &|ty| this.scalar_option_payload(ty),
            )
        } else {
            HashMap::new()
        };
        self.literal_releases = hir.aop_advices.is_empty() && self.struct_releases;
        // A literal local may be lent to an entry-copy position or a leaf
        // borrow; both leave its block (and inner blocks) the caller's alone.
        for (name, flags) in &self.entry_copy_params {
            let merged = self
                .literal_lend_params
                .entry(name.clone())
                .or_insert_with(|| vec![None; flags.len()]);
            if merged.len() == flags.len() {
                for (m, f) in merged.iter_mut().zip(flags) {
                    if m.is_none() {
                        *m = *f;
                    }
                }
            }
        }
        self.fresh_inner_fields = {
            let this = &self;
            let mut inner = super::returned_struct_free::compute_fresh_inner_fields(&hir.functions, &this.fresh_struct_returns, &|ty| {
                this.copies_as_value_struct(ty)
            }, &|ty| this.entry_copy_deep_value_fields(ty), None);
            // Wrapped lane: names are disjoint from the plain lane (a function
            // returns one type), keyed to the payload struct's fields.
            inner.extend(super::returned_struct_free::compute_fresh_inner_fields(
                &hir.functions,
                &this.fresh_wrapped_returns,
                &|ty| this.copies_as_value_struct(ty),
                &|ty| this.entry_copy_deep_value_fields(ty),
                Some(&|ty| this.wrapped_value_struct(ty)),
            ));
            inner
        };
        if hir.aop_advices.is_empty() && self.struct_releases {
            if let Some(registry) = self.type_registry {
                let fresh_scalar_arrays = {
                    let this = &self;
                    super::returned_struct_free::compute_fresh_scalar_nested_array_returns(
                        &hir.functions,
                        &excluded,
                        registry,
                        !this.array_push_returns_header,
                    )
                };
                self.fresh_scalar_arrays = fresh_scalar_arrays;
                let (struct_arrays, param_scalar_array_only) = {
                    let this = &self;
                    let mut struct_arrays = super::returned_struct_free::compute_fresh_struct_array_fields(
                        &hir.functions,
                        &this.fresh_struct_returns,
                        registry,
                        &|ty| this.copies_as_value_struct(ty),
                        &this.fresh_scalar_arrays,
                        !this.array_push_returns_header,
                        None,
                    );
                    struct_arrays.extend(super::returned_struct_free::compute_fresh_struct_array_fields(
                        &hir.functions,
                        &this.fresh_wrapped_returns,
                        registry,
                        &|ty| this.copies_as_value_struct(ty),
                        &this.fresh_scalar_arrays,
                        !this.array_push_returns_header,
                        Some(&|ty| this.wrapped_value_struct(ty)),
                    ));
                    let param_scalar_array_only =
                        super::returned_struct_free::compute_param_scalar_array_only(
                            &hir.functions,
                            &excluded,
                            registry,
                            &|ty| this.copies_as_value_struct(ty),
                        );
                    (struct_arrays, param_scalar_array_only)
                };
                self.fresh_struct_array_fields = struct_arrays;
                self.param_scalar_array_only = param_scalar_array_only;
            } else {
                self.fresh_scalar_arrays.clear();
                self.fresh_struct_array_fields.clear();
                self.param_scalar_array_only.clear();
            }
        } else {
            self.fresh_scalar_arrays.clear();
            self.fresh_struct_array_fields.clear();
            self.param_scalar_array_only.clear();
        }

        self.param_struct_escapes = self.compute_param_struct_escapes();
        self.preplanned_callee_copies.clear();
        self.preplan_module_callee_copies();

        self.unspecialized_template_fns = hir
            .functions
            .iter()
            .filter(|func| hir_func_has_unresolved_type_param_static_call(func, &self.available_functions))
            .map(|func| func.name.clone())
            .collect();

        let mut dup_def_counters: HashMap<&str, usize> = HashMap::new();
        for func in &hir.functions {
            if self.unspecialized_template_fns.contains(func.name.as_str()) {
                continue;
            }
            let mut mir_func = self.lower_function(func)?;
            if self.snapshot_captured_arrays && self.struct_releases && hir.aop_advices.is_empty()
                && self.capture_snapshot_release && !func.inject && func.contract.is_none()
                && func.attributes.is_empty() && func.effects.is_empty() && func.generic_params.is_empty()
                && !self.private_dup_overloads.contains_key(&func.name)
            {
                mir_func.fresh_closure_call_ids = Some(HashMap::new());
            }
            // Emit colliding private-helper definitions under their mangled
            // names so every variant survives into codegen (instead of
            // last-write-wins overwriting f32/f64 siblings).
            if let Some(candidates) = self.private_dup_overloads.get(func.name.as_str()) {
                let k = dup_def_counters.entry(func.name.as_str()).or_insert(0);
                mir_func.name = candidates[*k].1.clone();
                *k += 1;
            }
            module.functions.push(mir_func);
        }

        while let Some(spec) = self.pending_specializations.pop() {
            if let Some(mut hir_func) = self.hir_functions_by_name.get(&spec.base_name).cloned() {
                hir_func.name = spec.spec_name;
                // `T` bound to a value struct: retype the cloned body's `T`
                // parameters (the shared erased HIR is untouched).
                let struct_params = super::generic_type_subst::struct_param_types(&hir_func, &spec.type_targets, &|ty| {
                    self.copies_as_value_struct(ty)
                });
                let refine = self.spec_array_refine.get(&hir_func.name).copied();
                super::generic_type_subst::substitute_param_types(&mut hir_func, &struct_params, refine);
                let prev_targets = std::mem::replace(&mut self.active_type_param_targets, spec.type_targets);
                let prev_consts = std::mem::replace(&mut self.active_const_generic_values, spec.const_values);
                let prev_locals = std::mem::replace(&mut self.active_local_type_overrides, spec.local_type_overrides);
                let lowered = self.lower_function(&hir_func);
                self.active_type_param_targets = prev_targets;
                self.active_const_generic_values = prev_consts;
                self.active_local_type_overrides = prev_locals;
                module.functions.push(lowered?);
            }
        }

        while let Some((ty, helper_name)) = self.pending_container_copy_helpers.pop() {
            let helper_func = self.lower_container_copy_helper(ty, helper_name)?;
            module.functions.push(helper_func);
        }

        // Apply AOP weaving if there are advice declarations (#1000-1050)
        if !hir.aop_advices.is_empty() {
            let is_hir_result_type = |ty: TypeId| {
                matches!(
                    hir.types.get(ty),
                    Some(crate::hir::HirType::Enum { name, .. })
                        if name == "Result" || name.ends_with("::Result")
                )
            };
            let result_returning_advices: std::collections::HashSet<String> = module
                .functions
                .iter()
                .filter(|f| is_hir_result_type(f.return_type) || f.return_type == TypeId::ANY)
                .map(|f| f.name.clone())
                .collect();
            let weaving_config = crate::weaving::WeavingConfig::from_hir_advices(&hir.aop_advices)
                .with_result_returning_advices(result_returning_advices);
            let weaver = crate::weaving::Weaver::new(weaving_config);

            let mut total_join_points = 0;
            let mut total_advices = 0;
            let mut all_diagnostics = Vec::new();

            for func in &mut module.functions {
                let target_returns_result = is_hir_result_type(func.return_type);
                let result = weaver.weave_function_with_result_info(func, target_returns_result);
                total_join_points += result.join_points_woven;
                total_advices += result.advices_inserted;
                all_diagnostics.extend(result.diagnostics);
            }

            // Report weaving summary and diagnostics
            if total_join_points > 0 {
                tracing::info!(
                    "AOP weaving complete: {} advice calls at {} join points",
                    total_advices,
                    total_join_points
                );
            }

            // Report diagnostics
            for diagnostic in &all_diagnostics {
                match diagnostic.level {
                    crate::weaving::DiagnosticLevel::Error => {
                        tracing::error!(
                            "AOP weaving error{}: {}{}",
                            diagnostic
                                .location
                                .as_ref()
                                .map(|l| format!(" in {}", l))
                                .unwrap_or_default(),
                            diagnostic.message,
                            diagnostic
                                .predicate
                                .as_ref()
                                .map(|p| format!(" (predicate: {})", p))
                                .unwrap_or_default()
                        );
                    }
                    crate::weaving::DiagnosticLevel::Warning => {
                        tracing::warn!(
                            "AOP weaving warning{}: {}{}",
                            diagnostic
                                .location
                                .as_ref()
                                .map(|l| format!(" in {}", l))
                                .unwrap_or_default(),
                            diagnostic.message,
                            diagnostic
                                .predicate
                                .as_ref()
                                .map(|p| format!(" (predicate: {})", p))
                                .unwrap_or_default()
                        );
                    }
                    crate::weaving::DiagnosticLevel::Info => {
                        tracing::info!(
                            "AOP weaving{}: {}",
                            diagnostic
                                .location
                                .as_ref()
                                .map(|l| format!(" in {}", l))
                                .unwrap_or_default(),
                            diagnostic.message
                        );
                    }
                }
            }

            // Fail compilation if there are errors
            let error_count = all_diagnostics
                .iter()
                .filter(|d| d.level == crate::weaving::DiagnosticLevel::Error)
                .count();
            if error_count > 0 {
                return Err(MirLowerError::AopWeavingFailed(format!(
                    "{} weaving error(s) occurred",
                    error_count
                )));
            }
        }

        // Build vtable_impls from hir.impls (trait impl metadata)
        // For each impl Trait for Struct, record (struct_name, vtable_sym, method_fn_names_in_slot_order)
        if let Some(trait_infos) = self.trait_infos {
            for hir_impl in &hir.impls {
                if let Some(ref trait_name) = hir_impl.trait_name {
                    if let Some(trait_info) = trait_infos.get(trait_name) {
                        let vtable_sym = format!("__vtable__{}__for__{}", hir_impl.type_name, trait_name);
                        // Collect (canonical trait slot, implementing fn name) for
                        // every trait method this impl actually overrides. Slots the
                        // impl doesn't override (e.g. an unoverridden default method)
                        // are simply absent here — do NOT compact them away below.
                        let slot_fns: Vec<(u32, String)> = trait_info
                            .methods
                            .iter()
                            .filter_map(|(method_name, sig)| {
                                hir_impl
                                    .methods
                                    .get(method_name)
                                    .filter(|fn_name| !self.unspecialized_template_fns.contains(fn_name.as_str()))
                                    .map(|fn_name| (sig.vtable_slot, fn_name.clone()))
                            })
                            .collect();
                        // Build a vector INDEXED BY CANONICAL SLOT NUMBER (index i ==
                        // slot i), sized to the highest implemented slot + 1, with
                        // `None` at any slot this impl doesn't override. This keeps
                        // the vector's index space identical to the slot numbers
                        // `find_trait_for_method_on_receiver` hands to dispatch call
                        // sites — compacting to only-implemented-methods (the old
                        // behavior) desynced the two, so a call dispatching a LATER
                        // trait method than this impl's own count would read past the
                        // end of a too-short vtable data blob (bug
                        // simpleos_native_build_entry_closure_codegen_defects C8
                        // investigation, 2026-07-17).
                        let max_slot = slot_fns.iter().map(|(slot, _)| *slot).max();
                        let method_fns: Vec<Option<String>> = match max_slot {
                            Some(max_slot) => {
                                let mut by_slot: Vec<Option<String>> = vec![None; (max_slot + 1) as usize];
                                for (slot, fn_name) in slot_fns {
                                    by_slot[slot as usize] = Some(fn_name);
                                }
                                by_slot
                            }
                            None => Vec::new(),
                        };
                        module.vtable_impls.push((
                            hir_impl.type_id,
                            hir_impl.type_name.clone(),
                            vtable_sym,
                            method_fns,
                            false,
                        ));
                    } else {
                        // The trait has no trait_infos entry (e.g. `impl Backend
                        // for ...` where no matching `trait Backend` is importable
                        // from this module). Dispatch can never resolve slots for
                        // such a trait, but the native-project consumer scan still
                        // attaches this impl's vtable symbol to StructInit object
                        // headers — dropping the entry leaves those references
                        // dangling at link time. Emit an empty-slot vtable so the
                        // symbol is defined; its contents are unreachable.
                        module.vtable_impls.push((
                            hir_impl.type_id,
                            hir_impl.type_name.clone(),
                            format!("__vtable__{}__for__{}", hir_impl.type_name, trait_name),
                            Vec::new(),
                            false,
                        ));
                    }
                }
            }
        }

        // String-accumulation pass: rewrite `s = s + x` loops onto the runtime
        // string builder. Placed at the single choke point every MIR consumer
        // goes through (JIT, native, hybrid) rather than in one pipeline, so a
        // backend cannot silently miss it. See `mir::string_accum` and bug
        // `seed_interpreter_raw_throughput_2026-08-21.md`.
        let accum_stats = crate::mir::apply_string_accumulation_to_module(&mut module.functions);
        if accum_stats.loops_rewritten > 0 {
            tracing::debug!(
                "String accumulation: {} loop(s) rewritten, {} push(es), {} finish(es)",
                accum_stats.loops_rewritten,
                accum_stats.pushes_emitted,
                accum_stats.finishes_emitted,
            );
        }

        // Todo 1125: every string release the JIT lane inserted frees only
        // a string no transient scope or session owned at its creation.
        if self.block_array_release {
            let co_compiled: std::collections::HashSet<String> =
                module.functions.iter().map(|f| f.name.clone()).collect();
            let hir_names = &self.hir_functions_by_name;
            crate::mir::string_release_owner::guard_string_releases(&mut module.functions, &|name| {
                co_compiled.contains(name) || hir_names.contains_key(name)
            });
        }

        // Typed `f64?` / `f32?` locals become an inline (tag, bits) pair; see
        // `mir::float_option_inline`. Same choke point, same reason.
        if let Some(registry) = self.type_registry {
            let allow_borrow = self.struct_releases && self.block_array_release;
            let allow_fresh_returns =
                self.struct_releases && (self.block_array_release || self.snapshot_captured_arrays);
            let inline_stats = crate::mir::float_option_inline::apply_float_option_inline_with_lifetime(
                &mut module.functions,
                registry,
                allow_borrow.then_some(&self.borrow_summary),
                allow_fresh_returns.then_some(&self.fresh_float_opt_returns),
            );
            if inline_stats.locals_inlined > 0 {
                tracing::debug!(
                    "f64? inline layout: {} local(s), {} boxed read(s), {} producer(s) removed",
                    inline_stats.locals_inlined,
                    inline_stats.reads_boxed,
                    inline_stats.producers_removed,
                );
            }
        }

        // Stamp lambda signatures onto otherwise-untyped indirect calls
        // (see `mir::closure_call_types` for why this cannot be done at the
        // call site alone).
        crate::mir::closure_call_types::propagate_closure_call_types(&mut module);

        crate::mir::extern_alias::bind_bodied_runtime_declarations(&mut module);
        Ok(module)
    }

    /// Lower a single HIR function to MIR function
    pub(super) fn lower_function(&mut self, func: &HirFunction) -> MirLowerResult<MirFunction> {
        // Rewrite unresolved bare receiver-field reads (`kind` for
        // `self.kind`) into typed `self.<field>` accesses BEFORE any
        // per-function analysis so every downstream pass sees the final
        // tree. The function is cloned only when a candidate exists (rare:
        // a method body with a bare field read). See
        // doc/08_tracking/bug/implicit_self_field_read_unresolved_in_plain_fn_method_2026-09-03.md
        // and receiver_field_rewrite.rs.
        let rewritten;
        let func = if let Some(registry) = self.type_registry {
            let context = super::receiver_field_rewrite::ReceiverFieldRewrite::for_function(
                func,
                registry,
                &self.global_types,
                &self.available_functions,
                &self.function_value_globals,
                &self.imported_function_names,
            );
            match context.filter(|ctx| ctx.body_has_candidate(&func.body)) {
                Some(context) => {
                    rewritten = {
                        let mut owned = func.clone();
                        context.rewrite_body(&mut owned.body);
                        owned
                    };
                    &rewritten
                }
                None => func,
            }
        } else {
            func
        };
        // Instantiate generic calls whose `T` is a value struct (clone only
        // when one applies), before any plan below reads the tree.
        let instantiated;
        let func = match self.instantiate_generic_calls(func) {
            Some(f) => {
                instantiated = f;
                &instantiated
            }
            None => func,
        };
        // Per-function: local indices are function-scoped, so this MUST be
        // recomputed (not accumulated) or one function's locals would be read
        // as another's.
        self.erased_local_class_types = compute_single_assignment_class_types(func, self.type_registry);
        self.array_param_moves = super::returned_struct_free::array_literal_param_moves(func, &|i| {
            self.site_j_keeps_entry_copy(func, i)
        });
        for (&idx, &ty) in &self.active_local_type_overrides {
            if ty != TypeId::ANY && ty != TypeId::VOID {
                self.erased_local_class_types.insert(idx, ty);
            }
        }
        self.block_release_ready.clear();
        self.last_plain_call = None;
        self.fresh_text_call_regs.clear();
        self.fresh_text_receiver = None;
        self.last_plain_method = None;
        self.last_method_result = None;
        self.struct_init_raw_fields.clear();
        self.block_release_owned.clear();
        self.borrowed_obj_params = self
            .borrow_summary
            .object_params_of(&func.name)
            .map(|params| params.iter().enumerate().filter(|(_, p)| p.is_some()).map(|(i, _)| i).collect())
            .unwrap_or_default();
        self.arm_fresh_object_checks(func)?;
        self.check_field_keep_summary(func)?;
        // Return scopes are per function body; never inherit a stale one.
        self.lambda_frames.clear();
        self.for_entry_snapshots.clear();
        self.text_loop_char_drops.clear();
        self.example_scopes.clear();
        // Keyed by function-scoped local indices: a stale entry would make a
        // loop pre-header read another function's slot.
        self.len_local_sources.clear();
        self.array_capacity_local_sources.clear();
        self.zero_int_locals.clear();
        let hoisted_by_stmt = self.collect_hoisted_exit_windows(&func.body);
        let extra_entry_copy_modes = self.compute_entry_copied_wrapped_and_array_params_with_modes(func);
        let unconditional_entry_copy_set: HashSet<usize> = extra_entry_copy_modes
            .iter()
            .filter_map(|&(idx, mode)| (mode == ExtraEntryCopyMode::Unconditional).then_some(idx))
            .collect();
        let extra_entry_copy_map: HashMap<usize, ExtraEntryCopyMode> =
            extra_entry_copy_modes.into_iter().collect();
        (self.stored_array_copies, self.struct_array_copies, self.deep_array_copies) =
            self.plan_stored_array_copies(
                &func.body,
                &func.params.iter().map(|p| p.is_mutable()).collect::<Vec<_>>(),
                &func.params.iter().map(|p| p.ty).collect::<Vec<_>>(),
                &func.locals.iter().map(|l| l.ty).collect::<Vec<_>>(),
                func.contract.is_some() || func.has_suspension,
                &hoisted_by_stmt,
                &unconditional_entry_copy_set,
            );
        if self.block_array_release {
            self.augment_direct_return_param_copies(&func.body);
        }
        self.pending_struct_array_copies.clear();
        self.array_move_sites =
            super::array_move::compute_array_move_sites(
                func,
                self.type_registry,
                &self.type_value_kinds,
                &self.inject_functions,
                self.block_array_release.then_some(&self.stored_array_copies),
                self.block_array_release.then_some(&self.borrow_summary),
            );
        super::array_move::populate_hoisted_array_roundtrip_moves(
            func,
            self.type_registry,
            &self.stored_array_copies,
            &hoisted_by_stmt,
            &self.borrow_summary,
            &mut self.array_move_sites,
        );
        if self.block_array_release {
            super::array_move::populate_snapshot_transfer_sites(
                func,
                self.type_registry,
                &self.type_value_kinds,
                &self.inject_functions,
                &self.stored_array_copies,
                &self.struct_array_copies,
                &self.hir_functions_by_name,
                &self.private_dup_overloads,
                &self.borrow_summary,
                &mut self.array_move_sites,
            );
        }
        // Capture lifetimes are local to a closure and do not require the
        // JIT-only block release pass for ordinary parent array locals.
        self.capture_snapshot_release = !func.has_suspension
            && !super::returned_struct_free::has_transient_scope_control(&func.body)
            && !super::array_move::stmts_have_bdd_example(&func.body);
        self.capture_plan = if !self.snapshot_captured_arrays || self.array_move_sites.captured_locals.is_empty() {
            Default::default()
        } else {
            let writers = self.capture_snapshot_release.then_some(&self.borrow_summary).zip(self.type_registry);
            super::capture_copy::CapturePlan::new(func, writers)
        };
        self.capture_snapshot_frees.clear();
        let lambda_facts = self.block_array_release
            .then(|| super::array_move::fresh_text_lambda_locals(func, Some(&self.borrow_summary)))
            .unwrap_or_default();
        self.fresh_text_lambdas = lambda_facts.results;
        self.slice_lambda_candidates = lambda_facts.slice_candidates;
        self.fresh_text_lambda_borrowed = lambda_facts.borrowed;
        self.struct_release_ready.clear();
        self.track_struct_init_coerced_tokens = false;
        self.struct_init_coerced_tokens.clear();
        self.struct_release_field_tokens.clear();
        self.track_forwarded_opt_tokens = false;
        self.forwarded_opt_tokens.clear();
        self.last_fresh_wrapped_if = None;
        self.last_fresh_wrapped_block = None;
        self.last_fresh_wrapped_match = None;
        self.last_fresh_scalar_option_if = None;
        self.last_fresh_scalar_option_block = None;
        self.last_fresh_scalar_option_match = None;
        self.object_token_addresses.clear();
        self.plain_join_locals.clear();
        self.guarded_optional_locals.clear();
        self.array_elem_option_locals.clear();
        self.accessor_option_locals = func
            .locals
            .iter()
            .enumerate()
            .filter(|(_, local)| !local.is_mutable() && self.is_option_enum(local.ty))
            .map(|(index, _)| (func.params.len() + index, false))
            .collect();
        self.closure_owned_results.clear();
        self.struct_return_releases =
            super::returned_struct_free::compute_struct_return_releases(
                func,
                &self.fresh_struct_returns,
                &self.fresh_wrapped_returns,
                &|ty| self.wrapped_value_struct(ty),
                &|a, b| self.same_wrapped_type(a, b),
                &|slot_ty, is_option, expr_ty| self.wrapped_expr_type_ok(slot_ty, is_option, expr_ty),
                &self.fresh_inner_fields,
                &self.fresh_struct_array_fields,
                &self.fresh_scalar_arrays,
                &self.param_scalar_array_only,
                self.type_registry,
                &self.entry_copy_params,
                &self.call_tree_read_only_params,
                &|ty| self.literal_releases && self.copies_as_value_struct(ty),
                &self.literal_lend_params,
                &self.fresh_array_returns,
                &|ty| if self.literal_releases { self.release_array_elem(ty) } else { None },
                &self.fresh_wrapped_array_returns,
                &|ty| {
                    if (self.block_array_release || self.snapshot_captured_arrays)
                        && self.literal_releases
                        && !self.variant_tests_shadowed
                        && !self.option_payload_helpers_shadowed
                    {
                        self.wrapped_release_array(ty)
                    } else {
                        None
                    }
                },
                &self.fresh_scalar_opt_returns,
                &|ty| ty != TypeId::ANY && self.slot_holds_tagged_optional(ty),
                !self.array_push_returns_header,
                self.scalar_option_releases && !super::array_move::stmts_have_bdd_example(&func.body),
            );
        self.arg_temp_regs.clear();
        self.stmt_temp_regs.clear();
        self.temp_object_regs.clear();
        self.temp_object_releases = match self.type_registry {
            Some(registry) if self.block_array_release => {
                let this = &*self;
                super::object_borrow::compute_temp_object_releases(func, registry, &this.borrow_summary, &|ty| {
                    !this.copies_as_value_struct(ty)
                        && !registry
                            .get_type_name(ty)
                            .is_some_and(|name| this.inject_functions.contains_key(&format!("{name}.new")))
                })
            }
            _ => Default::default(),
        };
        self.local_type_name_hints = func
            .params
            .iter()
            .chain(func.locals.iter())
            .enumerate()
            .filter_map(|(index, local)| local.type_name_hint.clone().map(|name| (index, name)))
            .collect();
        self.local_trait_dispatch = func.params.iter().chain(func.locals.iter()).enumerate()
            .filter_map(|(index, local)| local.trait_dispatch_owner.clone().map(|info| (index, info)))
            .collect();

        let mut mir_func = MirFunction::new(func.name.clone(), func.return_type, func.visibility);
        mir_func.closure_box_releases = self.struct_releases;
        let arity = func.params.len();
        if arity <= crate::mir::LambdaBoundaryFacts::MAX_PARAMS
            && self.borrow_summary.has_text_borrows(&func.name)
            && self.closure_text_borrow_runtime_available()
        {
            let mut mask = 0u16;
            for pos in 0..arity {
                if self.borrow_summary.text_param_borrows(&func.name, pos, arity) {
                    mask |= 1 << pos;
                }
            }
            if mask != 0 {
                mir_func.named_text_borrow_word = crate::mir::LambdaBoundaryFacts::arity_field(arity) as u16 | mask;
            }
        }

        // Populate metadata for AOP join point matching
        mir_func.module_path = self.current_module_path();
        mir_func.attributes = self.extract_function_attributes(func);
        mir_func.effects = self.extract_function_effects(func);

        // Propagate layout hints for code locality optimization
        mir_func.layout_phase = func.layout_phase();
        mir_func.is_event_loop_anchor = func.is_event_loop_anchor();

        // Add parameters
        for param in &func.params {
            mir_func.params.push(MirLocal {
                name: param.name.clone(),
                ty: param.ty,
                kind: LocalKind::Parameter,
                is_ghost: param.is_ghost,
            });
        }

        // Add locals
        for local in &func.locals {
            mir_func.locals.push(MirLocal {
                name: local.name.clone(),
                ty: local.ty,
                kind: LocalKind::Local,
                is_ghost: local.is_ghost,
            });
        }

        // Explicit state transition: Idle -> Lowering
        self.begin_function(mir_func, &func.name, func.is_public())?;

        // F1/S6 — site J: copy ordinary declared-value-type struct parameters
        // into a private local before the body runs. Mutable parameters are
        // aliases by contract: in particular, the implicit self parameter of
        // a me method is mutable and every field update must reach the caller.
        // Copying that receiver here made every nested CoreLexer mutation
        // disappear during bootstrap. This mirrors the pure-Simple MIR
        // lowerer's is_me_receiver || is_mut_param exclusion.
        //
        // Must run after begin_function (needs an active block) and before the
        // body is lowered (every read of an ordinary by-value parameter inside
        // the body must see the copy, not the caller's original).
        //
        // Elision: a read-only leaf use of the parameter cannot observe the
        // difference between the copy and the caller's storage, so the copy
        // (an rt_alloc that nothing frees) is skipped. See
        // `struct_param_is_read_only_leaf` and
        // doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md.
        //
        // Free on exit: a copy that is still made is released before every
        // return when only field chains mention the parameter
        // (`returned_struct_free::param_copy_exit_plan`, `emit_param_copy_frees`).
        //
        // A bare pass to a parameter the callee copies on entry and never
        // keeps (`entry_copy_params`) does not let the copy escape either,
        // and when every other mention is a scalar field read the copy's
        // deep-copied inner blocks are freed with it
        // (`returned_struct_free::param_copy_exit_plan`).
        let mut freed_param_copies: Vec<ParamCopyFree> = Vec::new();
        let mut freed_array_param_copies: Vec<ArrayParamCopyFree> = Vec::new();
        self.param_copy_lends.clear();
        self.param_copy_lend_bad.clear();
        self.param_copy_binds.clear();
        self.param_copy_binds_ok.clear();
        self.fresh_value_struct_regs.clear();
        self.uncopied_struct_params.clear();
        self.uncopied_for_struct_locals.clear();
        self.uncopied_for_array_locals.clear();
        self.uncopied_shared_locals.clear();
        self.uncopied_lambda_captures.clear();
        self.fresh_wrapped_subject_locals.clear();
        self.current_call_is_return_value = false;
        self.current_func_local_types = func
            .params
            .iter()
            .map(|p| p.ty)
            .chain(func.locals.iter().map(|l| l.ty))
            .collect();
        self.return_value_exprs.clear();
        Self::collect_explicit_return_leaves_in_stmts(&func.body, &mut self.return_value_exprs);
        if func.return_type != TypeId::VOID {
            Self::collect_tail_stmt_return_leaves(&func.body, &mut self.return_value_exprs);
        }
        self.aliased_struct_params = func
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.is_mutable() && self.copies_as_value_struct(p.ty))
            .map(|(i, _)| i)
            .collect();
        self.dead_value_stmts.clear();
        super::returned_struct_free::collect_discarded_calls(
            &func.body,
            func.return_type == TypeId::VOID,
            &|_| true,
            &mut self.dead_value_stmts,
        );
        (self.local_place_origins, self.fresh_non_escaping_array_locals) =
            self.compute_local_place_origins_and_fresh_arrays(func.params.len(), &func.body);
        self.struct_copy_elided_lets = self.plan_struct_copy_elided_lets(func.params.len(), &func.body);
        self.struct_push_elided_args = self.plan_struct_push_elided_args(&func.body);
        self.single_place_array_struct_copies = self.plan_single_place_array_struct_copies(func);
        for (i, param) in func.params.iter().enumerate() {
            let mut copied_param = false;
            if self.site_j_keeps_entry_copy(func, i) {
                if let Some((incoming, copy)) = self.copy_param_if_value_type(i, param.ty)? {
                    copied_param = true;
                    // The exit free is a struct release: the sandbox lane
                    // (`with_struct_releases(false)`) has no `rt_free` import.
                    if !self.struct_releases {
                        continue;
                    }
                    let Some(plan) = super::returned_struct_free::param_copy_exit_plan(
                        func,
                        i,
                        &self.entry_copy_params,
                        &self.call_tree_read_only_params,
                        &self.struct_return_releases.closure_arg_exempt,
                        &|t| self.copies_as_value_struct(t),
                    )
                    else {
                        continue;
                    };
                    let inner = if plan.scalar_only {
                        self.entry_copy_deep_value_fields(param.ty)
                    } else {
                        Vec::new()
                    };
                    for bind in &plan.binds {
                        self.param_copy_binds.insert(*bind, i);
                    }
                    for (call, callee, pos) in plan.lends {
                        self.param_copy_lends
                            .entry(call)
                            .or_default()
                            .push((i, callee, pos, false));
                    }
                    let unscoped = self.emit_object_unscoped_answer(copy)?;
                    freed_param_copies.push(ParamCopyFree {
                        param: i,
                        incoming,
                        copy,
                        unscoped,
                        ty: param.ty,
                        inner,
                    });
                }
            }
            if !copied_param {
                if let Some(&entry_mode) = extra_entry_copy_map.get(&i) {
                    match entry_mode {
                        ExtraEntryCopyMode::Unconditional => {
                            let incoming = self.lower_local_expr(i, param.ty)?;
                            let copy = self.copy_returned_value_if_needed(incoming, param.ty)?;
                            if copy != incoming {
                                copied_param = true;
                                self.with_func(|mir_fn, current_block| {
                                    let addr = mir_fn.new_vreg();
                                    let block = mir_fn.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::LocalAddr {
                                        dest: addr,
                                        local_index: i,
                                    });
                                    block.instructions.push(MirInst::Store {
                                        addr,
                                        value: copy,
                                        ty: param.ty,
                                    });
                                })?;
                                if self.can_free_entry_copied_array_param(func, i, param.ty) {
                                    let unscoped = self.emit_object_unscoped_answer(copy)?;
                                    freed_array_param_copies.push(ArrayParamCopyFree {
                                        incoming,
                                        copy,
                                        unscoped,
                                    });
                                }
                            }
                        }
                        ExtraEntryCopyMode::GuardedUnscoped => {
                            if self.struct_releases
                                && !self.option_payload_helpers_shadowed
                                && !self.borrow_summary.shadows("rt_allocation_owner_identity_v1")
                            {
                                let owner = self.emit_allocation_owner()?;
                                let (copy_block, cont_block) = self.with_func(|mir_fn, current_block| {
                                    let zero = mir_fn.new_vreg();
                                    let unowned = mir_fn.new_vreg();
                                    let copy_block = mir_fn.new_block();
                                    let cont_block = mir_fn.new_block();
                                    let block = mir_fn.block_mut(current_block).unwrap();
                                    block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                                    block.instructions.push(MirInst::BinOp {
                                        dest: unowned,
                                        op: BinOp::Eq,
                                        left: owner,
                                        right: zero,
                                    });
                                    block.terminator = Terminator::Branch {
                                        cond: unowned,
                                        then_block: copy_block,
                                        else_block: cont_block,
                                    };
                                    (copy_block, cont_block)
                                })?;
                                self.set_current_block(copy_block)?;
                                let incoming = self.lower_local_expr(i, param.ty)?;
                                let copy = self.copy_returned_value_if_needed(incoming, param.ty)?;
                                if copy != incoming {
                                    self.with_func(|mir_fn, current_block| {
                                        let addr = mir_fn.new_vreg();
                                        let block = mir_fn.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::LocalAddr {
                                            dest: addr,
                                            local_index: i,
                                        });
                                        block.instructions.push(MirInst::Store {
                                            addr,
                                            value: copy,
                                            ty: param.ty,
                                        });
                                    })?;
                                }
                                self.with_func(|mir_fn, current_block| {
                                    mir_fn.block_mut(current_block).unwrap().terminator =
                                        Terminator::Jump(cont_block);
                                })?;
                                self.set_current_block(cont_block)?;
                            } else if !self.struct_releases {
                                // Sandbox lane has no transient scopes/sessions; unconditional snapshot is safe.
                                let incoming = self.lower_local_expr(i, param.ty)?;
                                let copy = self.copy_returned_value_if_needed(incoming, param.ty)?;
                                if copy != incoming {
                                    copied_param = true;
                                    self.with_func(|mir_fn, current_block| {
                                        let addr = mir_fn.new_vreg();
                                        let block = mir_fn.block_mut(current_block).unwrap();
                                        block.instructions.push(MirInst::LocalAddr {
                                            dest: addr,
                                            local_index: i,
                                        });
                                        block.instructions.push(MirInst::Store {
                                            addr,
                                            value: copy,
                                            ty: param.ty,
                                        });
                                    })?;
                                }
                            }
                        }
                    }
                }
            }
            if !copied_param && self.copies_as_value_struct(param.ty) {
                self.uncopied_struct_params.insert(i);
            }
        }
        let mut mut_array_writebacks: Vec<MutArrayParamWriteback> = Vec::new();
        if !self.array_push_returns_header {
            for (i, param) in func.params.iter().enumerate() {
                let is_array = self
                    .type_registry
                    .and_then(|tr| tr.get_array_element(param.ty))
                    .is_some();
                let is_dict = self
                    .type_registry
                    .and_then(|tr| tr.get(param.ty))
                    .is_some_and(|t| matches!(t, crate::hir::HirType::Dict { .. }));
                if param.is_mutable() && (is_array || is_dict) && Self::body_assigns_local(&func.body, i) {
                    let incoming = self.lower_local_expr(i, param.ty)?;
                    mut_array_writebacks.push(MutArrayParamWriteback {
                        local_idx: i,
                        ty: param.ty,
                        incoming,
                        is_dict,
                    });
                }
            }
        }
        // Lends of literal-bound struct locals are confirmed by the same
        // lowering check as entry-copy lends (`confirm_param_copy_lends`).
        for (call, local, callee, pos) in self.struct_return_releases.literal_lends.clone() {
            self.param_copy_lends
                .entry(call)
                .or_default()
                .push((local, callee, pos, false));
        }

        // Reset last expression value for this function
        self.last_expr_value = None;
        self.dead_append_array_locals = Self::dead_append_array_locals_for_body(&func.body);
        if func.return_type != TypeId::VOID {
            // The final expression is a return use, not an ignored append.
            // Preserve only candidates reachable from that tail; unrelated
            // dead arrays and procedures retain the existing elimination.
            self.dead_append_array_locals.retain(|local_index| {
                !Self::implicit_tail_mentions_array(&func.body, *local_index)
            });
        }

        // Emit function entry path probe for coverage (#674)
        self.emit_function_entry_probe()?;

        // Emit entry contract checks (preconditions, old captures, invariants)
        // based on contract mode
        if let Some(ref contract) = func.contract {
            if self.should_emit_contracts() {
                self.emit_entry_contracts(contract)?;
            }
        }

        // Lower body
        for stmt in &func.body {
            self.lower_stmt(stmt, func.contract.as_ref())?;
        }
        self.check_struct_array_copies_consumed(&func.name)?;

        // Deferred calls may still read a closure snapshot.
        self.emit_deferred_blocks(func.contract.as_ref())?;

        // S1: release proven-unique array locals of the body list. The tail
        // value (never the array itself) is already computed.
        self.emit_block_array_releases(&func.body)?;

        // Handle implicit returns and void function terminators
        let is_void = func.return_type == TypeId::VOID;
        let last_expr = self.last_expr_value;
        let current_is_unreachable = self.with_func(|mir_func, current_block| {
            mir_func
                .block(current_block)
                .is_some_and(|block| matches!(block.terminator, Terminator::Unreachable))
        })?;
        let implicit_ret_vreg = if current_is_unreachable && !is_void {
            if let Some(vreg) = last_expr {
                let tail_ty = super::lowering_stmt::tail_expr_type(&func.body).unwrap_or(TypeId::I64);
                Some(self.narrow_int_for_return(func.return_type, tail_ty, vreg)?)
            } else {
                None
            }
        } else {
            None
        };
        self.with_func(|mir_func, current_block| {
            if let Some(block) = mir_func.block_mut(current_block) {
                if matches!(block.terminator, Terminator::Unreachable) {
                    if is_void {
                        // Void function: return nothing
                        block.terminator = Terminator::Return(None);
                    } else if let Some(vreg) = implicit_ret_vreg {
                        // Non-void function with implicit return: use last expression value
                        block.terminator = Terminator::Return(Some(vreg));
                    }
                    // If no last_expr and not void, leave as Unreachable (will trap - indicates bug)
                }
            }
        })?;

        // A copy that was lent is freed only when EVERY planned lend lowered
        // as the plain call the proof assumed.
        let unconfirmed: HashSet<usize> = self
            .param_copy_lends
            .values()
            .flatten()
            .filter(|(_, _, _, confirmed)| !confirmed)
            .map(|(param, ..)| *param)
            .collect();
        // ...and every planned binding emitted its copy.
        let unbound: HashSet<usize> = self
            .param_copy_binds
            .iter()
            .filter(|(stmt, _)| !self.param_copy_binds_ok.contains(stmt))
            .map(|(_, param)| *param)
            .collect();
        freed_param_copies.retain(|c| {
            !unconfirmed.contains(&c.param) && !unbound.contains(&c.param) && !self.param_copy_lend_bad.contains(&c.param)
        });
        self.param_copy_binds.clear();
        self.param_copy_lends.clear();
        self.emit_mut_array_param_writebacks(&mut_array_writebacks)?;
        self.emit_param_copy_frees(&freed_param_copies)?;
        self.emit_array_param_copy_frees(&freed_array_param_copies)?;
        self.emit_borrowed_param_results(func)?;

        self.drop_unused_collection_write_results()?;
        self.drop_unused_unit_tuples()?;

        self.finish_fresh_object_checks(&func.name)?;

        // Explicit state transition: Lowering -> Idle
        self.end_function()
    }

    fn drop_unused_collection_write_results(&mut self) -> MirLowerResult<()> {
        self.with_func(|mir_func, _| {
            let mut used = HashSet::new();
            for block in &mir_func.blocks {
                for inst in &block.instructions {
                    for reg in inst.uses() {
                        used.insert(reg);
                    }
                }
                for reg in block.terminator.uses() {
                    used.insert(reg);
                }
            }

            for block in &mut mir_func.blocks {
                for inst in &mut block.instructions {
                    if let MirInst::Call { dest, target, .. } = inst {
                        if dest.is_some_and(|reg| !used.contains(&reg))
                            && Self::is_collection_write_result_discardable(target)
                        {
                            *dest = None;
                        }
                    }
                }
            }
        })
    }

    /// A `()` whose value nobody reads (a `case _: ()` arm, an `else: ()`, a
    /// bare `()` statement, the tail of a unit function) lowers to nothing.
    /// An empty `TupleLit` has no effect besides producing the unit value, so
    /// an unread one is dropped instead of becoming an `rt_tuple_new(0)` call.
    /// An arm's tail `()` is first stored into the `if`'s `__if_merge_*` slot;
    /// when every load of that slot is unread, the unit store is dropped too.
    /// A read one stays: the runtime answers it with the shared unit tuple.
    /// Bug: doc/08_tracking/bug/unit_match_arm_allocates_tuple_2026-12-09.md.
    fn drop_unused_unit_tuples(&mut self) -> MirLowerResult<()> {
        self.with_func(|mir_func, _| {
            let unit_regs: HashSet<VReg> = mir_func
                .blocks
                .iter()
                .flat_map(|block| block.instructions.iter())
                .filter_map(|inst| match inst {
                    MirInst::TupleLit { dest, elements } if elements.is_empty() => Some(*dest),
                    _ => None,
                })
                .collect();
            if unit_regs.is_empty() {
                return;
            }
            let mut use_count: HashMap<VReg, usize> = HashMap::new();
            for block in &mir_func.blocks {
                for inst in &block.instructions {
                    inst.for_each_use(|reg| *use_count.entry(reg).or_insert(0) += 1);
                }
                block.terminator.for_each_use(|reg| *use_count.entry(reg).or_insert(0) += 1);
            }
            // `__if_merge_*` slots whose address is only loaded (into unread
            // registers) or stored to: a unit stored there is never observed.
            let param_count = mir_func.params.len();
            let merge_addr: HashMap<VReg, usize> = mir_func
                .blocks
                .iter()
                .flat_map(|block| block.instructions.iter())
                .filter_map(|inst| match inst {
                    MirInst::LocalAddr { dest, local_index } => {
                        let local = local_index.checked_sub(param_count).and_then(|i| mir_func.locals.get(i))?;
                        local.name.starts_with("__if_merge_").then_some((*dest, *local_index))
                    }
                    _ => None,
                })
                .collect();
            // A unit function's tail `if`/`match` returns its merged value; a
            // unit function returns no value (`Return(None)`, as a function
            // whose tail is a plain `()` already does).
            if mir_func.return_type == TypeId::VOID {
                let merge_loads: HashSet<VReg> = mir_func
                    .blocks
                    .iter()
                    .flat_map(|block| block.instructions.iter())
                    .filter_map(|inst| match inst {
                        MirInst::Load { dest, addr, .. } if merge_addr.contains_key(addr) => Some(*dest),
                        _ => None,
                    })
                    .collect();
                for block in &mut mir_func.blocks {
                    if let Terminator::Return(Some(value)) = &block.terminator {
                        if merge_loads.contains(value) {
                            if let Some(count) = use_count.get_mut(value) {
                                *count -= 1;
                            }
                            block.terminator = Terminator::Return(None);
                        }
                    }
                }
            }
            // A nested `if`'s merged value only forwarded into the enclosing
            // `if`'s merge slot is observed exactly when that slot is.
            let mut load_of: HashMap<VReg, usize> = HashMap::new();
            let mut forward_uses: HashMap<VReg, usize> = HashMap::new();
            let mut forwards: Vec<(usize, usize)> = Vec::new();
            let mut observed: HashSet<usize> = HashSet::new();
            for block in &mir_func.blocks {
                for inst in &block.instructions {
                    match inst {
                        MirInst::Load { dest, addr, .. } => {
                            if let Some(local) = merge_addr.get(addr) {
                                load_of.insert(*dest, *local);
                            }
                        }
                        MirInst::Store { value, .. } => {
                            if let Some(local) = merge_addr.get(value) {
                                observed.insert(*local);
                            }
                        }
                        other => other.for_each_use(|reg| {
                            if let Some(local) = merge_addr.get(&reg) {
                                observed.insert(*local);
                            }
                        }),
                    }
                }
                block.terminator.for_each_use(|reg| {
                    if let Some(local) = merge_addr.get(&reg) {
                        observed.insert(*local);
                    }
                });
            }
            for block in &mir_func.blocks {
                for inst in &block.instructions {
                    if let MirInst::Store { addr, value, .. } = inst {
                        if let (Some(target), Some(source)) = (merge_addr.get(addr), load_of.get(value)) {
                            *forward_uses.entry(*value).or_insert(0) += 1;
                            forwards.push((*source, *target));
                        }
                    }
                }
            }
            for (dest, local) in &load_of {
                let uses = use_count.get(dest).copied().unwrap_or(0);
                if uses > forward_uses.get(dest).copied().unwrap_or(0) {
                    observed.insert(*local);
                }
            }
            loop {
                let before = observed.len();
                for (source, target) in &forwards {
                    if observed.contains(target) {
                        observed.insert(*source);
                    }
                }
                if observed.len() == before {
                    break;
                }
            }
            let unobserved = |addr: &VReg| merge_addr.get(addr).is_some_and(|local| !observed.contains(local));
            for block in &mut mir_func.blocks {
                block.instructions.retain(|inst| {
                    !matches!(inst, MirInst::Store { addr, value, .. }
                        if unobserved(addr)
                            && (unit_regs.contains(value)
                                || load_of.get(value).is_some_and(|local| !observed.contains(local))))
                });
            }
            let mut used = HashSet::new();
            for block in &mir_func.blocks {
                for inst in &block.instructions {
                    inst.for_each_use(|reg| {
                        used.insert(reg);
                    });
                }
                block.terminator.for_each_use(|reg| {
                    used.insert(reg);
                });
            }
            for block in &mut mir_func.blocks {
                block.instructions.retain(
                    |inst| !matches!(inst, MirInst::TupleLit { dest, elements } if elements.is_empty() && !used.contains(dest)),
                );
            }
        })
    }

    /// The `rt_*_set` writers are not here: a call to one without a `dest` is
    /// the assignment `a[i] = v`, and codegen stops the program when it wrote
    /// nothing. `a.set(i, v)` answers false instead, read or not, so it keeps
    /// its `dest`.
    fn is_collection_write_result_discardable(target: &CallTarget) -> bool {
        matches!(
            target.name(),
            "rt_typed_bytes_u8_push"
                | "rt_typed_words_u32_push"
                | "rt_typed_words_u64_push"
                | "rt_typed_words_u32_push_known_at"
                | "rt_typed_words_u64_push_known_at"
                | "rt_typed_words_u32_push_known_data_at"
                | "rt_typed_words_u64_push_known_data_at"
                | "rt_typed_words_u32_store_known_data_at"
                | "rt_typed_words_u64_store_known_data_at"
                | "rt_typed_words_i64_push"
                | "rt_typed_f64_push"
        )
    }
}

impl<'a> Default for MirLowerer<'a> {
    fn default() -> Self {
        Self::new()
    }
}

/// Collect every write to a local in `stmts`, as `(local_index, assigned type)`.
///
/// `HirStmt::Let` with an initializer and `HirStmt::Assign` to a bare
/// `HirExprKind::Local` are the two write forms. Every nested block is walked,
/// so a write inside a loop or branch still counts — that is what makes the
/// caller's "exactly one write" test a sound single-assignment check rather
/// than a peephole.
///
/// A `For` loop's `pattern_local` is recorded as a write with the ITERABLE's
/// type, which is deliberately not the element type: it only has to be a write
/// so the loop variable can never look single-assigned to a class.
fn collect_local_writes(stmts: &[HirStmt], out: &mut Vec<(usize, TypeId)>) {
    for stmt in stmts {
        match stmt {
            HirStmt::Let {
                local_index,
                value: Some(value),
                ..
            } => out.push((*local_index, value.ty)),
            HirStmt::Assign { target, value } => {
                if let HirExprKind::Local(idx) = &target.kind {
                    out.push((*idx, value.ty));
                }
            }
            HirStmt::If {
                then_block, else_block, ..
            } => {
                collect_local_writes(then_block, out);
                if let Some(else_block) = else_block {
                    collect_local_writes(else_block, out);
                }
            }
            HirStmt::While { body, .. } | HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
                collect_local_writes(body, out)
            }
            HirStmt::For {
                pattern_local,
                iterable,
                body,
                ..
            } => {
                if let Some(idx) = pattern_local {
                    out.push((*idx, iterable.ty));
                }
                collect_local_writes(body, out);
            }
            _ => {}
        }
    }
}

impl<'a> MirLowerer<'a> {
    pub(super) fn box_value_as_runtime(&mut self, reg: VReg, ty: TypeId) -> MirLowerResult<VReg> {
        if ty == TypeId::U64 {
            return self.box_u64_runtime_value(reg);
        }
        if ty == TypeId::BOOL {
            return self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(boxed),
                    target: CallTarget::from_name("rt_value_bool"),
                    args: vec![reg],
                });
                boxed
            });
        }
        if matches!(ty, TypeId::F32 | TypeId::F64) {
            return self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::BoxFloat { dest: boxed, value: reg });
                boxed
            });
        }
        if matches!(
            ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32
        ) {
            return self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::BoxInt { dest: boxed, value: reg });
                boxed
            });
        }
        Ok(reg)
    }

    pub(super) fn extract_type_and_const_bindings(
        &self,
        ty: TypeId,
    ) -> (HashMap<String, TypeId>, HashMap<String, i64>) {
        let mut type_targets = HashMap::new();
        let mut const_values = HashMap::new();
        let Some(registry) = self.type_registry else {
            return (type_targets, const_values);
        };
        if let Some(consts) = registry.const_generic_bindings(ty) {
            for (k, &v) in consts {
                const_values.insert(k.clone(), v);
            }
        }
        match registry.get(ty) {
            Some(crate::hir::HirType::Struct { type_bindings, .. }) => {
                for (k, &v) in type_bindings {
                    if !const_values.contains_key(k) {
                        type_targets.insert(k.clone(), v);
                    }
                }
            }
            Some(crate::hir::HirType::Array { element, size }) => {
                type_targets.insert("T".to_string(), *element);
                if let Some(n) = size {
                    const_values.insert("N".to_string(), *n as i64);
                }
            }
            _ => {}
        }
        (type_targets, const_values)
    }

    pub(super) fn target_type_name_for_type_id(&self, ty: TypeId) -> Option<String> {
        if let Some(name) = super::lowering_di::builtin_type_name(ty) {
            return Some(name.to_string());
        }
        let registry = self.type_registry?;
        match registry.get(ty) {
            Some(crate::hir::HirType::Struct { name, .. })
            | Some(crate::hir::HirType::Enum { name, .. }) => Some(name.clone()),
            Some(crate::hir::HirType::Array { .. }) => Some("array".to_string()),
            Some(crate::hir::HirType::String) => Some("text".to_string()),
            _ => None,
        }
    }

    fn collect_arg_local_overrides(&mut self, base_func: &HirFunction, args: &[HirExpr]) -> HashMap<usize, TypeId> {
        let mut overrides = HashMap::new();
        let Some(registry) = self.type_registry else {
            return overrides;
        };
        let mut arg_idx = 0usize;
        for (local_idx, param) in base_func.params.iter().enumerate() {
            if param.name == "self" {
                continue;
            }
            let Some(arg) = args.get(arg_idx) else {
                break;
            };
            arg_idx += 1;
            if param.ty != TypeId::ANY {
                continue;
            }
            let arg_ty = self.recover_receiver_type(arg).unwrap_or(arg.ty);
            if arg_ty == TypeId::ANY || arg_ty == TypeId::VOID {
                continue;
            }
            if matches!(
                registry.get(arg_ty),
                Some(
                    crate::hir::HirType::Struct { .. }
                        | crate::hir::HirType::Enum { .. }
                        | crate::hir::HirType::Array { .. }
                )
            ) {
                overrides.insert(local_idx, arg_ty);
            }
        }
        overrides
    }

    pub(super) fn queue_specialization(
        &mut self,
        base_name: &str,
        type_targets: HashMap<String, TypeId>,
        const_values: HashMap<String, i64>,
        local_type_overrides: HashMap<usize, TypeId>,
    ) -> String {
        if type_targets.is_empty() && const_values.is_empty() && local_type_overrides.is_empty() {
            return base_name.to_string();
        }
        let mut sorted_types: Vec<(String, TypeId)> = type_targets.iter().map(|(k, &v)| (k.clone(), v)).collect();
        sorted_types.sort_by(|a, b| a.0.cmp(&b.0));
        let mut sorted_consts: Vec<(String, i64)> = const_values.iter().map(|(k, &v)| (k.clone(), v)).collect();
        sorted_consts.sort_by(|a, b| a.0.cmp(&b.0));
        let mut sorted_locals: Vec<(usize, TypeId)> =
            local_type_overrides.iter().map(|(&k, &v)| (k, v)).collect();
        sorted_locals.sort_by_key(|a| a.0);

        let key = SpecializationKey {
            base_name: base_name.to_string(),
            type_targets: sorted_types,
            const_values: sorted_consts,
            local_overrides: sorted_locals,
        };
        if let Some(existing) = self.specialization_cache.get(&key) {
            return existing.clone();
        }
        let spec_name = format!("{}$__spec_{}", base_name, self.specialization_cache.len());
        self.specialization_cache.insert(key, spec_name.clone());
        self.available_functions.insert(spec_name.clone());
        self.specialization_targets.insert(spec_name.clone(), type_targets.clone());
        if let Some(params) = self.function_param_types.get(base_name).cloned() {
            self.function_param_types.insert(spec_name.clone(), params);
        }
        self.pending_specializations.push(PendingSpecialization {
            spec_name: spec_name.clone(),
            base_name: base_name.to_string(),
            type_targets,
            const_values,
            local_type_overrides,
        });
        spec_name
    }

    pub(super) fn specialize_named_call(
        &mut self,
        base_name: &str,
        args: &[HirExpr],
        receiver_or_ret_ty: Option<TypeId>,
        generic_args: &[TypeId],
    ) -> String {
        let Some(base_func) = self.hir_functions_by_name.get(base_name).cloned() else {
            return base_name.to_string();
        };
        let mut candidate_types: HashMap<String, TypeId> = HashMap::new();
        let mut candidate_consts: HashMap<String, i64> = HashMap::new();

        for (k, &v) in &self.active_type_param_targets {
            candidate_types.insert(k.clone(), v);
        }
        for (k, &v) in &self.active_const_generic_values {
            candidate_consts.insert(k.clone(), v);
        }
        if let Some(ty) = receiver_or_ret_ty {
            let (ty_map, const_map) = self.extract_type_and_const_bindings(ty);
            for (k, v) in ty_map {
                candidate_types.insert(k, v);
            }
            for (k, v) in const_map {
                candidate_consts.insert(k, v);
            }
        }
        if !generic_args.is_empty() {
            let bound_params: Vec<&str> = base_func
                .generic_bounds
                .iter()
                .map(|b| b.type_param.as_str())
                .collect();
            let target_params: Vec<String> = if !bound_params.is_empty() {
                bound_params.into_iter().map(str::to_string).collect()
            } else {
                base_func
                    .generic_params
                    .iter()
                    .filter(|gp| !candidate_types.contains_key(*gp) && !candidate_consts.contains_key(*gp))
                    .cloned()
                    .collect()
            };
            let fallback_params = if target_params.is_empty() {
                base_func.generic_params.clone()
            } else {
                target_params
            };
            for (param, &arg_ty) in fallback_params.iter().zip(generic_args.iter()) {
                if arg_ty != TypeId::ANY && arg_ty != TypeId::VOID {
                    candidate_types.insert(param.clone(), arg_ty);
                }
            }
        }

        let allowed: HashSet<&str> = base_func.generic_params.iter().map(String::as_str).collect();
        let type_targets: HashMap<String, TypeId> = candidate_types
            .into_iter()
            .filter(|(k, _)| allowed.contains(k.as_str()))
            .collect();
        let const_values: HashMap<String, i64> = candidate_consts
            .into_iter()
            .filter(|(k, _)| allowed.contains(k.as_str()))
            .collect();
        let local_overrides = if base_func.name.ends_with(".from_iter") || !type_targets.is_empty() {
            self.collect_arg_local_overrides(&base_func, args)
        } else {
            HashMap::new()
        };

        // A plain call of a generic fn instantiates `T` when it is a value
        // struct, so the concrete-type copy machinery applies to it.
        // i64/f64/text/class/ANY keep the single erased body.
        let inferred = self.infer_value_struct_targets(&base_func, args, true);
        let has_inferred = !inferred.is_empty();
        let mut type_targets = type_targets;
        let mut local_overrides = local_overrides;
        if has_inferred && generic_args.is_empty() && base_func.generic_bounds.is_empty() && const_values.is_empty() {
            // The key is exactly (fn, struct `T`): one specialization per
            // struct type however the call is reached, and no override for a
            // parameter the body now types itself.
            let retyped = super::generic_type_subst::struct_param_types(&base_func, &inferred, &|ty| {
                self.copies_as_value_struct(ty)
            });
            local_overrides.retain(|idx, _| !retyped.contains_key(idx));
            type_targets = inferred;
        } else {
            type_targets.extend(inferred);
        }

        let should_specialize = has_inferred
            || !generic_args.is_empty()
            || !base_func.generic_bounds.is_empty()
            || !const_values.is_empty()
            || !local_overrides.is_empty()
            || (!type_targets.is_empty()
                && (self.unspecialized_template_fns.contains(base_name)
                    || base_func.name.ends_with(".new")
                    || base_func.name.ends_with(".from_iter")
                    || base_func.name.ends_with(".default")));

        if !should_specialize {
            return base_name.to_string();
        }
        self.queue_specialization(base_name, type_targets, const_values, local_overrides)
    }

    /// `T -> struct` bindings read off the static types of a plain call's
    /// arguments, for the non-`mut` parameters declared `T` (or left
    /// unannotated, an implicit type variable keyed `$name`) whose body keeps
    /// an entry copy (`site_j_keeps_entry_copy`; otherwise a specialization
    /// would change nothing). Empty when the callee is not a free fn, has
    /// co-compiled duplicates or a borrow summary (it must not be redirected),
    /// or the argument types disagree.
    pub(super) fn infer_value_struct_targets(
        &mut self,
        base_func: &HirFunction,
        args: &[HirExpr],
        recover: bool,
    ) -> HashMap<String, TypeId> {
        let mut targets: HashMap<String, TypeId> = HashMap::new();
        if base_func.params.first().is_some_and(|p| p.name == "self")
            || self.private_dup_overloads.contains_key(base_func.name.as_str())
            || self.borrow_summary.contains(&base_func.name)
        {
            return targets;
        }
        let mut useful = false;
        for (i, param) in base_func.params.iter().enumerate() {
            let (Some(arg), Some(key)) = (args.get(i), super::generic_type_subst::param_target_key(base_func, param))
            else {
                continue;
            };
            let arg_ty = if recover { self.recover_receiver_type(arg).unwrap_or(arg.ty) } else { arg.ty };
            if !self.copies_as_value_struct(arg_ty) {
                continue;
            }
            if targets.insert(key, arg_ty).is_some_and(|prev| prev != arg_ty) {
                return HashMap::new();
            }
            useful |= self.site_j_keeps_entry_copy(base_func, i);
        }
        if useful {
            targets
        } else {
            HashMap::new()
        }
    }

    pub(super) fn lower_const_generic_expr(&mut self, name: &str) -> MirLowerResult<VReg> {
        let value = self.active_const_generic_values.get(name).copied().unwrap_or(0);
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest, value });
            dest
        })
    }

    fn emit_default_for_type_id(&mut self, target_ty: TypeId) -> MirLowerResult<VReg> {
        match target_ty {
            TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64 => {
                let raw = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt { dest, value: 0 });
                    dest
                })?;
                self.box_value_as_runtime(raw, target_ty)
            }
            TypeId::F32 | TypeId::F64 => {
                let raw = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstFloat { dest, value: 0.0 });
                    dest
                })?;
                self.box_value_as_runtime(raw, target_ty)
            }
            TypeId::BOOL => {
                let raw = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstBool { dest, value: false });
                    dest
                })?;
                self.box_value_as_runtime(raw, target_ty)
            }
            TypeId::STRING => self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstString {
                    dest,
                    value: String::new(),
                });
                dest
            }),
            _ => {
                if let Some(type_name) = self.target_type_name_for_type_id(target_ty) {
                    let base_default = format!("{type_name}.default");
                    if self.available_functions.contains(&base_default) {
                        let callee = self.specialize_named_call(&base_default, &[], Some(target_ty), &[]);
                        return self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::Call {
                                dest: Some(dest),
                                target: CallTarget::from_name(&callee),
                                args: Vec::new(),
                            });
                            dest
                        });
                    }
                }
                let raw = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt { dest, value: 0 });
                    dest
                })?;
                self.box_value_as_runtime(raw, TypeId::I64)
            }
        }
    }

    pub(super) fn lower_type_param_static_call_expr(
        &mut self,
        type_param: &str,
        method: &str,
        args: &[HirExpr],
    ) -> MirLowerResult<VReg> {
        let resolved_target = self.active_type_param_targets.get(type_param).copied();
        if method == "default" && args.is_empty() {
            return self.emit_default_for_type_id(resolved_target.unwrap_or(TypeId::I64));
        }

        let mut arg_regs = Vec::with_capacity(args.len());
        for arg in args {
            arg_regs.push(self.lower_expr(arg)?);
        }

        let base_callee = match resolved_target.and_then(|ty| self.target_type_name_for_type_id(ty)) {
            Some(type_name) => format!("{type_name}.{method}"),
            None if method == "from_iter" => "array.from_iter".to_string(),
            None => method.to_string(),
        };

        let target_callee = self.specialize_named_call(&base_callee, args, resolved_target, &[]);
        let params = self.function_param_types.get(&target_callee).cloned().unwrap_or_default();
        self.coerce_args_for_param_slots(&params, args, &mut arg_regs, false)?;

        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name(&target_callee),
                args: arg_regs,
            });
            dest
        })
    }
}

/// Locals whose DECLARED type is type-erased but whose SINGLE reaching
/// definition is a named class/struct type.
///
/// Conservative by construction — an entry is produced only when all of:
/// * the local is written exactly once anywhere in the function body, so a
///   genuinely polymorphic `Any` local (reassigned with a second type, or
///   assigned in a loop) is never pinned;
/// * the local's own declared type does NOT already resolve to a name, so this
///   only ever ADDS information and can never override a real annotation;
/// * the assigned type resolves to a named `HirType::Struct`. Arrays, dicts and
///   tuples are excluded on purpose: they share the same TypeId range as
///   classes (measured: array `TypeId(18)`, dict `TypeId(19)`, class
///   `TypeId(16)`), and they are exactly the receivers the builtin-collection
///   routing exists to serve, so pinning one would regress bug #62.
fn compute_single_assignment_class_types(
    func: &HirFunction,
    registry: Option<&crate::hir::TypeRegistry>,
) -> HashMap<usize, TypeId> {
    let Some(registry) = registry else {
        return HashMap::new();
    };

    let mut writes: Vec<(usize, TypeId)> = Vec::new();
    collect_local_writes(&func.body, &mut writes);

    let mut counts: HashMap<usize, usize> = HashMap::new();
    for (idx, _) in &writes {
        *counts.entry(*idx).or_insert(0) += 1;
    }

    let nparams = func.params.len();
    let mut out = HashMap::new();
    for (idx, ty) in writes {
        if counts.get(&idx).copied().unwrap_or(0) != 1 {
            continue;
        }
        // A parameter is bound by the caller, not by this body; its declared
        // type is authoritative and must not be second-guessed.
        if idx < nparams {
            continue;
        }
        // Never override a local that already carries a resolvable name.
        let declared = func.locals.get(idx - nparams).map(|l| l.ty);
        if declared.is_some_and(|d| registry.get_type_name(d).is_some()) {
            continue;
        }
        if registry.get_type_name(ty).is_none() {
            continue;
        }
        if matches!(registry.get(ty), Some(crate::hir::HirType::Struct { .. })) {
            out.insert(idx, ty);
        }
    }
    out
}

/// Returns true when a generic HIR function's unspecialized body contains a
/// `TypeParamStaticCall` (such as `C.from_iter(self)`) whose receiver is one
/// of `func.generic_params` and whose unspecialized fallback callee does not
/// exist in `available_functions`.
///
/// Such bodies are specialization-only templates: lowering them unspecialized
/// emits a dangling external call (e.g., `array.from_iter` ->
/// `array_dot_from_iter`), and rooting them in a trait vtable defeats
/// reachability pruning even when `main` never calls the method or only calls
/// monomorphized `$__spec_*` instances.
fn hir_func_has_unresolved_type_param_static_call(func: &HirFunction, available: &HashSet<String>) -> bool {
    if func.generic_params.is_empty() {
        return false;
    }
    stmts_have_unresolved_type_param_static_call(&func.body, &func.generic_params, available)
}

fn stmts_have_unresolved_type_param_static_call(
    stmts: &[HirStmt],
    generic_params: &[String],
    available: &HashSet<String>,
) -> bool {
    stmts.iter().any(|stmt| match stmt {
        HirStmt::Let { value, .. } => value
            .as_ref()
            .is_some_and(|e| expr_has_unresolved_type_param_static_call(e, generic_params, available)),
        HirStmt::Assign { target, value } => {
            expr_has_unresolved_type_param_static_call(target, generic_params, available)
                || expr_has_unresolved_type_param_static_call(value, generic_params, available)
        }
        HirStmt::Return(value) => value
            .as_ref()
            .is_some_and(|e| expr_has_unresolved_type_param_static_call(e, generic_params, available)),
        HirStmt::Expr(expr)
        | HirStmt::Assert { condition: expr, .. }
        | HirStmt::Assume { condition: expr, .. }
        | HirStmt::Admit { condition: expr, .. } => {
            expr_has_unresolved_type_param_static_call(expr, generic_params, available)
        }
        HirStmt::If {
            condition,
            then_block,
            else_block,
            ..
        } => {
            expr_has_unresolved_type_param_static_call(condition, generic_params, available)
                || stmts_have_unresolved_type_param_static_call(then_block, generic_params, available)
                || else_block
                    .as_ref()
                    .is_some_and(|b| stmts_have_unresolved_type_param_static_call(b, generic_params, available))
        }
        HirStmt::While { condition, body, .. } => {
            expr_has_unresolved_type_param_static_call(condition, generic_params, available)
                || stmts_have_unresolved_type_param_static_call(body, generic_params, available)
        }
        HirStmt::For { iterable, body, .. } => {
            expr_has_unresolved_type_param_static_call(iterable, generic_params, available)
                || stmts_have_unresolved_type_param_static_call(body, generic_params, available)
        }
        HirStmt::Loop { body, .. } | HirStmt::Defer { body } => {
            stmts_have_unresolved_type_param_static_call(body, generic_params, available)
        }
        HirStmt::InlineAsm { operands, .. } => operands
            .iter()
            .any(|op| expr_has_unresolved_type_param_static_call(&op.expr, generic_params, available)),
        HirStmt::Calc { steps } => steps
            .iter()
            .any(|s| expr_has_unresolved_type_param_static_call(&s.expr, generic_params, available)),
        HirStmt::Break | HirStmt::Continue | HirStmt::ProofHint { .. } => false,
    })
}

fn expr_has_unresolved_type_param_static_call(
    expr: &HirExpr,
    generic_params: &[String],
    available: &HashSet<String>,
) -> bool {
    match &expr.kind {
        HirExprKind::TypeParamStaticCall {
            type_param,
            method,
            args,
            ..
        } => {
            if method != "default" && generic_params.iter().any(|gp| gp == type_param) {
                let fallback = if method == "from_iter" {
                    "array.from_iter"
                } else {
                    method.as_str()
                };
                if !available.contains(fallback) {
                    return true;
                }
            }
            args.iter()
                .any(|arg| expr_has_unresolved_type_param_static_call(arg, generic_params, available))
        }
        HirExprKind::Binary { left, right, .. } => {
            expr_has_unresolved_type_param_static_call(left, generic_params, available)
                || expr_has_unresolved_type_param_static_call(right, generic_params, available)
        }
        HirExprKind::Unary { operand, .. }
        | HirExprKind::FieldAccess { receiver: operand, .. }
        | HirExprKind::Ref(operand)
        | HirExprKind::Deref(operand)
        | HirExprKind::PointerNew { value: operand, .. }
        | HirExprKind::Cast { expr: operand, .. }
        | HirExprKind::Lambda { body: operand, .. }
        | HirExprKind::Yield(operand)
        | HirExprKind::GeneratorCreate { body: operand }
        | HirExprKind::FutureCreate { body: operand }
        | HirExprKind::Await(operand)
        | HirExprKind::ActorSpawn { body: operand }
        | HirExprKind::ContractOld(operand)
        | HirExprKind::NeighborAccess { array: operand, .. } => {
            expr_has_unresolved_type_param_static_call(operand, generic_params, available)
        }
        HirExprKind::Call { func, args } => {
            expr_has_unresolved_type_param_static_call(func, generic_params, available)
                || args
                    .iter()
                    .any(|arg| expr_has_unresolved_type_param_static_call(arg, generic_params, available))
        }
        HirExprKind::MethodCall { receiver, args, .. } => {
            expr_has_unresolved_type_param_static_call(receiver, generic_params, available)
                || args
                    .iter()
                    .any(|arg| expr_has_unresolved_type_param_static_call(arg, generic_params, available))
        }
        HirExprKind::Index { receiver, index } => {
            expr_has_unresolved_type_param_static_call(receiver, generic_params, available)
                || expr_has_unresolved_type_param_static_call(index, generic_params, available)
        }
        HirExprKind::Tuple(items)
        | HirExprKind::Array(items)
        | HirExprKind::VecLiteral(items)
        | HirExprKind::StructInit { fields: items, .. }
        | HirExprKind::BuiltinCall { args: items, .. }
        | HirExprKind::GpuIntrinsic { args: items, .. } => items
            .iter()
            .any(|item| expr_has_unresolved_type_param_static_call(item, generic_params, available)),
        HirExprKind::ArrayRepeat { value, count } => {
            expr_has_unresolved_type_param_static_call(value, generic_params, available)
                || expr_has_unresolved_type_param_static_call(count, generic_params, available)
        }
        HirExprKind::Dict(pairs) => pairs.iter().any(|(k, v)| {
            expr_has_unresolved_type_param_static_call(k, generic_params, available)
                || expr_has_unresolved_type_param_static_call(v, generic_params, available)
        }),
        HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            expr_has_unresolved_type_param_static_call(condition, generic_params, available)
                || expr_has_unresolved_type_param_static_call(then_branch, generic_params, available)
                || else_branch
                    .as_ref()
                    .is_some_and(|e| expr_has_unresolved_type_param_static_call(e, generic_params, available))
        }
        HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
            stmts_have_unresolved_type_param_static_call(stmts, generic_params, available)
        }
        HirExprKind::LetIn { value, body, .. } => {
            expr_has_unresolved_type_param_static_call(value, generic_params, available)
                || expr_has_unresolved_type_param_static_call(body, generic_params, available)
        }
        HirExprKind::Integer(_)
        | HirExprKind::Float(_)
        | HirExprKind::String(_)
        | HirExprKind::Bool(_)
        | HirExprKind::Nil
        | HirExprKind::Local(_)
        | HirExprKind::Global(_)
        | HirExprKind::ConstGeneric(_)
        | HirExprKind::ContractResult => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum EntryAliasTarget {
    ArrayElem(TypeId),
    ValueStruct(TypeId),
}

impl<'a> MirLowerer<'a> {
    pub(super) fn preplan_module_callee_copies(&mut self) {
        let mut eligible: Vec<String> = self
            .hir_functions_by_name
            .iter()
            .filter(|(name, func)| {
                func.generic_params.is_empty()
                    && !self.private_dup_overloads.contains_key(name.as_str())
                    && !self.unspecialized_template_fns.contains(name.as_str())
                    && !self
                        .type_registry
                        .and_then(|registry| {
                            super::receiver_field_rewrite::ReceiverFieldRewrite::for_function(
                                func,
                                registry,
                                &self.global_types,
                                &self.available_functions,
                                &self.function_value_globals,
                                &self.imported_function_names,
                            )
                        })
                        .is_some_and(|ctx| ctx.body_has_candidate(&func.body))
            })
            .map(|(name, _)| name.clone())
            .collect();
        eligible.sort();

        for _ in 0..3 {
            let mut next_copies: HashSet<usize> = HashSet::new();
            for fname in &eligible {
                let func = &self.hir_functions_by_name[fname];
                let extra_set: HashSet<usize> = self
                    .compute_entry_copied_wrapped_and_array_params(func)
                    .into_iter()
                    .collect();
                let hoisted_by_stmt = self.collect_hoisted_exit_windows(&func.body);
                let (out, _, _) = self.plan_stored_array_copies(
                    &func.body,
                    &func.params.iter().map(|p| p.is_mutable()).collect::<Vec<_>>(),
                    &func.params.iter().map(|p| p.ty).collect::<Vec<_>>(),
                    &func.locals.iter().map(|l| l.ty).collect::<Vec<_>>(),
                    func.contract.is_some() || func.has_suspension,
                    &hoisted_by_stmt,
                    &extra_set,
                );
                next_copies.extend(out);
            }
            if next_copies == self.preplanned_callee_copies {
                break;
            }
            self.preplanned_callee_copies = next_copies;
        }
    }

    pub(super) fn compute_entry_copied_wrapped_and_array_params(&self, func: &HirFunction) -> Vec<usize> {
        self.compute_entry_copied_wrapped_and_array_params_with_modes(func)
            .into_iter()
            .filter_map(|(idx, mode)| (mode == ExtraEntryCopyMode::Unconditional).then_some(idx))
            .collect()
    }

    pub(super) fn compute_entry_copied_wrapped_and_array_params_with_modes(
        &self,
        func: &HirFunction,
    ) -> Vec<(usize, ExtraEntryCopyMode)> {
        if super::stored_array_copy::is_pointer_identity_callee(&func.name) {
            return Vec::new();
        }
        let Some(registry) = self.type_registry else {
            return Vec::new();
        };
        let mut has_transient_control: Option<bool> = None;
        let mut out = Vec::new();
        for (i, param) in func.params.iter().enumerate() {
            if param.is_mutable() || self.copies_as_value_struct(param.ty) {
                continue;
            }
            let targets = self.collect_param_entry_alias_targets(registry, func, i, param.ty);
            if targets.is_empty() {
                continue;
            }
            if self.stmts_pass_aliased_to_pointer_identity_callee(func, i, &targets) {
                continue;
            }
            if targets
                .iter()
                .copied()
                .any(|target| self.param_target_needs_entry_copy(func, i, target))
            {
                let transient_ctrl =
                    *has_transient_control.get_or_insert_with(|| self.func_tree_has_transient_scope_control(func));
                let mode = if transient_ctrl || self.param_may_escape_after_entry_copy(func, i, &targets) {
                    ExtraEntryCopyMode::GuardedUnscoped
                } else {
                    ExtraEntryCopyMode::Unconditional
                };
                out.push((i, mode));
            }
        }
        out
    }

    fn collect_param_entry_alias_targets(
        &self,
        registry: &crate::hir::TypeRegistry,
        func: &HirFunction,
        param_idx: usize,
        ty: TypeId,
    ) -> Vec<EntryAliasTarget> {
        let mut targets = Vec::new();
        if let Some(elem_ty) = registry.get_array_element(ty) {
            if !self.array_param_is_written_in_body(&func.body, param_idx, &mut HashSet::new(), &mut HashSet::new(), 0) {
                targets.push(EntryAliasTarget::ArrayElem(elem_ty));
                if self.copies_as_value_struct(elem_ty) {
                    targets.push(EntryAliasTarget::ValueStruct(elem_ty));
                }
            }
            return targets;
        }
        let mut push_payload = |pty: TypeId| {
            if self.copies_as_value_struct(pty) {
                let t = EntryAliasTarget::ValueStruct(pty);
                if !targets.contains(&t) {
                    targets.push(t);
                }
            } else if let Some(elem_ty) = registry.get_array_element(pty) {
                if !self.wrapped_array_param_is_written_in_body(&func.body, param_idx) {
                    let t = EntryAliasTarget::ArrayElem(elem_ty);
                    if !targets.contains(&t) {
                        targets.push(t);
                    }
                }
            }
        };
        if let Some(inner) = super::stored_array_copy::optional_container_inner(registry, ty) {
            push_payload(inner);
            return targets;
        }
        match registry.get(ty) {
            Some(crate::hir::HirType::Enum { name, variants, .. })
                if name == "Result" || name.starts_with("Result<") =>
            {
                for (vname, payload) in variants {
                    if matches!(vname.as_str(), "Ok" | "Err") {
                        if let Some([pty]) = payload.as_deref() {
                            push_payload(*pty);
                        }
                    }
                }
            }
            Some(crate::hir::HirType::Tuple(items)) => {
                for &item in items {
                    push_payload(item);
                }
            }
            _ => {}
        }
        targets
    }

    fn param_target_needs_entry_copy(
        &self,
        func: &HirFunction,
        param_idx: usize,
        target: EntryAliasTarget,
    ) -> bool {
        if !Self::stmts_mention_local(&func.body, param_idx) {
            return false;
        }
        let (global_reaches, sibling_reaches) = match target {
            EntryAliasTarget::ValueStruct(s_ty) => (
                self.global_may_reach_type(s_ty),
                func.params
                    .iter()
                    .enumerate()
                    .any(|(j, pj)| j != param_idx && (pj.ty == s_ty || self.type_reaches(pj.ty, s_ty))),
            ),
            EntryAliasTarget::ArrayElem(elem_ty) => (
                self.global_may_reach_array_elem(elem_ty),
                func.params
                    .iter()
                    .enumerate()
                    .any(|(j, pj)| j != param_idx && self.type_may_reach_array_elem(pj.ty, elem_ty)),
            ),
        };
        if !global_reaches && !sibling_reaches {
            return false;
        }
        let require_global_or_opaque = !sibling_reaches;

        let aliased = self.collect_uncopied_param_aliases(func, param_idx, target);
        let fresh_local_arrays = Self::collect_fresh_local_arrays_for_body(func.params.len(), &func.body);
        let fresh_local_structs = self.collect_fresh_local_structs_for_body(func.params.len(), &func.body);
        let local_lambdas = Self::collect_single_bound_lambdas(func.params.len(), &func.body);
        let mut saw_mutation = false;
        let mut memo = HashMap::new();
        let mut global_memo = HashMap::new();
        self.stmts_mutate_before_reading_aliased(
            &func.body,
            &aliased,
            target,
            require_global_or_opaque,
            &fresh_local_arrays,
            &fresh_local_structs,
            &local_lambdas,
            &mut saw_mutation,
            &mut memo,
            &mut global_memo,
        )
    }

    fn array_elems_may_match(a: TypeId, b: TypeId) -> bool {
        a == b || a == TypeId::ANY || b == TypeId::ANY || !a.is_known() || !b.is_known()
    }

    fn type_may_reach_array_elem(&self, ty: TypeId, target_elem: TypeId) -> bool {
        if ty == TypeId::ANY || !ty.is_known() {
            return true;
        }
        let Some(registry) = self.type_registry else {
            return true;
        };
        let mut seen = HashSet::new();
        let mut stack = vec![ty];
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if t == TypeId::ANY || !t.is_known() {
                return true;
            }
            if let Some(inner) = registry.optional_inner(t) {
                stack.push(inner);
                continue;
            }
            match registry.get(t) {
                Some(crate::hir::HirType::Array { element, .. }) => {
                    if Self::array_elems_may_match(*element, target_elem) {
                        return true;
                    }
                    stack.push(*element);
                }
                Some(crate::hir::HirType::Dict { key, value }) => {
                    stack.push(*key);
                    stack.push(*value);
                }
                Some(crate::hir::HirType::Struct {
                    name,
                    fields,
                    is_generic_template,
                    type_bindings,
                    ..
                }) => {
                    if *is_generic_template || self.trait_infos.is_some_and(|ti| ti.contains_key(name.as_str())) {
                        return true;
                    }
                    stack.extend(fields.iter().map(|(_, f)| *f));
                    stack.extend(type_bindings.values().copied());
                }
                Some(crate::hir::HirType::Enum {
                    variants,
                    is_generic_template,
                    type_bindings,
                    ..
                }) => {
                    if *is_generic_template {
                        return true;
                    }
                    stack.extend(variants.iter().flat_map(|(_, v)| v.iter().flatten().copied()));
                    stack.extend(type_bindings.values().copied());
                }
                Some(crate::hir::HirType::Tuple(items)) | Some(crate::hir::HirType::Union { variants: items }) => {
                    stack.extend(items.iter().copied());
                }
                Some(crate::hir::HirType::LabeledTuple(items)) => {
                    stack.extend(items.iter().map(|(_, f)| *f));
                }
                Some(crate::hir::HirType::Pointer { inner, .. }) | Some(crate::hir::HirType::Promise { inner }) => {
                    stack.push(*inner);
                }
                Some(
                    crate::hir::HirType::Function { .. }
                    | crate::hir::HirType::Mixin { .. }
                    | crate::hir::HirType::ExternClass { .. }
                    | crate::hir::HirType::Any
                    | crate::hir::HirType::Unknown,
                )
                | None => return true,
                _ => {}
            }
        }
        false
    }

    fn global_may_reach_array_elem(&self, target_elem: TypeId) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        self.global_types.iter().any(|(name, t)| {
            let candidate = !self.hir_functions_by_name.contains_key(name)
                && !self.extern_fn_name_set.contains(name)
                && !self.imported_function_names.contains(name)
                && !self.function_param_types.contains_key(name)
                && registry.get_type_name(*t) != Some(name)
                && registry.lookup(name).is_none()
                && !name.contains('.')
                && !self.const_primitive_globals.contains(name);
            candidate && self.type_may_reach_array_elem(*t, target_elem)
        })
    }

    fn array_param_is_written_in_body(
        &self,
        body: &[HirStmt],
        local_idx: usize,
        visited: &mut HashSet<(String, usize)>,
        clean: &mut HashSet<(String, usize)>,
        depth: usize,
    ) -> bool {
        if depth >= 10 {
            return true;
        }
        body.iter()
            .any(|s| self.stmt_writes_array_param(s, local_idx, visited, clean, depth))
    }

    fn stmt_writes_array_param(
        &self,
        stmt: &HirStmt,
        local_idx: usize,
        visited: &mut HashSet<(String, usize)>,
        clean: &mut HashSet<(String, usize)>,
        depth: usize,
    ) -> bool {
        if let HirStmt::Assign { target, value } = stmt {
            if matches!(target.kind, HirExprKind::Index { .. } | HirExprKind::FieldAccess { .. })
                && super::array_move::place_root_local_pub(target) == Some(local_idx)
            {
                return true;
            }
            let target_hits = !matches!(target.kind, HirExprKind::Local(_))
                && self.expr_writes_array_param(target, local_idx, visited, clean, depth);
            return target_hits || self.expr_writes_array_param(value, local_idx, visited, clean, depth);
        }
        super::array_move::stmt_direct_exprs(stmt)
            .into_iter()
            .any(|e| self.expr_writes_array_param(e, local_idx, visited, clean, depth))
            || super::array_move::child_stmt_lists(stmt)
                .into_iter()
                .any(|l| l.iter().any(|s| self.stmt_writes_array_param(s, local_idx, visited, clean, depth)))
    }

    fn expr_writes_array_param(
        &self,
        e: &HirExpr,
        local_idx: usize,
        visited: &mut HashSet<(String, usize)>,
        clean: &mut HashSet<(String, usize)>,
        depth: usize,
    ) -> bool {
        match &e.kind {
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if super::array_move::place_root_local_pub(receiver) == Some(local_idx) {
                    if matches!(
                        method.as_str(),
                        "push"
                            | "pop"
                            | "insert"
                            | "remove"
                            | "remove_at"
                            | "clear"
                            | "sort"
                            | "sort_by"
                            | "reverse"
                            | "set"
                            | "append"
                            | "extend"
                            | "push_all"
                            | "fill"
                            | "swap"
                            | "truncate"
                            | "resize"
                            | "retain"
                            | "dedup"
                            | "shift"
                            | "unshift"
                            | "splice"
                            | "write_span"
                            | "drain"
                    ) {
                        return true;
                    }
                    if !self.private_dup_overloads.contains_key(method.as_str()) {
                        if let Some(uf) = self.hir_functions_by_name.get(method.as_str()) {
                            if let Some((cidx, cp)) = uf.params.iter().enumerate().find(|(_, p)| p.name != "self") {
                                if cp.is_mutable() {
                                    return true;
                                }
                                let key = (method.clone(), cidx);
                                if clean.contains(&key) {
                                    // Already proven non-writing in this query.
                                } else if !visited.insert(key.clone()) {
                                    return true;
                                } else {
                                    let w =
                                        self.array_param_is_written_in_body(&uf.body, cidx, visited, clean, depth + 1);
                                    visited.remove(&key);
                                    if w {
                                        return true;
                                    }
                                    clean.insert(key);
                                }
                            }
                        } else if self.imported_function_names.contains(method.as_str()) {
                            return true;
                        }
                    } else {
                        return true;
                    }
                }
                for (pos, a) in args.iter().enumerate() {
                    if super::array_move::place_root_local_pub(a) == Some(local_idx) {
                        if self.method_arg_may_write_array(receiver.ty, method, pos, visited, clean, depth) {
                            return true;
                        }
                    }
                }
            }
            HirExprKind::Call { func, args } => {
                if !super::stored_array_copy::is_wrap_ctor(func) {
                    match &func.kind {
                        HirExprKind::Global(callee) => {
                            for (pos, a) in args.iter().enumerate() {
                                if super::array_move::place_root_local_pub(a) == Some(local_idx)
                                    && self.call_arg_may_write_array(callee, pos, args.len(), visited, clean, depth)
                                {
                                    return true;
                                }
                            }
                        }
                        _ => {
                            if args
                                .iter()
                                .any(|a| super::array_move::place_root_local_pub(a) == Some(local_idx))
                            {
                                return true;
                            }
                        }
                    }
                }
            }
            HirExprKind::TypeParamStaticCall { args, .. } => {
                if args
                    .iter()
                    .any(|a| super::array_move::place_root_local_pub(a) == Some(local_idx))
                {
                    return true;
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                if stmts
                    .iter()
                    .any(|s| self.stmt_writes_array_param(s, local_idx, visited, clean, depth))
                {
                    return true;
                }
            }
            _ => {}
        }
        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        children
            .into_iter()
            .any(|c| self.expr_writes_array_param(c, local_idx, visited, clean, depth))
    }

    fn call_arg_may_write_array(
        &self,
        callee: &str,
        pos: usize,
        nargs: usize,
        visited: &mut HashSet<(String, usize)>,
        clean: &mut HashSet<(String, usize)>,
        depth: usize,
    ) -> bool {
        if super::stored_array_copy::is_runtime_release_callee(callee) && pos == 0 && nargs == 1 {
            return false;
        }
        if self.private_dup_overloads.contains_key(callee) || self.function_value_globals.contains(callee) {
            return true;
        }
        if let Some(cf) = self.hir_functions_by_name.get(callee) {
            let Some((cidx, cp)) = cf.params.iter().enumerate().filter(|(_, p)| p.name != "self").nth(pos) else {
                return true;
            };
            if cp.is_mutable() {
                return true;
            }
            let key = (callee.to_string(), cidx);
            if clean.contains(&key) {
                return false;
            }
            if !visited.insert(key.clone()) {
                return true;
            }
            let hit = self.array_param_is_written_in_body(&cf.body, cidx, visited, clean, depth + 1);
            visited.remove(&key);
            if !hit {
                clean.insert(key);
            }
            return hit;
        }
        if self.imported_function_names.contains(callee) {
            return !self
                .imported_readonly_params
                .get(callee)
                .and_then(|row| row.get(pos))
                .copied()
                .unwrap_or(false);
        }
        !Self::is_readonly_runtime_intrinsic(callee)
    }

    fn method_arg_may_write_array(
        &self,
        recv_ty: TypeId,
        method: &str,
        pos: usize,
        visited: &mut HashSet<(String, usize)>,
        clean: &mut HashSet<(String, usize)>,
        depth: usize,
    ) -> bool {
        let Some(registry) = self.type_registry else {
            return true;
        };
        if self.is_builtin_container(recv_ty) || Self::is_pure_primitive_scalar(recv_ty) {
            if self.private_dup_overloads.contains_key(method) {
                return true;
            }
            if let Some(uf) = self.hir_functions_by_name.get(method) {
                let Some((cidx, cp)) = uf
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| p.name != "self")
                    .nth(pos + 1)
                else {
                    return true;
                };
                if cp.is_mutable() {
                    return true;
                }
                let key = (method.to_string(), cidx);
                if clean.contains(&key) {
                    return false;
                }
                if !visited.insert(key.clone()) {
                    return true;
                }
                let hit = self.array_param_is_written_in_body(&uf.body, cidx, visited, clean, depth + 1);
                visited.remove(&key);
                if !hit {
                    clean.insert(key);
                }
                return hit;
            }
            return self.imported_function_names.contains(method);
        }
        let Some(type_name) = registry.get_type_name(recv_ty) else {
            return true;
        };
        if self.trait_infos.is_some_and(|ti| ti.contains_key(type_name)) {
            return true;
        }
        let qualified = format!("{type_name}.{method}");
        self.call_arg_may_write_array(&qualified, pos, usize::MAX, visited, clean, depth)
    }

    fn wrapped_array_param_is_written_in_body(&self, body: &[HirStmt], param_idx: usize) -> bool {
        let mut extracted = HashSet::new();
        extracted.insert(param_idx);
        super::returned_struct_free::visit_lists(body, &mut |list| {
            for s in list {
                if let HirStmt::Let {
                    local_index,
                    value: Some(v),
                    ..
                } = s
                {
                    if extracted.iter().any(|&l| Self::expr_mentions_local(v, l)) {
                        extracted.insert(*local_index);
                    }
                }
            }
        });
        let mut clean = HashSet::new();
        extracted
            .into_iter()
            .any(|l| self.array_param_is_written_in_body(body, l, &mut HashSet::new(), &mut clean, 0))
    }

    fn is_fresh_slice_or_copy_expr(e: &HirExpr) -> bool {
        match &e.kind {
            HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. } | HirExprKind::VecLiteral(_) => true,
            HirExprKind::BuiltinCall { name, .. } => matches!(
                name.as_str(),
                "rt_slice"
                    | "rt_array_copy"
                    | "rt_byte_array_new"
                    | "rt_array_new_with_cap"
                    | "rt_array_new_with_cap_u64"
            ),
            HirExprKind::MethodCall { method, .. } => method == "slice",
            HirExprKind::Call { func, .. } => matches!(
                &func.kind,
                HirExprKind::Global(n)
                    if matches!(
                        n.as_str(),
                        "rt_slice"
                            | "rt_array_copy"
                            | "rt_byte_array_new"
                            | "rt_array_new_with_cap"
                            | "rt_array_new_with_cap_u64"
                    )
            ),
            _ => false,
        }
    }

    fn collect_uncopied_param_aliases(
        &self,
        func: &HirFunction,
        param_idx: usize,
        target: EntryAliasTarget,
    ) -> HashSet<usize> {
        let mut aliased = HashSet::new();
        aliased.insert(param_idx);
        let type_carries = |ty: TypeId| match target {
            EntryAliasTarget::ValueStruct(s_ty) => {
                !self.copies_as_value_struct(ty) && (ty == TypeId::ANY || self.type_reaches(ty, s_ty))
            }
            EntryAliasTarget::ArrayElem(elem_ty) => self.type_may_reach_array_elem(ty, elem_ty),
        };
        let scan_expr_letin = |e: &HirExpr, aliased: &mut HashSet<usize>, changed: &mut bool| {
            fn walk_e(
                e: &HirExpr,
                aliased: &mut HashSet<usize>,
                changed: &mut bool,
                type_carries: &dyn Fn(TypeId) -> bool,
            ) {
                if let HirExprKind::LetIn {
                    local_idx,
                    value,
                    body,
                } = &e.kind
                {
                    if ! MirLowerer::is_fresh_slice_or_copy_expr(value)
                        && type_carries(value.ty)
                        && aliased.iter().any(|&a| MirLowerer::expr_mentions_local(value, a))
                        && aliased.insert(*local_idx)
                    {
                        *changed = true;
                    }
                    walk_e(value, aliased, changed, type_carries);
                    walk_e(body, aliased, changed, type_carries);
                    return;
                }
                if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &e.kind {
                    for s in stmts {
                        for se in super::array_move::stmt_direct_exprs(s) {
                            walk_e(se, aliased, changed, type_carries);
                        }
                    }
                    return;
                }
                let mut children = Vec::new();
                super::array_move::expr_children(e, &mut children);
                for c in children {
                    walk_e(c, aliased, changed, type_carries);
                }
            }
            walk_e(e, aliased, changed, &type_carries);
        };

        loop {
            let mut changed = false;
            super::returned_struct_free::visit_lists(&func.body, &mut |list| {
                for stmt in list {
                    match stmt {
                        HirStmt::Let {
                            local_index,
                            ty,
                            value: Some(v),
                        } => {
                            let local_ty = local_index
                                .checked_sub(func.params.len())
                                .and_then(|k| func.locals.get(k).map(|l| l.ty))
                                .unwrap_or(*ty);
                            if !Self::is_fresh_slice_or_copy_expr(v)
                                && type_carries(local_ty)
                                && aliased.iter().any(|&a| Self::expr_mentions_local(v, a))
                                && aliased.insert(*local_index)
                            {
                                changed = true;
                            }
                        }
                        HirStmt::Assign { target: tgt, value } => {
                            if let HirExprKind::Local(dst) = tgt.kind {
                                if !Self::is_fresh_slice_or_copy_expr(value)
                                    && type_carries(tgt.ty)
                                    && aliased.iter().any(|&a| Self::expr_mentions_local(value, a))
                                    && aliased.insert(dst)
                                {
                                    changed = true;
                                }
                            }
                        }
                        _ => {}
                    }
                    for e in super::array_move::stmt_direct_exprs(stmt) {
                        scan_expr_letin(e, &mut aliased, &mut changed);
                    }
                }
            });
            if !changed {
                break;
            }
        }
        aliased
    }

    fn collect_fresh_local_arrays_for_body(param_count: usize, body: &[HirStmt]) -> HashSet<usize> {
        let mut writes: HashMap<usize, bool> = HashMap::new();
        super::returned_struct_free::visit_lists(body, &mut |list| {
            for stmt in list {
                match stmt {
                    HirStmt::Let {
                        local_index,
                        value: Some(v),
                        ..
                    } if *local_index >= param_count => {
                        let ok = Self::is_fresh_slice_or_copy_expr(v);
                        writes
                            .entry(*local_index)
                            .and_modify(|prev| *prev &= ok)
                            .or_insert(ok);
                    }
                    HirStmt::Let {
                        local_index,
                        value: None,
                        ..
                    } if *local_index >= param_count => {
                        writes.insert(*local_index, false);
                    }
                    HirStmt::Assign { target, value } => {
                        if let HirExprKind::Local(dst) = target.kind {
                            if dst >= param_count {
                                let ok = Self::is_fresh_slice_or_copy_expr(value)
                                    || matches!(
                                        &value.kind,
                                        HirExprKind::MethodCall { receiver, method, .. }
                                            if matches!(method.as_str(), "push" | "append" | "insert" | "unshift")
                                                && matches!(receiver.kind, HirExprKind::Local(r) if r == dst)
                                    );
                                writes.entry(dst).and_modify(|prev| *prev &= ok).or_insert(ok);
                            }
                        }
                    }
                    HirStmt::For {
                        pattern_local: Some(p),
                        ..
                    } if *p >= param_count => {
                        writes.insert(*p, false);
                    }
                    _ => {}
                }
            }
        });
        writes
            .into_iter()
            .filter_map(|(idx, ok)| ok.then_some(idx))
            .collect()
    }

    fn collect_fresh_local_structs_for_body(&self, param_count: usize, body: &[HirStmt]) -> HashSet<usize> {
        let mut writes: HashMap<usize, bool> = HashMap::new();
        super::returned_struct_free::visit_lists(body, &mut |list| {
            for stmt in list {
                match stmt {
                    HirStmt::Let {
                        local_index,
                        ty,
                        value: Some(v),
                    } if *local_index >= param_count => {
                        let ok = matches!(v.kind, HirExprKind::StructInit { .. }) && self.copies_as_value_struct(*ty);
                        writes
                            .entry(*local_index)
                            .and_modify(|prev| *prev &= ok)
                            .or_insert(ok);
                    }
                    HirStmt::Assign { target, value } => {
                        if let HirExprKind::Local(dst) = target.kind {
                            if dst >= param_count {
                                let ok = matches!(value.kind, HirExprKind::StructInit { .. })
                                    && self.copies_as_value_struct(target.ty);
                                writes.entry(dst).and_modify(|prev| *prev &= ok).or_insert(ok);
                            }
                        }
                    }
                    HirStmt::For {
                        pattern_local: Some(p),
                        ..
                    } if *p >= param_count => {
                        writes.insert(*p, false);
                    }
                    _ => {}
                }
            }
        });
        writes
            .into_iter()
            .filter_map(|(idx, ok)| ok.then_some(idx))
            .collect()
    }

    fn collect_single_bound_lambdas(param_count: usize, body: &[HirStmt]) -> HashMap<usize, HirExpr> {
        let mut candidates: HashMap<usize, Option<HirExpr>> = HashMap::new();
        super::returned_struct_free::visit_lists(body, &mut |list| {
            for stmt in list {
                match stmt {
                    HirStmt::Let {
                        local_index,
                        value: Some(v),
                        ..
                    } if *local_index >= param_count => {
                        if let HirExprKind::Lambda { body: lbody, .. } = &v.kind {
                            candidates
                                .entry(*local_index)
                                .and_modify(|slot| *slot = None)
                                .or_insert_with(|| Some((**lbody).clone()));
                        } else {
                            candidates.insert(*local_index, None);
                        }
                    }
                    HirStmt::Let {
                        local_index,
                        value: None,
                        ..
                    } if *local_index >= param_count => {
                        candidates.insert(*local_index, None);
                    }
                    HirStmt::Assign { target, .. } => {
                        if let HirExprKind::Local(dst) = target.kind {
                            if dst >= param_count {
                                candidates.insert(dst, None);
                            }
                        }
                    }
                    _ => {}
                }
            }
        });
        candidates
            .into_iter()
            .filter_map(|(k, v)| v.map(|expr| (k, expr)))
            .collect()
    }

    fn is_reaching_candidate_global_name(&self, name: &str, target: EntryAliasTarget) -> bool {
        let Some(registry) = self.type_registry else {
            return true;
        };
        let Some(&t) = self.global_types.get(name) else {
            return false;
        };
        let candidate = !self.hir_functions_by_name.contains_key(name)
            && !self.extern_fn_name_set.contains(name)
            && !self.imported_function_names.contains(name)
            && !self.function_param_types.contains_key(name)
            && registry.get_type_name(t) != Some(name)
            && registry.lookup(name).is_none()
            && !name.contains('.')
            && !self.const_primitive_globals.contains(name);
        if !candidate {
            return false;
        }
        match target {
            EntryAliasTarget::ValueStruct(s_ty) => t == s_ty || self.type_reaches(t, s_ty),
            EntryAliasTarget::ArrayElem(elem_ty) => self.type_may_reach_array_elem(t, elem_ty),
        }
    }

    fn stmts_touch_reaching_global_or_opaque(
        &self,
        stmts: &[HirStmt],
        target: EntryAliasTarget,
        local_lambdas: &HashMap<usize, HirExpr>,
        visited: &mut HashSet<String>,
        global_memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        depth: usize,
    ) -> bool {
        if depth >= 12 {
            return true;
        }
        stmts.iter().any(|stmt| {
            matches!(stmt, HirStmt::InlineAsm { .. })
                || super::array_move::stmt_direct_exprs(stmt).into_iter().any(|e| {
                    self.expr_touches_reaching_global_or_opaque(e, target, local_lambdas, visited, global_memo, depth)
                })
                || super::array_move::child_stmt_lists(stmt).into_iter().any(|l| {
                    self.stmts_touch_reaching_global_or_opaque(l, target, local_lambdas, visited, global_memo, depth)
                })
        })
    }

    fn expr_touches_reaching_global_or_opaque(
        &self,
        e: &HirExpr,
        target: EntryAliasTarget,
        local_lambdas: &HashMap<usize, HirExpr>,
        visited: &mut HashSet<String>,
        global_memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        depth: usize,
    ) -> bool {
        if matches!(e.kind, HirExprKind::Lambda { .. }) {
            return false;
        }
        if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &e.kind {
            return self.stmts_touch_reaching_global_or_opaque(
                stmts,
                target,
                local_lambdas,
                visited,
                global_memo,
                depth,
            );
        }
        if self.expr_node_touches_reaching_global_or_opaque(e, target, local_lambdas, visited, global_memo, depth) {
            return true;
        }
        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        children.into_iter().any(|c| {
            self.expr_touches_reaching_global_or_opaque(c, target, local_lambdas, visited, global_memo, depth)
        })
    }

    fn expr_node_touches_reaching_global_or_opaque(
        &self,
        e: &HirExpr,
        target: EntryAliasTarget,
        local_lambdas: &HashMap<usize, HirExpr>,
        visited: &mut HashSet<String>,
        global_memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        depth: usize,
    ) -> bool {
        let Some(registry) = self.type_registry else {
            return true;
        };
        match &e.kind {
            HirExprKind::Global(name) => self.is_reaching_candidate_global_name(name, target),
            HirExprKind::Call { func, .. } => {
                if super::stored_array_copy::is_wrap_ctor(func) || self.is_pure_callee_enum_ctor(e.ty, func) {
                    return false;
                }
                match &func.kind {
                    HirExprKind::Global(callee) => {
                        self.callee_touches_reaching_global_or_opaque(callee, target, visited, global_memo, depth)
                    }
                    HirExprKind::Local(l) => match local_lambdas.get(l) {
                        Some(lbody) if depth < 12 => self.expr_touches_reaching_global_or_opaque(
                            lbody,
                            target,
                            local_lambdas,
                            visited,
                            global_memo,
                            depth + 1,
                        ),
                        _ => true,
                    },
                    _ => true,
                }
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                let is_opt_or_res = matches!(
                    registry.get(receiver.ty),
                    Some(crate::hir::HirType::Enum { name, .. })
                        if name == "Option"
                            || name == "Result"
                            || name.starts_with("Option<")
                            || name.starts_with("Result<")
                ) || registry.optional_inner(receiver.ty).is_some();
                if self.is_builtin_container(receiver.ty)
                    || Self::is_pure_primitive_scalar(receiver.ty)
                    || is_opt_or_res
                {
                    if self.private_dup_overloads.contains_key(method.as_str()) {
                        return true;
                    }
                    if self.hir_functions_by_name.contains_key(method.as_str())
                        || self.imported_function_names.contains(method.as_str())
                    {
                        return self.callee_touches_reaching_global_or_opaque(
                            method,
                            target,
                            visited,
                            global_memo,
                            depth,
                        );
                    }
                    return args
                        .iter()
                        .any(|a| !self.holds_only_plain_data(a.ty) && !self.is_struct_value(a.ty));
                }
                let Some(type_name) = registry.get_type_name(receiver.ty) else {
                    return true;
                };
                if self.trait_infos.is_some_and(|ti| ti.contains_key(type_name)) {
                    return true;
                }
                let qualified = format!("{type_name}.{method}");
                self.callee_touches_reaching_global_or_opaque(&qualified, target, visited, global_memo, depth)
            }
            HirExprKind::Binary { op, left, right } => {
                let nil = |x: &HirExpr| matches!(x.kind, HirExprKind::Nil);
                let equality = matches!(op, crate::hir::BinOp::Eq | crate::hir::BinOp::NotEq);
                let data = |x: &HirExpr| {
                    self.holds_only_plain_data(x.ty) || (equality && self.equality_runs_no_code(x.ty))
                };
                let scalar_arith = matches!(
                    op,
                    crate::hir::BinOp::Add
                        | crate::hir::BinOp::Sub
                        | crate::hir::BinOp::Mul
                        | crate::hir::BinOp::Div
                        | crate::hir::BinOp::Mod
                        | crate::hir::BinOp::BitAnd
                        | crate::hir::BinOp::BitOr
                        | crate::hir::BinOp::BitXor
                        | crate::hir::BinOp::ShiftLeft
                        | crate::hir::BinOp::ShiftRight
                        | crate::hir::BinOp::Lt
                        | crate::hir::BinOp::Gt
                        | crate::hir::BinOp::LtEq
                        | crate::hir::BinOp::GtEq
                ) && ((Self::is_pure_primitive_scalar(left.ty)
                    && (self.holds_only_plain_data(right.ty) || right.ty == TypeId::ANY))
                    || (Self::is_pure_primitive_scalar(right.ty)
                        && (self.holds_only_plain_data(left.ty) || left.ty == TypeId::ANY)));
                !(scalar_arith || (data(left) && data(right)) || nil(left) || nil(right))
            }
            HirExprKind::Unary { operand, .. } => !self.holds_only_plain_data(operand.ty),
            HirExprKind::Index { receiver, index } => {
                !self.is_builtin_container(receiver.ty)
                    || !(self.holds_only_plain_data(index.ty) || self.equality_runs_no_code(index.ty))
            }
            HirExprKind::BuiltinCall { name, args } => {
                !Self::is_readonly_runtime_intrinsic(name)
                    && !args.iter().all(|a| self.holds_only_plain_data(a.ty))
            }
            HirExprKind::TypeParamStaticCall { .. } | HirExprKind::Await(_) | HirExprKind::Yield(_) => true,
            _ => false,
        }
    }

    fn callee_touches_reaching_global_or_opaque(
        &self,
        callee: &str,
        target: EntryAliasTarget,
        visited: &mut HashSet<String>,
        global_memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        depth: usize,
    ) -> bool {
        if depth >= 12 {
            return true;
        }
        if Self::is_readonly_runtime_intrinsic(callee) || super::stored_array_copy::is_runtime_release_callee(callee) {
            return false;
        }
        if self.private_dup_overloads.contains_key(callee) || self.function_value_globals.contains(callee) {
            return true;
        }
        let key = (callee.to_string(), target);
        if let Some(&cached) = global_memo.get(&key) {
            return cached;
        }
        if let Some(cf) = self.hir_functions_by_name.get(callee) {
            if !visited.insert(callee.to_string()) {
                return false;
            }
            let callee_lambdas = Self::collect_single_bound_lambdas(cf.params.len(), &cf.body);
            let hit = self.stmts_touch_reaching_global_or_opaque(
                &cf.body,
                target,
                &callee_lambdas,
                visited,
                global_memo,
                depth + 1,
            );
            if hit {
                global_memo.insert(key, true);
            } else if depth == 0 {
                for c in visited.iter() {
                    global_memo.insert((c.clone(), target), false);
                }
            }
            return hit;
        }
        if self.imported_function_names.contains(callee)
            && self
                .imported_readonly_params
                .get(callee)
                .is_some_and(|row| !row.is_empty() && row.iter().all(|&b| b))
        {
            return false;
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn stmts_mutate_before_reading_aliased(
        &self,
        stmts: &[HirStmt],
        aliased: &HashSet<usize>,
        target: EntryAliasTarget,
        require_global_or_opaque: bool,
        fresh_arrays: &HashSet<usize>,
        fresh_structs: &HashSet<usize>,
        local_lambdas: &HashMap<usize, HirExpr>,
        saw_mutation: &mut bool,
        memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        global_memo: &mut HashMap<(String, EntryAliasTarget), bool>,
    ) -> bool {
        for stmt in stmts {
            match stmt {
                HirStmt::If {
                    condition,
                    then_block,
                    else_block,
                    ..
                } => {
                    if self.expr_mutates_before_reading_aliased(
                        condition,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        saw_mutation,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    let mut then_mut = *saw_mutation;
                    if self.stmts_mutate_before_reading_aliased(
                        then_block,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        &mut then_mut,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    if Self::stmts_definitely_exit_function(then_block) {
                        then_mut = false;
                    }
                    let mut else_mut = *saw_mutation;
                    if let Some(eb) = else_block {
                        if self.stmts_mutate_before_reading_aliased(
                            eb,
                            aliased,
                            target,
                            require_global_or_opaque,
                            fresh_arrays,
                            fresh_structs,
                            local_lambdas,
                            &mut else_mut,
                            memo,
                            global_memo,
                        ) {
                            return true;
                        }
                        if Self::stmts_definitely_exit_function(eb) {
                            else_mut = false;
                        }
                    }
                    *saw_mutation = then_mut || else_mut;
                }
                HirStmt::While { condition, body, .. } => {
                    if self.expr_mutates_before_reading_aliased(
                        condition,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        saw_mutation,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    let mut loop_mut = *saw_mutation;
                    if self.stmts_mutate_before_reading_aliased(
                        body,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        &mut loop_mut,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    // Second iteration sees mutations from iteration 1.
                    if loop_mut
                        && (self.expr_reads_aliased_payload(condition, aliased, target)
                            || self.stmts_read_aliased_payload(body, aliased, target))
                    {
                        return true;
                    }
                    *saw_mutation |= loop_mut;
                }
                HirStmt::For { iterable, body, .. } => {
                    if self.expr_mutates_before_reading_aliased(
                        iterable,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        saw_mutation,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    let mut loop_mut = *saw_mutation;
                    if self.stmts_mutate_before_reading_aliased(
                        body,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        &mut loop_mut,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    if loop_mut && self.stmts_read_aliased_payload(body, aliased, target) {
                        return true;
                    }
                    *saw_mutation |= loop_mut;
                }
                HirStmt::Loop { body, .. } => {
                    let mut loop_mut = *saw_mutation;
                    if self.stmts_mutate_before_reading_aliased(
                        body,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        &mut loop_mut,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    if loop_mut && self.stmts_read_aliased_payload(body, aliased, target) {
                        return true;
                    }
                    *saw_mutation |= loop_mut;
                }
                HirStmt::Assign { target: tgt, value } => {
                    if self.expr_mutates_before_reading_aliased(
                        value,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        saw_mutation,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    if !matches!(tgt.kind, HirExprKind::Local(_))
                        && self.expr_mutates_before_reading_aliased(
                            tgt,
                            aliased,
                            target,
                            require_global_or_opaque,
                            fresh_arrays,
                            fresh_structs,
                            local_lambdas,
                            saw_mutation,
                            memo,
                            global_memo,
                        )
                    {
                        return true;
                    }
                    let mut gvis = HashSet::new();
                    if self.assign_target_mutates_in_place(tgt, target, fresh_arrays, fresh_structs)
                        && (!require_global_or_opaque
                            || self.expr_touches_reaching_global_or_opaque(
                                tgt,
                                target,
                                local_lambdas,
                                &mut gvis,
                                global_memo,
                                0,
                            ))
                    {
                        *saw_mutation = true;
                    }
                }
                HirStmt::Defer { body } => {
                    let mut visited = HashSet::new();
                    let mut gvis = HashSet::new();
                    if self.stmts_may_mutate_in_place(
                        body,
                        target,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        &mut visited,
                        memo,
                        0,
                    ) && (!require_global_or_opaque
                        || self.stmts_touch_reaching_global_or_opaque(
                            body,
                            target,
                            local_lambdas,
                            &mut gvis,
                            global_memo,
                            0,
                        ))
                    {
                        *saw_mutation = true;
                    }
                }
                HirStmt::InlineAsm { .. } => {
                    *saw_mutation = true;
                }
                _ => {
                    for e in super::array_move::stmt_direct_exprs(stmt) {
                        if self.expr_mutates_before_reading_aliased(
                            e,
                            aliased,
                            target,
                            require_global_or_opaque,
                            fresh_arrays,
                            fresh_structs,
                            local_lambdas,
                            saw_mutation,
                            memo,
                            global_memo,
                        ) {
                            return true;
                        }
                    }
                    if Self::stmt_definitely_exits_function(stmt) {
                        *saw_mutation = false;
                        break;
                    }
                }
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn expr_mutates_before_reading_aliased(
        &self,
        e: &HirExpr,
        aliased: &HashSet<usize>,
        target: EntryAliasTarget,
        require_global_or_opaque: bool,
        fresh_arrays: &HashSet<usize>,
        fresh_structs: &HashSet<usize>,
        local_lambdas: &HashMap<usize, HirExpr>,
        saw_mutation: &mut bool,
        memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        global_memo: &mut HashMap<(String, EntryAliasTarget), bool>,
    ) -> bool {
        if self.is_pure_presence_probe_on_aliased(e, aliased, target) {
            return false;
        }
        match &e.kind {
            HirExprKind::Local(idx) => {
                return *saw_mutation && aliased.contains(idx);
            }
            HirExprKind::Lambda { .. } => {
                return *saw_mutation && aliased.iter().any(|&a| Self::expr_mentions_local(e, a));
            }
            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                if self.expr_mutates_before_reading_aliased(
                    condition,
                    aliased,
                    target,
                    require_global_or_opaque,
                    fresh_arrays,
                    fresh_structs,
                    local_lambdas,
                    saw_mutation,
                    memo,
                    global_memo,
                ) {
                    return true;
                }
                let mut t_mut = *saw_mutation;
                if self.expr_mutates_before_reading_aliased(
                    then_branch,
                    aliased,
                    target,
                    require_global_or_opaque,
                    fresh_arrays,
                    fresh_structs,
                    local_lambdas,
                    &mut t_mut,
                    memo,
                    global_memo,
                ) {
                    return true;
                }
                if Self::expr_definitely_diverges(then_branch) {
                    t_mut = false;
                }
                let mut e_mut = *saw_mutation;
                if let Some(eb) = else_branch {
                    if self.expr_mutates_before_reading_aliased(
                        eb,
                        aliased,
                        target,
                        require_global_or_opaque,
                        fresh_arrays,
                        fresh_structs,
                        local_lambdas,
                        &mut e_mut,
                        memo,
                        global_memo,
                    ) {
                        return true;
                    }
                    if Self::expr_definitely_diverges(eb) {
                        e_mut = false;
                    }
                }
                *saw_mutation = t_mut || e_mut;
                return false;
            }
            HirExprKind::LetIn { value, body, .. } => {
                if self.expr_mutates_before_reading_aliased(
                    value,
                    aliased,
                    target,
                    require_global_or_opaque,
                    fresh_arrays,
                    fresh_structs,
                    local_lambdas,
                    saw_mutation,
                    memo,
                    global_memo,
                ) {
                    return true;
                }
                return self.expr_mutates_before_reading_aliased(
                    body,
                    aliased,
                    target,
                    require_global_or_opaque,
                    fresh_arrays,
                    fresh_structs,
                    local_lambdas,
                    saw_mutation,
                    memo,
                    global_memo,
                );
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                return self.stmts_mutate_before_reading_aliased(
                    stmts,
                    aliased,
                    target,
                    require_global_or_opaque,
                    fresh_arrays,
                    fresh_structs,
                    local_lambdas,
                    saw_mutation,
                    memo,
                    global_memo,
                );
            }
            _ => {}
        }

        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        for c in children {
            if self.expr_mutates_before_reading_aliased(
                c,
                aliased,
                target,
                require_global_or_opaque,
                fresh_arrays,
                fresh_structs,
                local_lambdas,
                saw_mutation,
                memo,
                global_memo,
            ) {
                return true;
            }
        }
        let mut visited = HashSet::new();
        let mut gvis = HashSet::new();
        if self.expr_node_itself_may_mutate_in_place(
            e,
            target,
            fresh_arrays,
            fresh_structs,
            local_lambdas,
            &mut visited,
            memo,
            0,
        ) && (!require_global_or_opaque
            || self.expr_touches_reaching_global_or_opaque(
                e,
                target,
                local_lambdas,
                &mut gvis,
                global_memo,
                0,
            ))
        {
            *saw_mutation = true;
        }
        false
    }

    fn is_pure_presence_probe_on_aliased(
        &self,
        e: &HirExpr,
        aliased: &HashSet<usize>,
        target: EntryAliasTarget,
    ) -> bool {
        if !matches!(target, EntryAliasTarget::ValueStruct(_)) {
            return false;
        }
        let is_aliased_local = |arg: &HirExpr| matches!(arg.kind, HirExprKind::Local(idx) if aliased.contains(&idx));
        match &e.kind {
            HirExprKind::BuiltinCall { name, args }
                if matches!(
                    name.as_str(),
                    "rt_is_some" | "rt_is_none" | "rt_is_none_variant" | "rt_is_present" | "rt_enum_discriminant"
                ) && args.len() == 1
                    && is_aliased_local(&args[0]) =>
            {
                true
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if args.is_empty()
                && matches!(method.as_str(), "is_some" | "is_none" | "is_ok" | "is_err")
                && is_aliased_local(receiver) =>
            {
                true
            }
            HirExprKind::Binary {
                op: crate::hir::BinOp::Eq | crate::hir::BinOp::NotEq | crate::hir::BinOp::Is,
                left,
                right,
            } if (is_aliased_local(left) && matches!(right.kind, HirExprKind::Nil))
                || (is_aliased_local(right) && matches!(left.kind, HirExprKind::Nil)) =>
            {
                true
            }
            _ => false,
        }
    }

    fn stmts_read_aliased_payload(
        &self,
        stmts: &[HirStmt],
        aliased: &HashSet<usize>,
        target: EntryAliasTarget,
    ) -> bool {
        stmts.iter().any(|s| {
            super::array_move::stmt_direct_exprs(s)
                .into_iter()
                .any(|e| self.expr_reads_aliased_payload(e, aliased, target))
                || super::array_move::child_stmt_lists(s)
                    .into_iter()
                    .any(|l| self.stmts_read_aliased_payload(l, aliased, target))
        })
    }

    fn expr_reads_aliased_payload(&self, e: &HirExpr, aliased: &HashSet<usize>, target: EntryAliasTarget) -> bool {
        if self.is_pure_presence_probe_on_aliased(e, aliased, target) {
            return false;
        }
        if let HirExprKind::Local(idx) = e.kind {
            return aliased.contains(&idx);
        }
        if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &e.kind {
            return self.stmts_read_aliased_payload(stmts, aliased, target);
        }
        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        children
            .into_iter()
            .any(|c| self.expr_reads_aliased_payload(c, aliased, target))
    }

    fn assign_target_mutates_in_place(
        &self,
        tgt: &HirExpr,
        target: EntryAliasTarget,
        fresh_arrays: &HashSet<usize>,
        fresh_structs: &HashSet<usize>,
    ) -> bool {
        let Some(registry) = self.type_registry else {
            return true;
        };
        match target {
            EntryAliasTarget::ArrayElem(elem_ty) => match &tgt.kind {
                HirExprKind::Index { receiver, .. } => {
                    let is_fresh = matches!(receiver.kind, HirExprKind::Local(l) if fresh_arrays.contains(&l));
                    if is_fresh {
                        return false;
                    }
                    match registry.get(receiver.ty) {
                        Some(crate::hir::HirType::Array { element, .. }) => {
                            Self::array_elems_may_match(*element, elem_ty)
                        }
                        None | Some(crate::hir::HirType::Any) | Some(crate::hir::HirType::Unknown) => true,
                        _ => false,
                    }
                }
                HirExprKind::FieldAccess { .. } if self.copies_as_value_struct(elem_ty) => self
                    .assign_target_mutates_in_place(
                        tgt,
                        EntryAliasTarget::ValueStruct(elem_ty),
                        fresh_arrays,
                        fresh_structs,
                    ),
                _ => false,
            },
            EntryAliasTarget::ValueStruct(s_ty) => {
                let mut cur = tgt;
                while let HirExprKind::FieldAccess { receiver, .. } = &cur.kind {
                    let is_fresh = matches!(receiver.kind, HirExprKind::Local(l) if fresh_structs.contains(&l));
                    if !is_fresh
                        && (receiver.ty == s_ty
                            || receiver.ty == TypeId::ANY
                            || self.holds_struct_payload(receiver.ty, s_ty))
                    {
                        return true;
                    }
                    cur = receiver;
                }
                false
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn stmts_may_mutate_in_place(
        &self,
        stmts: &[HirStmt],
        target: EntryAliasTarget,
        fresh_arrays: &HashSet<usize>,
        fresh_structs: &HashSet<usize>,
        local_lambdas: &HashMap<usize, HirExpr>,
        visited: &mut HashSet<String>,
        memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        depth: usize,
    ) -> bool {
        if depth >= 12 {
            return true;
        }
        for stmt in stmts {
            if let HirStmt::Assign { target: tgt, .. } = stmt {
                if self.assign_target_mutates_in_place(tgt, target, fresh_arrays, fresh_structs) {
                    return true;
                }
            }
            if matches!(stmt, HirStmt::InlineAsm { .. }) {
                return true;
            }
            for e in super::array_move::stmt_direct_exprs(stmt) {
                if self.expr_subtree_may_mutate_in_place(
                    e,
                    target,
                    fresh_arrays,
                    fresh_structs,
                    local_lambdas,
                    visited,
                    memo,
                    depth,
                ) {
                    return true;
                }
            }
            for child in super::array_move::child_stmt_lists(stmt) {
                if self.stmts_may_mutate_in_place(
                    child,
                    target,
                    fresh_arrays,
                    fresh_structs,
                    local_lambdas,
                    visited,
                    memo,
                    depth,
                ) {
                    return true;
                }
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn expr_subtree_may_mutate_in_place(
        &self,
        e: &HirExpr,
        target: EntryAliasTarget,
        fresh_arrays: &HashSet<usize>,
        fresh_structs: &HashSet<usize>,
        local_lambdas: &HashMap<usize, HirExpr>,
        visited: &mut HashSet<String>,
        memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        depth: usize,
    ) -> bool {
        if matches!(e.kind, HirExprKind::Lambda { .. }) {
            return false;
        }
        if let HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } = &e.kind {
            return self.stmts_may_mutate_in_place(
                stmts,
                target,
                fresh_arrays,
                fresh_structs,
                local_lambdas,
                visited,
                memo,
                depth,
            );
        }
        if self.expr_node_itself_may_mutate_in_place(
            e,
            target,
            fresh_arrays,
            fresh_structs,
            local_lambdas,
            visited,
            memo,
            depth,
        ) {
            return true;
        }
        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        children.into_iter().any(|c| {
            self.expr_subtree_may_mutate_in_place(
                c,
                target,
                fresh_arrays,
                fresh_structs,
                local_lambdas,
                visited,
                memo,
                depth,
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn expr_node_itself_may_mutate_in_place(
        &self,
        e: &HirExpr,
        target: EntryAliasTarget,
        fresh_arrays: &HashSet<usize>,
        fresh_structs: &HashSet<usize>,
        local_lambdas: &HashMap<usize, HirExpr>,
        visited: &mut HashSet<String>,
        memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        depth: usize,
    ) -> bool {
        let Some(registry) = self.type_registry else {
            return true;
        };
        match &e.kind {
            HirExprKind::Call { func, .. } => {
                if super::stored_array_copy::is_wrap_ctor(func) || self.is_pure_callee_enum_ctor(e.ty, func) {
                    return false;
                }
                match &func.kind {
                    HirExprKind::Global(callee) => self.callee_may_mutate_in_place(callee, target, visited, memo, depth),
                    HirExprKind::Local(l) => match local_lambdas.get(l) {
                        Some(lbody) if depth < 12 => self.expr_subtree_may_mutate_in_place(
                            lbody,
                            target,
                            fresh_arrays,
                            fresh_structs,
                            local_lambdas,
                            visited,
                            memo,
                            depth + 1,
                        ),
                        _ => true,
                    },
                    _ => true,
                }
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if let EntryAliasTarget::ArrayElem(elem_ty) = target {
                    if matches!(
                        method.as_str(),
                        "push"
                            | "pop"
                            | "insert"
                            | "remove"
                            | "remove_at"
                            | "clear"
                            | "sort"
                            | "sort_by"
                            | "reverse"
                            | "set"
                            | "append"
                            | "extend"
                            | "push_all"
                            | "fill"
                            | "swap"
                            | "truncate"
                            | "resize"
                            | "retain"
                            | "dedup"
                            | "shift"
                            | "unshift"
                            | "splice"
                            | "write_span"
                            | "drain"
                    ) {
                        let is_fresh = matches!(receiver.kind, HirExprKind::Local(l) if fresh_arrays.contains(&l));
                        if !is_fresh {
                            match registry.get(receiver.ty) {
                                Some(crate::hir::HirType::Array { element, .. })
                                    if Self::array_elems_may_match(*element, elem_ty) =>
                                {
                                    return true;
                                }
                                None | Some(crate::hir::HirType::Any) | Some(crate::hir::HirType::Unknown) => {
                                    return true;
                                }
                                _ => {}
                            }
                        }
                    }
                }
                let is_opt_or_res = matches!(
                    registry.get(receiver.ty),
                    Some(crate::hir::HirType::Enum { name, .. })
                        if name == "Option"
                            || name == "Result"
                            || name.starts_with("Option<")
                            || name.starts_with("Result<")
                ) || registry.optional_inner(receiver.ty).is_some();
                if self.is_builtin_container(receiver.ty)
                    || Self::is_pure_primitive_scalar(receiver.ty)
                    || is_opt_or_res
                {
                    if self.private_dup_overloads.contains_key(method.as_str()) {
                        return true;
                    }
                    if self.hir_functions_by_name.contains_key(method.as_str())
                        || self.imported_function_names.contains(method.as_str())
                    {
                        return self.callee_may_mutate_in_place(method, target, visited, memo, depth);
                    }
                    // Builtin method: check if it takes a closure / runs hidden user code (e.g. `.map(cb)`).
                    // A named function that stores into nothing (`ns.map(inc)`) is no such code.
                    return args.iter().any(|a| {
                        !self.holds_only_plain_data(a.ty)
                            && !self.is_struct_value(a.ty)
                            && !self.function_value_writes_nothing(a)
                    });
                }
                let Some(type_name) = registry.get_type_name(receiver.ty) else {
                    return true;
                };
                if self.trait_infos.is_some_and(|ti| ti.contains_key(type_name)) {
                    return true;
                }
                let qualified = format!("{type_name}.{method}");
                self.callee_may_mutate_in_place(&qualified, target, visited, memo, depth)
            }
            HirExprKind::Binary { op, left, right } => {
                let nil = |x: &HirExpr| matches!(x.kind, HirExprKind::Nil);
                let equality = matches!(op, crate::hir::BinOp::Eq | crate::hir::BinOp::NotEq);
                let data = |x: &HirExpr| {
                    self.holds_only_plain_data(x.ty) || (equality && self.equality_runs_no_code(x.ty))
                };
                let scalar_arith = matches!(
                    op,
                    crate::hir::BinOp::Add
                        | crate::hir::BinOp::Sub
                        | crate::hir::BinOp::Mul
                        | crate::hir::BinOp::Div
                        | crate::hir::BinOp::Mod
                        | crate::hir::BinOp::BitAnd
                        | crate::hir::BinOp::BitOr
                        | crate::hir::BinOp::BitXor
                        | crate::hir::BinOp::ShiftLeft
                        | crate::hir::BinOp::ShiftRight
                        | crate::hir::BinOp::Lt
                        | crate::hir::BinOp::Gt
                        | crate::hir::BinOp::LtEq
                        | crate::hir::BinOp::GtEq
                ) && ((Self::is_pure_primitive_scalar(left.ty)
                    && (self.holds_only_plain_data(right.ty) || right.ty == TypeId::ANY))
                    || (Self::is_pure_primitive_scalar(right.ty)
                        && (self.holds_only_plain_data(left.ty) || left.ty == TypeId::ANY)));
                !(scalar_arith || (data(left) && data(right)) || nil(left) || nil(right))
            }
            HirExprKind::Unary { operand, .. } => !self.holds_only_plain_data(operand.ty),
            HirExprKind::Index { receiver, index } => {
                !self.is_builtin_container(receiver.ty)
                    || !(self.holds_only_plain_data(index.ty) || self.equality_runs_no_code(index.ty))
            }
            HirExprKind::BuiltinCall { name, args } => {
                !Self::is_readonly_runtime_intrinsic(name)
                    && !args.iter().all(|a| self.holds_only_plain_data(a.ty))
            }
            HirExprKind::TypeParamStaticCall { .. } | HirExprKind::Await(_) | HirExprKind::Yield(_) => true,
            _ => false,
        }
    }

    fn is_pure_callee_enum_ctor(&self, ty: TypeId, func: &HirExpr) -> bool {
        let HirExprKind::Global(callee) = &func.kind else {
            return false;
        };
        !self.private_dup_overloads.contains_key(callee.as_str())
            && !self.hir_functions_by_name.contains_key(callee.as_str())
            && !self.imported_function_names.contains(callee.as_str())
            && !self.extern_fn_name_set.contains(callee.as_str())
            && !self.function_value_globals.contains(callee.as_str())
            && self.is_pure_enum_variant_ctor(ty, callee.as_str())
    }

    fn callee_may_mutate_in_place(
        &self,
        callee: &str,
        target: EntryAliasTarget,
        visited: &mut HashSet<String>,
        memo: &mut HashMap<(String, EntryAliasTarget), bool>,
        depth: usize,
    ) -> bool {
        if depth >= 12 {
            return true;
        }
        if Self::is_readonly_runtime_intrinsic(callee) || super::stored_array_copy::is_runtime_release_callee(callee) {
            return false;
        }
        if self.private_dup_overloads.contains_key(callee) || self.function_value_globals.contains(callee) {
            return true;
        }
        let key = (callee.to_string(), target);
        if let Some(&cached) = memo.get(&key) {
            return cached;
        }
        if let Some(cf) = self.hir_functions_by_name.get(callee) {
            if !visited.insert(callee.to_string()) {
                // Recursive back-edge: assume false unless a branch in the cycle mutates.
                return false;
            }
            let fresh_arrays = Self::collect_fresh_local_arrays_for_body(cf.params.len(), &cf.body);
            let fresh_structs = self.collect_fresh_local_structs_for_body(cf.params.len(), &cf.body);
            let callee_lambdas = Self::collect_single_bound_lambdas(cf.params.len(), &cf.body);
            let hit = self.stmts_may_mutate_in_place(
                &cf.body,
                target,
                &fresh_arrays,
                &fresh_structs,
                &callee_lambdas,
                visited,
                memo,
                depth + 1,
            );
            if hit {
                memo.insert(key, true);
            } else if depth == 0 {
                for c in visited.iter() {
                    memo.insert((c.clone(), target), false);
                }
            }
            return hit;
        }
        if self.imported_function_names.contains(callee) {
            if self
                .imported_readonly_params
                .get(callee)
                .is_some_and(|row| !row.is_empty() && row.iter().all(|&b| b))
            {
                return false;
            }
        }
        true
    }

    fn is_readonly_runtime_intrinsic(name: &str) -> bool {
        matches!(
            name,
            "rt_array_len"
                | "rt_array_get"
                | "rt_array_data_ptr"
                | "rt_array_header_ptr"
                | "rt_array_is_byte_packed"
                | "rt_array_copy"
                | "rt_byte_array_new"
                | "rt_array_new_with_cap"
                | "rt_array_new_with_cap_u64"
                | "rt_slice"
                | "rt_dict_len"
                | "rt_dict_get"
                | "rt_dict_contains_key"
                | "rt_dict_keys"
                | "rt_dict_values"
                | "rt_dict_copy"
                | "rt_is_some"
                | "rt_is_none"
                | "rt_is_none_variant"
                | "rt_is_present"
                | "rt_enum_id"
                | "rt_enum_discriminant"
                | "rt_enum_check_variant"
                | "rt_enum_payload"
                | "rt_unwrap_or_self"
                | "rt_unwrap_or_trap"
                | "rt_unwrap_or_value"
                | "rt_value_is_nil"
                | "rt_value_is_array"
                | "rt_value_truthy"
                | "rt_value_bool"
                | "rt_value_u64"
                | "rt_value_as_u64"
                | "rt_value_as_bool"
                | "rt_option_float_bits"
                | "rt_string_eq"
                | "rt_string_len"
                | "rt_string_concat"
                | "rt_to_string"
                | "rt_len"
                | "rt_get"
                | "rt_contains"
                | "rt_tuple_get"
                | "rt_time_now_unix_micros"
                | "rt_time_now_nanos"
                | "rt_time_monotonic_ns"
                | "rt_alloc"
                | "rt_panic"
        ) || name.starts_with("rt_typed_") && name.contains("_get")
    }

    fn can_free_entry_copied_array_param(&self, func: &HirFunction, param_idx: usize, param_ty: TypeId) -> bool {
        if !self.block_array_release
            || !self.struct_releases
            || self.option_payload_helpers_shadowed
            || func.has_suspension
            || super::returned_struct_free::has_defer(&func.body)
            || super::returned_struct_free::has_transient_scope_control(&func.body)
            || super::array_move::stmts_have_bdd_example(&func.body)
            || Self::body_assigns_local(&func.body, param_idx)
        {
            return false;
        }
        if !matches!(self.release_array_elem(param_ty), Some((_, false))) {
            return false;
        }
        let unshadowed_len = !self.borrow_summary.shadows("len") && !self.borrow_summary.shadows("is_empty");
        Self::stmts_only_direct_scalar_read_array(&func.body, param_idx, unshadowed_len)
    }

    fn stmts_only_direct_scalar_read_array(stmts: &[HirStmt], param_idx: usize, unshadowed_len: bool) -> bool {
        stmts.iter().all(|stmt| match stmt {
            HirStmt::Let { local_index, .. } if *local_index == param_idx => false,
            HirStmt::For {
                pattern_local,
                iterable,
                body,
                ..
            } => {
                *pattern_local != Some(param_idx)
                    && (matches!(iterable.kind, HirExprKind::Local(l) if l == param_idx)
                        || Self::expr_only_direct_scalar_read_array(iterable, param_idx, unshadowed_len))
                    && Self::stmts_only_direct_scalar_read_array(body, param_idx, unshadowed_len)
            }
            _ => {
                super::array_move::stmt_direct_exprs(stmt)
                    .into_iter()
                    .all(|e| Self::expr_only_direct_scalar_read_array(e, param_idx, unshadowed_len))
                    && super::array_move::child_stmt_lists(stmt)
                        .into_iter()
                        .all(|l| Self::stmts_only_direct_scalar_read_array(l, param_idx, unshadowed_len))
            }
        })
    }

    fn expr_only_direct_scalar_read_array(e: &HirExpr, param_idx: usize, unshadowed_len: bool) -> bool {
        match &e.kind {
            HirExprKind::Local(idx) => *idx != param_idx,
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => !Self::expr_mentions_local(e, param_idx),
            HirExprKind::Index { receiver, index } if matches!(receiver.kind, HirExprKind::Local(l) if l == param_idx) =>
            {
                Self::is_pure_primitive_scalar(e.ty)
                    && Self::expr_only_direct_scalar_read_array(index, param_idx, unshadowed_len)
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } if unshadowed_len
                && args.is_empty()
                && matches!(method.as_str(), "len" | "is_empty")
                && matches!(receiver.kind, HirExprKind::Local(l) if l == param_idx) =>
            {
                true
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                Self::stmts_only_direct_scalar_read_array(stmts, param_idx, unshadowed_len)
            }
            _ => {
                let mut children = Vec::new();
                super::array_move::expr_children(e, &mut children);
                children
                    .into_iter()
                    .all(|c| Self::expr_only_direct_scalar_read_array(c, param_idx, unshadowed_len))
            }
        }
    }

    fn is_extended_transient_scope_call(name: &str) -> bool {
        super::returned_struct_free::is_transient_scope_call(name)
            || name.contains("parse_closure_session_open")
            || name.contains("transient_parse_scope")
    }

    fn func_tree_has_transient_scope_control(&self, func: &HirFunction) -> bool {
        let mut visited = HashSet::new();
        let mut memo = HashMap::new();
        visited.insert(func.name.clone());
        let local_lambdas = Self::collect_single_bound_lambdas(func.params.len(), &func.body);
        self.stmts_tree_has_transient_scope_control(&func.body, &local_lambdas, &mut visited, &mut memo, 0)
    }

    fn callee_tree_has_transient_scope_control(
        &self,
        callee: &str,
        visited: &mut HashSet<String>,
        memo: &mut HashMap<String, bool>,
        depth: usize,
    ) -> bool {
        if depth >= 12 {
            return true;
        }
        if Self::is_extended_transient_scope_call(callee) {
            return true;
        }
        if Self::is_readonly_runtime_intrinsic(callee) || super::stored_array_copy::is_runtime_release_callee(callee) {
            return false;
        }
        if self.private_dup_overloads.contains_key(callee) || self.function_value_globals.contains(callee) {
            return true;
        }
        if let Some(&cached) = memo.get(callee) {
            return cached;
        }
        if let Some(cf) = self.hir_functions_by_name.get(callee) {
            if !visited.insert(callee.to_string()) {
                return false;
            }
            let cf_lambdas = Self::collect_single_bound_lambdas(cf.params.len(), &cf.body);
            let hit =
                self.stmts_tree_has_transient_scope_control(&cf.body, &cf_lambdas, visited, memo, depth + 1);
            if hit {
                memo.insert(callee.to_string(), true);
            } else if depth == 0 {
                for c in visited.iter() {
                    memo.insert(c.clone(), false);
                }
            }
            return hit;
        }
        // In per-module (`file -> obj`) compilation, imported or extern callees
        // have no body in `self.hir_functions_by_name` and may pause/retire a
        // transient scope or session. Fail closed by requiring unscoped birth.
        true
    }

    fn stmts_tree_has_transient_scope_control(
        &self,
        stmts: &[HirStmt],
        local_lambdas: &HashMap<usize, HirExpr>,
        visited: &mut HashSet<String>,
        memo: &mut HashMap<String, bool>,
        depth: usize,
    ) -> bool {
        if depth >= 12 {
            return true;
        }
        stmts.iter().any(|stmt| {
            matches!(stmt, HirStmt::InlineAsm { .. })
                || super::array_move::stmt_direct_exprs(stmt)
                    .into_iter()
                    .any(|e| self.expr_tree_has_transient_scope_control(e, local_lambdas, visited, memo, depth))
                || super::array_move::child_stmt_lists(stmt)
                    .into_iter()
                    .any(|l| self.stmts_tree_has_transient_scope_control(l, local_lambdas, visited, memo, depth))
        })
    }

    fn expr_tree_has_transient_scope_control(
        &self,
        e: &HirExpr,
        local_lambdas: &HashMap<usize, HirExpr>,
        visited: &mut HashSet<String>,
        memo: &mut HashMap<String, bool>,
        depth: usize,
    ) -> bool {
        if matches!(e.kind, HirExprKind::Lambda { .. }) {
            return false;
        }
        match &e.kind {
            HirExprKind::Call { func, .. } => {
                if !super::stored_array_copy::is_wrap_ctor(func) && !self.is_pure_callee_enum_ctor(e.ty, func) {
                    match &func.kind {
                        HirExprKind::Global(callee) => {
                            if self.callee_tree_has_transient_scope_control(callee, visited, memo, depth) {
                                return true;
                            }
                        }
                        HirExprKind::Local(l) => match local_lambdas.get(l) {
                            Some(lbody) => {
                                if self.expr_tree_has_transient_scope_control(
                                    lbody,
                                    local_lambdas,
                                    visited,
                                    memo,
                                    depth + 1,
                                ) {
                                    return true;
                                }
                            }
                            None => return true,
                        },
                        _ => return true,
                    }
                }
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if Self::is_extended_transient_scope_call(method) {
                    return true;
                }
                let Some(registry) = self.type_registry else {
                    return true;
                };
                let is_opt_or_res = matches!(
                    registry.get(receiver.ty),
                    Some(crate::hir::HirType::Enum { name, .. })
                        if name == "Option"
                            || name == "Result"
                            || name.starts_with("Option<")
                            || name.starts_with("Result<")
                ) || registry.optional_inner(receiver.ty).is_some();
                if self.is_builtin_container(receiver.ty)
                    || Self::is_pure_primitive_scalar(receiver.ty)
                    || is_opt_or_res
                {
                    if self.private_dup_overloads.contains_key(method.as_str()) {
                        return true;
                    }
                    if self.hir_functions_by_name.contains_key(method.as_str())
                        || self.imported_function_names.contains(method.as_str())
                    {
                        if self.callee_tree_has_transient_scope_control(method, visited, memo, depth) {
                            return true;
                        }
                    } else if args
                        .iter()
                        .any(|a| !self.holds_only_plain_data(a.ty) && !self.is_struct_value(a.ty))
                    {
                        return true;
                    }
                } else {
                    let Some(type_name) = registry.get_type_name(receiver.ty) else {
                        return true;
                    };
                    if self.trait_infos.is_some_and(|ti| ti.contains_key(type_name)) {
                        return true;
                    }
                    let qualified = format!("{type_name}.{method}");
                    if self.callee_tree_has_transient_scope_control(&qualified, visited, memo, depth) {
                        return true;
                    }
                }
            }
            HirExprKind::BuiltinCall { name, args } => {
                if !Self::is_readonly_runtime_intrinsic(name)
                    && !args.iter().all(|a| self.holds_only_plain_data(a.ty))
                {
                    return true;
                }
            }
            HirExprKind::TypeParamStaticCall { .. } | HirExprKind::Await(_) | HirExprKind::Yield(_) => {
                return true;
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                return self.stmts_tree_has_transient_scope_control(stmts, local_lambdas, visited, memo, depth);
            }
            _ => {}
        }
        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        children
            .into_iter()
            .any(|c| self.expr_tree_has_transient_scope_control(c, local_lambdas, visited, memo, depth))
    }

    fn collect_all_uncopied_param_aliases(
        &self,
        func: &HirFunction,
        param_idx: usize,
        targets: &[EntryAliasTarget],
    ) -> HashSet<usize> {
        let mut aliased = HashSet::new();
        aliased.insert(param_idx);
        for &target in targets {
            aliased.extend(self.collect_uncopied_param_aliases(func, param_idx, target));
        }
        aliased
    }

    fn stmts_pass_aliased_to_pointer_identity_callee(
        &self,
        func: &HirFunction,
        param_idx: usize,
        targets: &[EntryAliasTarget],
    ) -> bool {
        let aliased = self.collect_all_uncopied_param_aliases(func, param_idx, targets);
        fn expr_hits(e: &HirExpr, aliased: &HashSet<usize>) -> bool {
            let arg_is_aliased = |a: &HirExpr| {
                super::array_move::place_root_local_pub(a).is_some_and(|l| aliased.contains(&l))
                    || matches!(a.kind, HirExprKind::Local(l) if aliased.contains(&l))
            };
            match &e.kind {
                HirExprKind::Call { func, args } => {
                    if let HirExprKind::Global(callee) = &func.kind {
                        if (super::stored_array_copy::is_pointer_identity_callee(callee)
                            || super::stored_array_copy::is_runtime_release_callee(callee)
                            || super::stored_array_copy::is_pointer_identity_carrier_ctor(callee))
                            && args.iter().any(arg_is_aliased)
                        {
                            return true;
                        }
                    }
                }
                HirExprKind::MethodCall {
                    receiver, method, args, ..
                } => {
                    if super::stored_array_copy::is_pointer_identity_callee(method)
                        && (arg_is_aliased(receiver) || args.iter().any(arg_is_aliased))
                    {
                        return true;
                    }
                }
                HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                    return stmts_hit(stmts, aliased);
                }
                _ => {}
            }
            let mut children = Vec::new();
            super::array_move::expr_children(e, &mut children);
            children.into_iter().any(|c| expr_hits(c, aliased))
        }
        fn stmts_hit(stmts: &[HirStmt], aliased: &HashSet<usize>) -> bool {
            stmts.iter().any(|s| {
                super::array_move::stmt_direct_exprs(s)
                    .into_iter()
                    .any(|e| expr_hits(e, aliased))
                    || super::array_move::child_stmt_lists(s)
                        .into_iter()
                        .any(|l| stmts_hit(l, aliased))
            })
        }
        stmts_hit(&func.body, &aliased)
    }

    fn param_may_escape_after_entry_copy(
        &self,
        func: &HirFunction,
        param_idx: usize,
        targets: &[EntryAliasTarget],
    ) -> bool {
        let aliased = self.collect_all_uncopied_param_aliases(func, param_idx, targets);
        let mentions_aliased = |e: &HirExpr| aliased.iter().any(|&a| Self::expr_mentions_local(e, a));
        let non_scalar_return =
            func.return_type != TypeId::VOID && !Self::is_pure_primitive_scalar(func.return_type);
        if non_scalar_return && Self::tail_stmts_mention_any(&func.body, &aliased) {
            return true;
        }
        self.stmts_may_escape_aliased(func, &func.body, &aliased, non_scalar_return, &mentions_aliased)
    }

    fn tail_stmts_mention_any(stmts: &[HirStmt], aliased: &HashSet<usize>) -> bool {
        match stmts.last() {
            Some(HirStmt::Expr(e)) => aliased.iter().any(|&a| Self::expr_mentions_local(e, a)),
            Some(HirStmt::If {
                then_block,
                else_block,
                ..
            }) => {
                Self::tail_stmts_mention_any(then_block, aliased)
                    || else_block
                        .as_deref()
                        .is_some_and(|eb| Self::tail_stmts_mention_any(eb, aliased))
            }
            _ => false,
        }
    }

    fn stmts_may_escape_aliased(
        &self,
        func: &HirFunction,
        stmts: &[HirStmt],
        aliased: &HashSet<usize>,
        non_scalar_return: bool,
        mentions_aliased: &dyn Fn(&HirExpr) -> bool,
    ) -> bool {
        for stmt in stmts {
            match stmt {
                HirStmt::Return(Some(e)) if non_scalar_return && mentions_aliased(e) => {
                    return true;
                }
                HirStmt::Let {
                    local_index,
                    ty,
                    value: Some(v),
                } => {
                    let local_ty = local_index
                        .checked_sub(func.params.len())
                        .and_then(|k| func.locals.get(k).map(|l| l.ty))
                        .unwrap_or(*ty);
                    if mentions_aliased(v)
                        && !aliased.contains(local_index)
                        && !Self::is_pure_primitive_scalar(local_ty)
                    {
                        return true;
                    }
                }
                HirStmt::Assign { target, value } => {
                    if mentions_aliased(value)
                        && !matches!(target.kind, HirExprKind::Local(dst) if aliased.contains(&dst))
                        && !Self::is_pure_primitive_scalar(target.ty)
                    {
                        return true;
                    }
                }
                _ => {}
            }
            if super::array_move::stmt_direct_exprs(stmt)
                .into_iter()
                .any(|e| self.expr_may_escape_aliased(func, e, aliased, non_scalar_return, mentions_aliased))
            {
                return true;
            }
            if super::array_move::child_stmt_lists(stmt)
                .into_iter()
                .any(|l| self.stmts_may_escape_aliased(func, l, aliased, non_scalar_return, mentions_aliased))
            {
                return true;
            }
        }
        false
    }

    fn expr_may_escape_aliased(
        &self,
        func: &HirFunction,
        e: &HirExpr,
        aliased: &HashSet<usize>,
        non_scalar_return: bool,
        mentions_aliased: &dyn Fn(&HirExpr) -> bool,
    ) -> bool {
        match &e.kind {
            HirExprKind::Lambda { .. }
            | HirExprKind::GeneratorCreate { .. }
            | HirExprKind::FutureCreate { .. }
            | HirExprKind::ActorSpawn { .. } => {
                return mentions_aliased(e);
            }
            HirExprKind::Call { func: callee_expr, args } => {
                let is_ro_intrinsic = matches!(
                    &callee_expr.kind,
                    HirExprKind::Global(callee) if Self::is_readonly_runtime_intrinsic(callee)
                );
                if !is_ro_intrinsic
                    && args
                        .iter()
                        .any(|a| mentions_aliased(a) && !Self::is_pure_primitive_scalar(a.ty))
                {
                    return true;
                }
            }
            HirExprKind::MethodCall {
                receiver, method, args, ..
            } => {
                if args
                    .iter()
                    .any(|a| mentions_aliased(a) && !Self::is_pure_primitive_scalar(a.ty))
                {
                    return true;
                }
                let pure_query = args.is_empty()
                    && matches!(
                        method.as_str(),
                        "len" | "is_empty" | "is_some" | "is_none" | "is_ok" | "is_err"
                    );
                if mentions_aliased(receiver) && !pure_query && !Self::is_pure_primitive_scalar(e.ty) {
                    return true;
                }
            }
            HirExprKind::TypeParamStaticCall { args, .. } => {
                if args
                    .iter()
                    .any(|a| mentions_aliased(a) && !Self::is_pure_primitive_scalar(a.ty))
                {
                    return true;
                }
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                return self.stmts_may_escape_aliased(func, stmts, aliased, non_scalar_return, mentions_aliased);
            }
            _ => {}
        }
        let mut children = Vec::new();
        super::array_move::expr_children(e, &mut children);
        children
            .into_iter()
            .any(|c| self.expr_may_escape_aliased(func, c, aliased, non_scalar_return, mentions_aliased))
    }
}
