//! MIR function and module definitions.
//!
//! This module defines MirFunction, MirModule, and related types.

use std::collections::{HashMap, HashSet};

use simple_parser::ast::Visibility;

use crate::hir::{LayoutPhase, TypeId, TypeRegistry};

use super::blocks::MirBlock;
use super::effects::{EffectSet, LocalKind};
use super::instructions::{BlockId, VReg};

/// Inferred effect from type checker for async-by-default semantics.
/// This mirrors simple_type::Effect but is defined here to avoid circular dependencies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InferredEffect {
    /// Non-suspending function, returns T directly
    Sync,
    /// May suspend, returns Promise[T]
    Async,
}

impl InferredEffect {
    /// Check if this effect is async (may suspend)
    pub fn is_async(&self) -> bool {
        matches!(self, InferredEffect::Async)
    }

    /// Check if this effect is sync (cannot suspend)
    pub fn is_sync(&self) -> bool {
        matches!(self, InferredEffect::Sync)
    }

    /// Get the name of this effect for error messages
    pub fn name(&self) -> &'static str {
        match self {
            InferredEffect::Sync => "sync",
            InferredEffect::Async => "async",
        }
    }
}

/// Local variable in MIR function
#[derive(Debug, Clone)]
pub struct MirLocal {
    pub name: String,
    pub ty: TypeId,
    pub kind: LocalKind,
    /// Ghost variable - only exists for verification, erased before codegen
    pub is_ghost: bool,
}

impl MirLocal {
    /// Check if this is a function argument/parameter.
    /// Helper for backwards compatibility.
    pub fn is_arg(&self) -> bool {
        self.kind.is_parameter()
    }
}

/// Metadata for an outlined body (actor/generator/future).
#[derive(Debug, Clone)]
pub struct OutlinedBody {
    pub name: String,
    pub live_ins: Vec<VReg>,
    pub frame_slots: Option<usize>,
    pub is_lambda: bool,
    pub lambda_capture_local_indices: Vec<usize>,
    /// The lambda's result is `bool`. Its outlined function is declared I64
    /// (a sub-register `i8` result is not carryable), so this is the only
    /// record of the real result type: the boxed entry needs it to answer a
    /// tagged BOOL instead of a tagged integer 0/1.
    pub lambda_returns_bool: bool,
}

/// What a lambda's boxed entry does with the `f64` boxes crossing it
/// (todo 1124). Stamped on the closure object at creation (`encode`), so a
/// call site that created a box solely for the call may free it after
/// calling any closure whose word says the entry consumed it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LambdaBoundaryFacts {
    /// Per parameter: the box the caller passes never outlives the call
    /// (an `f64` parameter is unboxed by the entry; an `any` parameter is
    /// only an operand of non-retaining arithmetic/comparison).
    pub consumed_params: Vec<bool>,
    /// Arity and read-only text positions, independently of the float facts word.
    pub borrowed_text_word: u16,
    /// Every result the entry answers is a box nothing else holds (an `f64`
    /// result boxed by the entry, or an `any` result of fresh arithmetic).
    pub fresh_result: bool,
}

impl LambdaBoundaryFacts {
    /// Most parameters the 16-bit closure word can describe.
    pub const MAX_PARAMS: usize = 11;
    /// Bits 11..=14 of the word hold `arity + 1` (0: no facts). The layout
    /// is the runtime's (`objects::CLOSURE_FACTS_*`), which runtime callers
    /// such as `rt_array_map` decode.
    pub const ARITY_SHIFT: u32 = simple_runtime::value::CLOSURE_FACTS_ARITY_SHIFT;
    pub const ARITY_MASK: i64 = simple_runtime::value::CLOSURE_FACTS_ARITY_MASK;
    pub const FRESH_RESULT_BIT: i64 = simple_runtime::value::CLOSURE_FACTS_FRESH_RESULT_BIT;

    /// The facts as the 16-bit word `rt_closure_set_boundary_facts` stores
    /// on the closure object: bit `i` = parameter `i` consumed, bits 11..=14
    /// = arity + 1, bit 15 = fresh result. 0 when there is nothing to free
    /// or the arity does not fit, so the closure carries no facts.
    pub fn encode(&self) -> i64 {
        let arity = self.consumed_params.len();
        if arity > Self::MAX_PARAMS || (!self.fresh_result && !self.consumed_params.contains(&true)) {
            return 0;
        }
        let mut word = Self::arity_field(arity);
        for (i, consumed) in self.consumed_params.iter().enumerate() {
            if *consumed {
                word |= 1 << i;
            }
        }
        if self.fresh_result {
            word |= Self::FRESH_RESULT_BIT;
        }
        word
    }

    /// The arity field a facts word carries for `arity` parameters.
    pub fn arity_field(arity: usize) -> i64 {
        ((arity as i64) + 1) << Self::ARITY_SHIFT
    }
}

/// MIR function
#[derive(Debug, Clone)]
pub struct MirFunction {
    pub name: String,
    pub params: Vec<MirLocal>,
    pub locals: Vec<MirLocal>,
    pub return_type: TypeId,
    pub blocks: Vec<MirBlock>,
    pub entry_block: BlockId,
    pub visibility: Visibility,
    /// Outlined bodies generated from body_block instructions (Actor/Generator/Future).
    /// Maps the original BlockId to metadata about the outlined function.
    pub outlined_bodies: HashMap<BlockId, OutlinedBody>,
    /// Generator lowering metadata (if this function represents a lowered generator dispatcher).
    pub generator_states: Option<Vec<crate::mir::generator::GeneratorState>>,
    pub generator_complete: Option<BlockId>,
    /// Async state machine metadata (if this function represents a lowered async dispatcher).
    pub async_states: Option<Vec<crate::mir::async_sm::AsyncState>>,
    pub async_complete: Option<BlockId>,
    /// Module path for this function (e.g., "app.domain.user")
    pub module_path: String,
    /// Attributes applied to this function (e.g., ["inject", "test"])
    pub attributes: Vec<String>,
    /// Effects declared for this function (e.g., ["io", "async"])
    pub effects: Vec<String>,
    /// Inferred effect from type checker (Sync/Async for async-by-default)
    /// Maps to simple_type::Effect enum
    pub inferred_effect: Option<InferredEffect>,
    /// Layout phase for code locality optimization.
    /// Determines which 4KB page group this function belongs to.
    pub layout_phase: LayoutPhase,
    /// Whether this function is an event loop anchor point.
    pub is_event_loop_anchor: bool,

    // Generic template metadata for .smf template storage
    /// Generic type parameter names (e.g., ["T", "U"] for fn foo<T, U>)
    pub generic_params: Vec<String>,
    /// True if this is an unspecialized generic template (should be stored in .smf)
    pub is_generic_template: bool,
    /// Base template name if this is a specialization (e.g., "identity" for "identity$Int")
    pub specialization_of: Option<String>,
    /// Type parameter bindings for specializations (e.g., T -> Int)
    pub type_bindings: HashMap<String, TypeId>,
    /// Per lambda this function creates (keyed by its `ClosureCreate`
    /// `func_name`) and per named fn it loads as a value: which `f64` boxes
    /// handed to / answered by its boxed entry provably die with the call
    /// (todo 1124). Filled by lambda lowering and
    /// `record_named_fn_value_facts`; the JIT stamps it on the closure it
    /// builds. Absent: the closure carries no facts and nothing is freed.
    pub lambda_boundary_facts: HashMap<String, LambdaBoundaryFacts>,
    /// Borrowed text parameters of this local named function's body, for its boxed entry.
    pub named_text_borrow_word: u16,
    /// Registers produced by the typed substring method, before native ownership selection.
    pub builtin_text_slices: HashSet<VReg>,
    /// Todo 1124: this function's indirect calls may free the f64 boxes they
    /// made, guided by the facts the callee closure carries. Off for the JIT
    /// sandbox (its import allow-list has no release helpers).
    pub closure_box_releases: bool,
    /// Some only for uninstrumented hosted source functions. Resolved JIT call
    /// destinations are filled after this module's definitions are declared.
    pub(crate) fresh_closure_call_ids: Option<HashMap<VReg, (u32, Option<u32>)>>,

    /// Indexed readers whose caller retains exclusive access to its source literal.
    pub(crate) dead_reader_sources: HashSet<VReg>,

    /// Deferred `rt_array_copy(source)` feeding a proven indexed-reader factory call.
    /// Keyed by factory dest VReg -> `(copy_dest, source_vreg, can_free_fallback_copy)`.
    pub(crate) deferred_reader_copies: HashMap<VReg, (VReg, VReg, bool)>,

    next_vreg: u32,
    next_block: u32,
}

impl MirFunction {
    /// Create a new MIR function with the given visibility.
    pub fn new(name: String, return_type: TypeId, visibility: Visibility) -> Self {
        let entry = MirBlock::new(BlockId(0));
        Self {
            name,
            params: Vec::new(),
            locals: Vec::new(),
            return_type,
            blocks: vec![entry],
            entry_block: BlockId(0),
            visibility,
            outlined_bodies: HashMap::new(),
            generator_states: None,
            generator_complete: None,
            async_states: None,
            async_complete: None,
            module_path: String::new(),
            attributes: Vec::new(),
            effects: Vec::new(),
            inferred_effect: None,
            layout_phase: LayoutPhase::default(),
            is_event_loop_anchor: false,
            generic_params: Vec::new(),
            is_generic_template: false,
            specialization_of: None,
            type_bindings: HashMap::new(),
            lambda_boundary_facts: HashMap::new(),
            named_text_borrow_word: 0,
            builtin_text_slices: HashSet::new(),
            closure_box_releases: false,
            fresh_closure_call_ids: None,
            dead_reader_sources: HashSet::new(),
            deferred_reader_copies: HashMap::new(),
            next_vreg: 0,
            next_block: 1,
        }
    }

    /// Create a new MIR function from a boolean public flag.
    /// Helper for backwards compatibility during migration.
    pub fn new_from_bool(name: String, return_type: TypeId, is_public: bool) -> Self {
        let visibility = if is_public {
            Visibility::Public
        } else {
            Visibility::Private
        };
        Self::new(name, return_type, visibility)
    }

    /// Check if this function is public.
    /// Helper for backwards compatibility.
    pub fn is_public(&self) -> bool {
        self.visibility.is_public()
    }

    /// Create a simple outlined function name from a base name and block id.
    pub fn outlined_name(&self, block: BlockId) -> String {
        format!("{}_outlined_{}", self.name, block.0)
    }

    /// Compute live-in set for each block using standard backward liveness.
    pub fn compute_live_ins(&self) -> HashMap<BlockId, HashSet<VReg>> {
        let mut live_in: HashMap<BlockId, HashSet<VReg>> = HashMap::new();

        // Precompute use/def per block
        let mut block_uses: HashMap<BlockId, HashSet<VReg>> = HashMap::new();
        let mut block_defs: HashMap<BlockId, HashSet<VReg>> = HashMap::new();
        for b in &self.blocks {
            let mut uses = HashSet::new();
            let mut defs = HashSet::new();
            for inst in &b.instructions {
                if let Some(d) = inst.dest() {
                    defs.insert(d);
                }
                for u in inst.uses() {
                    if !defs.contains(&u) {
                        uses.insert(u);
                    }
                }
            }
            for u in b.terminator.uses() {
                if !defs.contains(&u) {
                    uses.insert(u);
                }
            }
            block_uses.insert(b.id, uses);
            block_defs.insert(b.id, defs);
        }

        // Initialize sets
        for b in &self.blocks {
            live_in.insert(b.id, HashSet::new());
        }

        // Backward problem solved with a predecessor-driven worklist: a block
        // is revisited only when a successor's live-in grew. A round-robin
        // sweep re-walks every block once per propagation hop, which is
        // quadratic (or worse, with large live sets) on a long nested
        // if/else chain such as a 1000+ arm `match`.
        let mut preds: HashMap<BlockId, Vec<usize>> = HashMap::new();
        for (i, b) in self.blocks.iter().enumerate() {
            for s in b.terminator.successors() {
                preds.entry(s).or_default().push(i);
            }
        }
        let mut queued = vec![true; self.blocks.len()];
        // Seed the worklist in DFS post-order (successors before
        // predecessors; popped from the back) so an acyclic region converges in
        // a single visit per block regardless of how the block vector is laid
        // out. The graph is walked iteratively: chains can be thousands deep.
        let mut worklist: Vec<usize> = Vec::with_capacity(self.blocks.len());
        {
            let index_of: HashMap<BlockId, usize> =
                self.blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();
            let mut seen = vec![false; self.blocks.len()];
            let mut post: Vec<usize> = Vec::with_capacity(self.blocks.len());
            let roots = std::iter::once(index_of.get(&self.entry_block).copied())
                .flatten()
                .chain(0..self.blocks.len());
            for root in roots {
                if seen[root] {
                    continue;
                }
                seen[root] = true;
                let mut stack: Vec<(usize, Vec<usize>)> = vec![(root, self.succ_indices(root, &index_of))];
                while let Some((node, pending)) = stack.last_mut() {
                    if let Some(next) = pending.pop() {
                        if !seen[next] {
                            seen[next] = true;
                            let succs = self.succ_indices(next, &index_of);
                            stack.push((next, succs));
                        }
                    } else {
                        post.push(*node);
                        stack.pop();
                    }
                }
            }
            worklist.extend(post.into_iter().rev());
        }
        while let Some(i) = worklist.pop() {
            queued[i] = false;
            let b = &self.blocks[i];
            let mut new_in = block_uses[&b.id].clone();
            for s in b.terminator.successors() {
                if let Some(s_in) = live_in.get(&s) {
                    for reg in s_in {
                        if !block_defs[&b.id].contains(reg) {
                            new_in.insert(*reg);
                        }
                    }
                }
            }
            if live_in[&b.id] != new_in {
                live_in.insert(b.id, new_in);
                if let Some(ps) = preds.get(&b.id) {
                    for &p in ps {
                        if !queued[p] {
                            queued[p] = true;
                            worklist.push(p);
                        }
                    }
                }
            }
        }

        live_in
    }

    fn succ_indices(&self, i: usize, index_of: &HashMap<BlockId, usize>) -> Vec<usize> {
        self.blocks[i]
            .terminator
            .successors()
            .into_iter()
            .filter_map(|s| index_of.get(&s).copied())
            .collect()
    }

    pub fn new_vreg(&mut self) -> VReg {
        let reg = VReg(self.next_vreg);
        self.next_vreg += 1;
        reg
    }

    /// Advance the vreg counter past vregs adopted from another function
    /// (cold-branch outlining moves a block's instructions, vregs included,
    /// into a synthetic helper).
    pub fn set_vreg_counter(&mut self, next: u32) {
        self.next_vreg = next;
    }

    pub fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.next_block);
        self.next_block += 1;
        self.blocks.push(MirBlock::new(id));
        id
    }

    pub fn block(&self, id: BlockId) -> Option<&MirBlock> {
        let idx = id.0 as usize;
        if let Some(b) = self.blocks.get(idx) {
            if b.id == id {
                return Some(b);
            }
        }
        self.blocks.iter().find(|b| b.id == id)
    }

    pub fn block_mut(&mut self, id: BlockId) -> Option<&mut MirBlock> {
        let idx = id.0 as usize;
        if self.blocks.get(idx).is_some_and(|b| b.id == id) {
            return self.blocks.get_mut(idx);
        }
        self.blocks.iter_mut().find(|b| b.id == id)
    }

    /// Keep only blocks reachable from the given entry using terminator successors.
    pub fn retain_reachable_from(&mut self, entry: BlockId) {
        let mut reachable = HashSet::new();
        let mut stack = vec![entry];
        while let Some(id) = stack.pop() {
            if !reachable.insert(id) {
                continue;
            }
            if let Some(b) = self.block(id) {
                for succ in b.terminator.successors() {
                    stack.push(succ);
                }
            }
        }
        self.blocks.retain(|b| reachable.contains(&b.id));
        self.entry_block = entry;
    }

    /// Collect all effects in this function.
    pub fn effects(&self) -> EffectSet {
        let mut set = EffectSet::new();
        for block in &self.blocks {
            set.append(&block.effects());
        }
        set
    }

    /// Check if this function is async (no blocking operations).
    pub fn is_async(&self) -> bool {
        self.effects().is_pipeline_safe()
    }

    /// Check if this function is nogc (no GC allocations).
    pub fn is_nogc(&self) -> bool {
        self.effects().is_nogc()
    }
}

/// MIR module
#[derive(Debug, Clone)]
pub struct MirModule {
    pub name: Option<String>,
    /// HIR type registry snapshot used by backends that need to interpret
    /// TypeId metadata after HIR lowering.
    pub type_registry: TypeRegistry,
    pub functions: Vec<MirFunction>,
    /// Global variables: (name, type_id, is_mutable)
    pub globals: Vec<(String, crate::hir::TypeId, bool)>,
    /// Compile-time constant initial values for module-level `val` declarations.
    pub global_init_values: std::collections::HashMap<String, i64>,
    /// String constant initial values for module-level `val`/`var` declarations.
    /// These require runtime initialization (heap allocation via rt_string_from_bytes).
    pub global_init_strings: std::collections::HashMap<String, String>,
    /// Integer array literal initial values for module-level `val`/`var`.
    /// These require runtime allocation before `main`.
    pub global_init_arrays: std::collections::HashMap<String, crate::hir::HirGlobalArrayInit>,
    /// Design A.5 `@section/@align/@global` data items: raw byte images
    /// emitted as placed LLVM constant arrays, never tagged heap values.
    pub raw_data_items: Vec<crate::hir::HirRawDataItem>,
    /// Struct-literal global initializers needing runtime allocation.
    pub global_init_structs: std::collections::HashMap<String, crate::hir::HirGlobalStructInit>,
    /// Function-valued global initializers for module-level `val`/`var`.
    /// These require runtime allocation before `main`.
    pub global_init_functions: std::collections::HashMap<String, String>,
    /// Globals assigned by the synthesized `__module_init_dynamic` function
    /// (see hir/lower/module_lowering/module_pass.rs) rather than one of the
    /// const-foldable shapes above. Must be treated as writable data by
    /// codegen, the same as the other global_init_* categories.
    pub dynamic_init_globals: std::collections::HashSet<String>,
    /// Set of globals that are defined locally in this module (not imported).
    /// Used by codegen to choose Import vs Export/Preemptible linkage.
    pub local_globals: std::collections::HashSet<String>,
    /// Names of extern function declarations (e.g., `rt_getpid`, `aot_c_file`).
    /// These are globals that hold function pointers and need special handling
    /// in the codegen to initialize with the function's import address.
    pub extern_fn_names: std::collections::HashSet<String>,
    /// `@abi("system")` externs: name -> (param types, return type). Declared
    /// stdcall with real types by the LLVM backend on Windows x86 only.
    pub extern_system_abi: std::collections::HashMap<String, (Vec<crate::hir::TypeId>, crate::hir::TypeId)>,
    /// Body-less extern alias -> link symbol, copied from
    /// `HirModule::extern_link_names` (todo 1128 part 2).
    pub extern_link_names: std::collections::HashMap<String, String>,
    /// Vtable impl records: one entry per `impl Trait for Struct` in this module.
    /// Each entry is (struct_type_id, struct_name, vtable_symbol,
    /// method_fns_by_slot, export_symbol).
    /// vtable_symbol = "__vtable__StructName__for__TraitName"
    /// method_fns_by_slot is INDEXED BY THE TRAIT'S CANONICAL VTABLE SLOT NUMBER
    /// (index i = slot i), sized `max_implemented_slot + 1` — NOT compacted to
    /// only the methods this impl actually provides. A trait method the impl
    /// doesn't override (e.g. an unoverridden default method) leaves `None` at
    /// its slot rather than shifting every later slot down. Compacting here
    /// silently desynced this vector's index from the `vtable_slot` that
    /// dispatch call sites compute independently (from the trait's OWN
    /// declaration order), so a later trait method's dispatch would read past
    /// the end of a too-short vtable blob — out-of-bounds garbage read as a
    /// function pointer (bug simpleos_native_build_entry_closure_codegen_defects
    /// C8 investigation, 2026-07-17: confirmed via cranelift JIT execution,
    /// not just static analysis — a struct implementing methods at trait
    /// slots {0, 2} produced a 2-slot/16-byte blob that dispatch's slot-2
    /// (16-byte-offset) load read one slot past the end of).
    pub vtable_impls: Vec<(crate::hir::TypeId, String, String, Vec<Option<String>>, bool)>,
    /// F1/S3 — declaration kind per named aggregate, carried through from
    /// `HirModule::type_value_kinds`. `true` = `struct` (value semantics),
    /// `false` = `class`/`actor` (identity semantics), ABSENT = unknown.
    ///
    /// MIR and the backends previously had no kind to branch on because HIR
    /// lowering collapsed both declarations into `HirType::Struct`. Absence
    /// must stay a no-op for every consumer — see the HIR field's doc.
    pub type_value_kinds: std::collections::HashMap<String, bool>,
}

impl MirModule {
    pub fn new() -> Self {
        Self {
            name: None,
            type_registry: TypeRegistry::new(),
            functions: Vec::new(),
            globals: Vec::new(),
            global_init_values: std::collections::HashMap::new(),
            global_init_strings: std::collections::HashMap::new(),
            global_init_arrays: std::collections::HashMap::new(),
            raw_data_items: Vec::new(),
            global_init_structs: std::collections::HashMap::new(),
            global_init_functions: std::collections::HashMap::new(),
            dynamic_init_globals: std::collections::HashSet::new(),
            local_globals: std::collections::HashSet::new(),
            extern_fn_names: std::collections::HashSet::new(),
            extern_system_abi: std::collections::HashMap::new(),
            extern_link_names: std::collections::HashMap::new(),
            vtable_impls: Vec::new(),
            type_value_kinds: std::collections::HashMap::new(),
        }
    }

    /// Declaration kind of a named aggregate, or `None` when the name was never
    /// registered. Callers MUST treat `None` as "leave behaviour unchanged".
    pub fn type_is_value_kind(&self, name: &str) -> Option<bool> {
        self.type_value_kinds.get(name).copied()
    }
}

impl Default for MirModule {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::BinOp;
    use crate::mir::blocks::Terminator;
    use crate::mir::instructions::MirInst;

    #[test]
    fn test_mir_function_creation() {
        let func = MirFunction::new("test".to_string(), TypeId::VOID, Visibility::Private);
        assert_eq!(func.name, "test");
        assert_eq!(func.blocks.len(), 1);
        assert_eq!(func.entry_block, BlockId(0));
        assert!(!func.is_public());
    }

    #[test]
    fn test_mir_function_visibility() {
        let pub_func = MirFunction::new("pub_fn".to_string(), TypeId::VOID, Visibility::Public);
        let priv_func = MirFunction::new("priv_fn".to_string(), TypeId::VOID, Visibility::Private);

        assert!(pub_func.is_public());
        assert!(!priv_func.is_public());
        assert_eq!(pub_func.visibility, Visibility::Public);
        assert_eq!(priv_func.visibility, Visibility::Private);
    }

    #[test]
    fn test_vreg_allocation() {
        let mut func = MirFunction::new("test".to_string(), TypeId::VOID, Visibility::Private);

        let r0 = func.new_vreg();
        let r1 = func.new_vreg();
        let r2 = func.new_vreg();

        assert_eq!(r0, VReg(0));
        assert_eq!(r1, VReg(1));
        assert_eq!(r2, VReg(2));
    }

    #[test]
    fn test_block_creation() {
        let mut func = MirFunction::new("test".to_string(), TypeId::VOID, Visibility::Private);

        let b1 = func.new_block();
        let b2 = func.new_block();

        assert_eq!(b1, BlockId(1));
        assert_eq!(b2, BlockId(2));
        assert_eq!(func.blocks.len(), 3);
    }

    #[test]
    fn test_mir_instructions() {
        let mut func = MirFunction::new("add".to_string(), TypeId::I64, Visibility::Public);

        let r0 = func.new_vreg();
        let r1 = func.new_vreg();
        let r2 = func.new_vreg();

        let entry = func.block_mut(BlockId(0)).unwrap();
        entry.instructions.push(MirInst::ConstInt { dest: r0, value: 1 });
        entry.instructions.push(MirInst::ConstInt { dest: r1, value: 2 });
        entry.instructions.push(MirInst::BinOp {
            dest: r2,
            op: BinOp::Add,
            left: r0,
            right: r1,
        });
        entry.terminator = Terminator::Return(Some(r2));

        assert_eq!(entry.instructions.len(), 3);
    }

    /// A value defined in the entry block and used only in the last block of a
    /// very long chain whose blocks are stored in REVERSE flow order (what a
    /// 1500-arm `match` lowers to: merge blocks are created before the nested
    /// else-chain blocks). The old round-robin liveness solver needed one full
    /// sweep per block here and stalled for minutes; the worklist solver is
    /// linear in the chain length.
    #[test]
    fn test_compute_live_ins_long_reverse_ordered_chain() {
        const N: usize = 5000;
        let mut func = MirFunction::new("chain".to_string(), TypeId::I64, Visibility::Private);
        let x = func.new_vreg();
        let y = func.new_vreg();
        let ids: Vec<BlockId> = (0..N).map(|_| func.new_block()).collect();
        // Flow: entry -> ids[N-1] -> ids[N-2] -> ... -> ids[0] (uses x, returns).
        func.block_mut(BlockId(0)).unwrap().instructions.push(MirInst::ConstInt { dest: x, value: 7 });
        func.block_mut(BlockId(0)).unwrap().terminator = Terminator::Jump(ids[N - 1]);
        for i in 1..N {
            func.block_mut(ids[i]).unwrap().terminator = Terminator::Jump(ids[i - 1]);
        }
        let last = func.block_mut(ids[0]).unwrap();
        last.instructions.push(MirInst::Copy { dest: y, src: x });
        last.terminator = Terminator::Return(Some(y));

        let live_in = func.compute_live_ins();
        assert!(live_in[&BlockId(0)].is_empty(), "x is defined in the entry block");
        for id in &ids {
            assert!(live_in[id].contains(&x), "x must be live into {:?}", id);
            assert!(!live_in[id].contains(&y));
        }
    }
}
