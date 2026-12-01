// =============================================================================
// MIR instruction enum definition
// =============================================================================
//
// This section contains the main MirInst enum with all 80+ instruction variants.

/// One nested struct-valued field slot of an `AggregateCopy` that must be
/// deep-copied (F1/S5 deep-copy extension, 2026-08-10). `word_index` is the
/// 8-byte slot index within the parent's storage. The tree is built at MIR
/// lowering from the HIR type registry with a visited-type-name path guard,
/// so it is finite by construction even for (ill-formed) self-referential
/// value types; codegen recursion is bounded by this static tree's depth.
#[derive(Debug, Clone, PartialEq)]
pub struct AggregateFieldCopy {
    pub word_index: u32,
    pub byte_size: u32,
    /// Name of this field's declared struct type, when resolvable. Codegen
    /// needs it to apply the same +8 vtable-header shift that `StructInit`
    /// and `effective_field_offset` apply for trait-implementing structs:
    /// without it a nested vtable-carrying struct is copied 8 bytes short and
    /// its LAST field slot falls outside the copy. See
    /// doc/08_tracking/bug/sj_segv_struct_param_field_extract_2026-08-27.md
    pub type_name: Option<String>,
    /// Whether THIS field's own struct type carries an 8-byte vtable header,
    /// resolved post-lowering by `qualify_native_struct_layouts` from
    /// `type_name` (mirrors `MirInst::FieldGet`/`FieldSet::owner_has_vtable`).
    /// `None` until that pass runs (e.g. single-file/non-native-project
    /// compiles); codegen must treat `None` the same as `Some(false)`.
    pub owner_has_vtable: Option<bool>,
    pub nested: Vec<AggregateFieldCopy>,
}

/// MIR instruction
#[derive(Debug, Clone, PartialEq)]
pub enum MirInst {
    /// Load constant integer
    ConstInt { dest: VReg, value: i64 },

    /// Load constant float
    ConstFloat { dest: VReg, value: f64 },

    /// Load constant bool
    ConstBool { dest: VReg, value: bool },

    /// Copy value from one register to another
    Copy { dest: VReg, src: VReg },

    /// Duplicate the STORAGE behind an aggregate value (lane F1 / S5).
    ///
    /// `Copy` duplicates the *register*, which for a struct means duplicating
    /// the tagged heap pointer — i.e. it ALIASES. This instruction duplicates
    /// the pointed-to bytes and yields a pointer to the fresh copy, which is
    /// what `struct` (value semantics) requires and what `class`
    /// (identity semantics) must NOT get.
    ///
    /// Emitted ONLY where MIR lowering has positively established that the
    /// operand's declared type is a value type
    /// (`MirModule::type_is_value_kind(name) == Some(true)`). `None` means
    /// UNKNOWN — builtins, imported-but-unlowered aggregates, synthesized
    /// pseudo-structs — and must never be treated as a value type, because
    /// copying an identity type converts the class defect into its struct
    /// sibling. See
    /// `doc/03_plan/ui/perf/f1_class_identity_kind_propagation_plan_2026-08-09.md` §4.
    ///
    /// Copies `byte_size` bytes of the aggregate's own storage, then
    /// deep-copies exactly the field slots listed in `deep_fields` — the
    /// fields lowering positively established to hold a nested DECLARED
    /// VALUE TYPE (`struct`). Class/actor/array/text/unknown fields stay
    /// shallow, preserving identity semantics and array/text's own
    /// already-correct copy paths.
    AggregateCopy {
        dest: VReg,
        src: VReg,
        /// Total byte size of the aggregate's own storage, as computed for
        /// `StructInit::struct_size` at the declaration site.
        byte_size: u32,
        /// Declared type name used to resolve the copied object's header
        /// layout after lowering (the value-kind decision is already made).
        type_name: Option<String>,
        /// Whether the copied type itself carries an 8-byte vtable header.
        /// `None` at lowering time (the whole-project vtable owner set isn't
        /// known yet); resolved by `qualify_native_struct_layouts` from
        /// `type_name`, exactly like `FieldGet`/`FieldSet::owner_has_vtable`.
        /// Without it, a vtable-bearing aggregate is copied starting at the
        /// header word instead of the header-shifted field block: every
        /// field shifts by one slot and the last field falls outside the
        /// copy. See
        /// doc/08_tracking/bug/sj_segv_struct_param_field_extract_2026-08-27.md
        owner_has_vtable: Option<bool>,
        /// Statically-resolved nested struct-valued field slots that must be
        /// deep-copied. Built at lowering (where the type registry lives);
        /// codegen follows this tree blindly. Empty = plain shallow copy.
        deep_fields: Vec<AggregateFieldCopy>,
    },

    /// Binary operation
    BinOp {
        dest: VReg,
        op: BinOp,
        left: VReg,
        right: VReg,
    },

    /// Unary operation
    UnaryOp { dest: VReg, op: UnaryOp, operand: VReg },

    /// Type cast operation
    Cast {
        dest: VReg,
        source: VReg,
        from_ty: TypeId,
        to_ty: TypeId,
    },

    /// Function call with effect tracking
    Call {
        dest: Option<VReg>,
        target: CallTarget,
        args: Vec<VReg>,
    },

    /// Inline assembly. `constraints` is the finished LLVM constraint string
    /// (outputs first, then inputs, then `~{clobber}` entries) and
    /// `instructions` already has `{name}` placeholders rewritten to `$N`.
    /// `outputs` are the vregs the asm defines (in constraint order, with the
    /// declared type of the bound place); `inputs` are the vregs it reads.
    /// A raw block has empty operands and an empty constraint string.
    InlineAsm {
        dialect: crate::hir::AsmDialect,
        instructions: Vec<String>,
        volatile: bool,
        constraints: String,
        inputs: Vec<VReg>,
        outputs: Vec<(VReg, TypeId)>,
    },

    /// Load from memory
    Load { dest: VReg, addr: VReg, ty: TypeId },

    /// Store to memory
    Store { addr: VReg, value: VReg, ty: TypeId },

    /// Load from global variable
    GlobalLoad {
        dest: VReg,
        global_name: String,
        ty: TypeId,
    },

    /// Store to global variable
    GlobalStore {
        global_name: String,
        value: VReg,
        ty: TypeId,
    },

    /// Get address of local variable
    LocalAddr { dest: VReg, local_index: usize },

    /// Get element pointer (for arrays/structs)
    GetElementPtr { dest: VReg, base: VReg, index: VReg },

    /// GC allocation (explicit for verification)
    GcAlloc { dest: VReg, ty: TypeId },

    /// Blocking wait (explicit for verification)
    Wait { dest: Option<VReg>, target: VReg },

    // =========================================================================
    // Pointer instructions
    // =========================================================================
    /// Allocate a new pointer wrapping a value
    PointerNew { dest: VReg, kind: PointerKind, value: VReg },

    /// Create a borrow reference (immutable or mutable)
    PointerRef {
        dest: VReg,
        kind: PointerKind, // Borrow or BorrowMut
        source: VReg,
    },

    /// Dereference a pointer to get its value
    PointerDeref {
        dest: VReg,
        pointer: VReg,
        kind: PointerKind,
    },

    // =========================================================================
    // Memory safety instructions (Drop/cleanup)
    // =========================================================================
    /// Drop a value at scope exit (calls destructor if applicable).
    /// Generated at scope boundaries to ensure proper cleanup ordering (LIFO).
    /// For Rust-level memory safety, this instruction ensures:
    /// - Unique/Isolated pointers are freed
    /// - Borrowed references are released
    /// - Custom Drop implementations are called
    Drop {
        /// The value to drop
        value: VReg,
        /// Type of the value (for correct cleanup behavior)
        ty: TypeId,
    },

    /// Mark the end of a value's scope (for borrow checker).
    /// This is a no-op at runtime but provides lifetime information
    /// for static analysis and verification.
    EndScope {
        /// Local index that's going out of scope
        local_index: usize,
    },

    // =========================================================================
    // Interpreter fallback instructions (will be removed once all codegen implemented)
    // =========================================================================
    /// Call interpreter for a function that can't be compiled yet.
    /// This is a temporary fallback - will be removed once all features have native codegen.
    InterpCall {
        dest: Option<VReg>,
        func_name: String,
        args: Vec<VReg>,
        /// True when the callee's declared return type is a heap/composite value
        /// (tuple, text, array) whose `RuntimeValue` must stay boxed across the
        /// `rt_interp_call` bridge. When false (scalar/handle/bool returns, the
        /// default), codegen unboxes the result to a raw i64. See
        /// `compile_interp_call` in codegen/instr/core.rs.
        boxed_result: bool,
    },

    /// Evaluate an expression via interpreter fallback.
    /// Temporary - will be removed once all expressions have native codegen.
    InterpEval { dest: VReg, expr_index: u32 },

    // =========================================================================
    // Collection instructions
    // =========================================================================
    /// Create an array literal from elements
    ArrayLit { dest: VReg, elements: Vec<VReg> },

    /// Create a tuple literal from elements
    TupleLit { dest: VReg, elements: Vec<VReg> },

    /// Create a SIMD vector literal from elements
    VecLit { dest: VReg, elements: Vec<VReg> },

    /// SIMD vector reduction: sum all lanes
    VecSum { dest: VReg, source: VReg },

    /// SIMD vector reduction: product of all lanes
    VecProduct { dest: VReg, source: VReg },

    /// SIMD vector reduction: minimum of all lanes
    VecMin { dest: VReg, source: VReg },

    /// SIMD vector reduction: maximum of all lanes
    VecMax { dest: VReg, source: VReg },

    /// SIMD vector reduction: all lanes are true (bool vector)
    VecAll { dest: VReg, source: VReg },

    /// SIMD vector reduction: any lane is true (bool vector)
    VecAny { dest: VReg, source: VReg },

    /// SIMD lane extract: v[idx] -> element
    VecExtract { dest: VReg, vector: VReg, index: VReg },

    /// SIMD lane insert: v.with(idx, val) -> new vector with lane replaced
    VecWith {
        dest: VReg,
        vector: VReg,
        index: VReg,
        value: VReg,
    },

    /// SIMD element-wise sqrt
    VecSqrt { dest: VReg, source: VReg },

    /// SIMD element-wise abs
    VecAbs { dest: VReg, source: VReg },

    /// SIMD element-wise floor
    VecFloor { dest: VReg, source: VReg },

    /// SIMD element-wise ceil
    VecCeil { dest: VReg, source: VReg },

    /// SIMD element-wise round
    VecRound { dest: VReg, source: VReg },

    /// SIMD shuffle: reorder lanes within a single vector
    VecShuffle {
        dest: VReg,
        source: VReg,
        /// Indices array register (contains lane indices)
        indices: VReg,
    },

    /// SIMD blend: merge two vectors using an indices array
    /// Indices 0..N select from first vector, N..2N from second
    VecBlend {
        dest: VReg,
        first: VReg,
        second: VReg,
        /// Indices array register
        indices: VReg,
    },

    /// SIMD masked select: mask.select(a, b) -> select from a where true, b where false
    VecSelect {
        dest: VReg,
        /// Bool mask vector
        mask: VReg,
        /// Values to select where mask is true
        if_true: VReg,
        /// Values to select where mask is false
        if_false: VReg,
    },

    /// SIMD load from array: f32x4.load(arr, offset) -> vec
    VecLoad {
        dest: VReg,
        /// Array to load from
        array: VReg,
        /// Offset into array
        offset: VReg,
        /// Number of lanes requested by the destination SIMD type
        lanes: u32,
    },

    /// SIMD store to array: v.store(arr, offset)
    VecStore {
        /// Vector to store
        source: VReg,
        /// Array to store into
        array: VReg,
        /// Offset into array
        offset: VReg,
    },

    /// SIMD gather (indexed load): f32x4.gather(arr, indices) -> vec
    VecGather {
        dest: VReg,
        /// Array to gather from
        array: VReg,
        /// Index vector
        indices: VReg,
    },

    /// SIMD scatter (indexed store): v.scatter(arr, indices)
    VecScatter {
        /// Vector to scatter
        source: VReg,
        /// Array to scatter into
        array: VReg,
        /// Index vector
        indices: VReg,
    },

    /// SIMD fused multiply-add: a.fma(b, c) -> a * b + c
    VecFma { dest: VReg, a: VReg, b: VReg, c: VReg },

    /// SIMD reciprocal: v.recip() -> 1.0 / v
    VecRecip { dest: VReg, source: VReg },

    /// SIMD masked load: f32x4.load_masked(arr, offset, mask, default) -> vec
    VecMaskedLoad {
        dest: VReg,
        array: VReg,
        offset: VReg,
        mask: VReg,
        default: VReg,
    },

    /// SIMD masked store: v.store_masked(arr, offset, mask)
    VecMaskedStore {
        source: VReg,
        array: VReg,
        offset: VReg,
        mask: VReg,
    },

    /// SIMD element-wise minimum: a.min(b) -> element-wise min of two vectors
    VecMinVec { dest: VReg, a: VReg, b: VReg },

    /// SIMD element-wise maximum: a.max(b) -> element-wise max of two vectors
    VecMaxVec { dest: VReg, a: VReg, b: VReg },

    /// SIMD clamp: v.clamp(lo, hi) -> element-wise clamp to range
    VecClamp {
        dest: VReg,
        source: VReg,
        lo: VReg,
        hi: VReg,
    },

    /// GPU atomic operation: add, sub, min, max, and, or, xor, exchange
    /// Returns the old value at the location
    GpuAtomic {
        dest: VReg,
        /// Operation type
        op: GpuAtomicOp,
        /// Pointer to atomic location
        ptr: VReg,
        /// Value to combine
        value: VReg,
    },

    /// GPU atomic compare exchange: gpu.atomic_compare_exchange(ptr, expected, desired)
    /// Returns (old_value, success_bool)
    GpuAtomicCmpXchg {
        dest: VReg,
        /// Pointer to atomic location
        ptr: VReg,
        /// Expected value
        expected: VReg,
        /// Desired new value
        desired: VReg,
    },

    /// Create a dictionary literal from key-value pairs
    DictLit {
        dest: VReg,
        keys: Vec<VReg>,
        values: Vec<VReg>,
    },

    /// Get an element from a collection by index
    IndexGet { dest: VReg, collection: VReg, index: VReg },

    /// Set an element in a collection by index
    IndexSet { collection: VReg, index: VReg, value: VReg },

    /// Create a slice of a collection
    SliceOp {
        dest: VReg,
        collection: VReg,
        start: Option<VReg>,
        end: Option<VReg>,
        step: Option<VReg>,
    },

    /// Spread/unpack a collection into multiple values
    Spread { dest: VReg, source: VReg },

    /// Create a constant string
    ConstString { dest: VReg, value: String },

    /// Create a symbol
    ConstSymbol { dest: VReg, value: String },

    /// Format string interpolation
    FStringFormat { dest: VReg, parts: Vec<FStringPart> },

    // =========================================================================
    // Closure instructions (Phase 3)
    // =========================================================================
    /// Create a closure with captured variables (zero-cost: typed struct allocation)
    ClosureCreate {
        dest: VReg,
        /// Function name for direct call
        func_name: String,
        /// Total closure size: 8 (fn_ptr) + sum of capture sizes
        closure_size: u32,
        /// Byte offsets for each capture (first capture at offset 8)
        capture_offsets: Vec<u32>,
        /// Types of captured variables (for correct store instruction)
        capture_types: Vec<TypeId>,
        /// Captured variable values
        captures: Vec<VReg>,
        /// Lambda parameter locals that must become outlined function params
        lambda_params: Vec<LambdaParamBinding>,
        /// Body block for lambda extraction (used by expand_with_outlined)
        body_block: Option<super::BlockId>,
        /// Result type of the lambda body, as inferred by HIR.
        ///
        /// Carried here so `mir::closure_call_types` can push the lambda's real
        /// signature into the `IndirectCall` sites that consume this closure.
        /// The callee expression at such a site is usually a plain local whose
        /// static type is ANY, so the call boundary would otherwise be untyped
        /// and no value encoding could be chosen. `TypeId::ANY` when unknown.
        return_type: TypeId,
    },

    /// Indirect call through a closure or function pointer (zero-cost: load + indirect call)
    IndirectCall {
        dest: Option<VReg>,
        /// The closure/function pointer to call
        callee: VReg,
        /// Parameter types for the call signature
        param_types: Vec<TypeId>,
        /// Return type
        return_type: TypeId,
        /// Arguments to pass
        args: Vec<VReg>,
        /// Effect annotation for the call
        effect: Effect,
        /// `param_types`/`return_type` are the callee's DECLARED function
        /// type and the arguments were coerced to those slots
        /// (`coerce_args_for_param_slots`). Then an `ANY` slot is, by the
        /// declared-slot convention, a tagged `RuntimeValue` word (an erased
        /// generic `T`, or `any`) rather than a value of unknown encoding,
        /// and the JIT closure ABI may carry it. `false` when the signature
        /// is only a guess from the argument types.
        signature_declared: bool,
    },

    // =========================================================================
    // Object/Method instructions (Phase 4)
    // =========================================================================
    /// Initialize a struct/class instance (zero-cost: inline allocation + stores)
    StructInit {
        dest: VReg,
        /// Type ID for the struct
        type_id: TypeId,
        /// Struct's declared name, resolved from the LOCAL (per-module) type
        /// registry at lowering time. `type_id` is only unique WITHIN the
        /// HIR module that allocated it (`TypeIdAllocator` restarts at 16 for
        /// every module) — two unrelated structs in different modules can
        /// and do land on the same numeric `type_id`. Codegen's vtable
        /// bookkeeping is a whole-program map, so it must key on this
        /// collision-free name (when available) rather than the raw
        /// `type_id` alone. See bug
        /// simpleos_native_build_field_defaults_and_boxed_trait_dispatch_2026-07-16
        /// Symptom B.
        struct_name: Option<String>,
        /// Qualified provider-owned vtable data symbol for an imported
        /// vtable-bearing type. Native-project qualification fills this after
        /// MIR lowering; local construction continues to use the backend's
        /// `struct_name -> DataId` map.
        vtable_symbol: Option<String>,
        /// Total struct size in bytes (for allocation)
        struct_size: u32,
        /// Byte offsets for each field (for direct stores)
        field_offsets: Vec<u32>,
        /// Field types (for correct store instruction)
        field_types: Vec<TypeId>,
        /// Field values in declaration order
        field_values: Vec<VReg>,
    },

    /// Get a field from an object (zero-cost: pointer arithmetic + load)
    FieldGet {
        dest: VReg,
        object: VReg,
        /// Collision-free receiver owner name when known. Imported modules
        /// allocate independent numeric TypeIds, so codegen must not use the
        /// receiver TypeId alone to decide whether a trait vtable header is
        /// present.
        owner_name: Option<String>,
        /// Authoritative project-wide vtable-layout decision for a named
        /// owner. Importing modules do not emit the provider's vtable object,
        /// so their local codegen maps cannot rediscover this fact.
        owner_has_vtable: Option<bool>,
        /// Byte offset from object pointer (computed at compile time)
        byte_offset: u32,
        /// Field type (for correct load instruction)
        field_type: TypeId,
    },

    /// Set a field on an object (zero-cost: pointer arithmetic + store)
    FieldSet {
        object: VReg,
        /// Collision-free receiver owner name when known.
        owner_name: Option<String>,
        /// Authoritative project-wide vtable-layout decision when known.
        owner_has_vtable: Option<bool>,
        /// Byte offset from object pointer (computed at compile time)
        byte_offset: u32,
        /// Field type (for correct store instruction)
        field_type: TypeId,
        value: VReg,
    },

    /// Static method call (zero-cost: direct function call)
    /// Receiver type is known at compile time, so we can call directly.
    MethodCallStatic {
        dest: Option<VReg>,
        receiver: VReg,
        /// Direct function name (Type::method format)
        func_name: String,
        /// Arguments (not including receiver)
        args: Vec<VReg>,
    },

    /// Virtual method call (vtable-based dispatch for dyn types)
    /// Only used when receiver type is unknown at compile time.
    MethodCallVirtual {
        dest: Option<VReg>,
        receiver: VReg,
        /// Vtable slot index (computed at compile time)
        vtable_slot: u32,
        /// Trait whose vtable `vtable_slot` indexes (the `trait_infos` key).
        /// An object's header holds only its FIRST impl's table, so codegen
        /// uses this to redirect a class whose table for this trait differs.
        /// `None` when unknown (hand-built MIR): header table as before.
        trait_name: Option<String>,
        /// Method signature for indirect call
        param_types: Vec<TypeId>,
        return_type: TypeId,
        /// Arguments (not including receiver)
        args: Vec<VReg>,
    },

    /// Built-in method call (e.g., array.push, string.len)
    BuiltinMethod {
        dest: Option<VReg>,
        receiver: VReg,
        /// Type of the receiver (for dispatch)
        receiver_type: String,
        /// Method name
        method: String,
        /// Arguments (not including receiver)
        args: Vec<VReg>,
    },

    /// Extern class method call (SFFI object method dispatch)
    /// Used for `extern class` method calls (static, immutable, mutable).
    ExternMethodCall {
        dest: Option<VReg>,
        /// Receiver (None for static methods)
        receiver: Option<VReg>,
        /// Extern class name
        class_name: String,
        /// Method name
        method_name: String,
        /// Method kind (static, immutable, mutable)
        is_static: bool,
        /// Arguments (not including receiver for instance methods)
        args: Vec<VReg>,
    },

    // =========================================================================
    // Pattern matching instructions (Phase 5)
    // =========================================================================
    /// Test if a value matches a pattern
    PatternTest {
        dest: VReg,
        subject: VReg,
        pattern: MirPattern,
    },

    /// Bind variables from a pattern match
    PatternBind {
        dest: VReg,
        subject: VReg,
        /// Binding path within the pattern
        binding: PatternBinding,
    },

    /// Get enum discriminant (variant index)
    EnumDiscriminant { dest: VReg, value: VReg },

    /// Get enum payload
    EnumPayload { dest: VReg, value: VReg },

    /// Create a unit enum variant (no payload)
    EnumUnit {
        dest: VReg,
        /// Enum type name
        enum_name: String,
        /// Variant name
        variant_name: String,
        /// Variant index in its OWNING enum's declaration, fixed at MIR
        /// lowering (#6953); codegen must not re-derive it from the name.
        discriminant: u32,
    },

    /// Create an enum variant with payload
    EnumWith {
        dest: VReg,
        /// Enum type name
        enum_name: String,
        /// Variant name
        variant_name: String,
        /// Variant index in its OWNING enum's declaration (#6953).
        discriminant: u32,
        /// Payload value
        payload: VReg,
    },

    // =========================================================================
    // Union type instructions
    // =========================================================================
    /// Get the discriminant (type index) of a union value
    UnionDiscriminant { dest: VReg, value: VReg },

    /// Extract the payload value from a union
    UnionPayload {
        dest: VReg,
        value: VReg,
        /// Expected type index (for type safety)
        type_index: usize,
    },

    /// Wrap a value into a union type
    UnionWrap {
        dest: VReg,
        /// The value to wrap
        value: VReg,
        /// Index of the type in the union's variant list
        type_index: usize,
    },

    // =========================================================================
    // Async/Generator instructions (Phase 6)
    // =========================================================================
    /// Create a future
    FutureCreate {
        dest: VReg,
        /// Block containing the async body
        body_block: BlockId,
    },

    /// Await a future
    Await { dest: VReg, future: VReg },

    /// Spawn an actor
    ActorSpawn {
        dest: VReg,
        /// Block containing the actor body
        body_block: BlockId,
    },

    /// Send a message to an actor
    ActorSend { actor: VReg, message: VReg },

    /// Receive a message from the current actor's mailbox
    ActorRecv { dest: VReg },

    /// Join an actor, waiting for it to complete
    /// Returns 1 on success, 0 on failure
    ActorJoin { dest: VReg, actor: VReg },

    /// Reply to parent actor by sending a message
    /// Returns NIL (void operation)
    ActorReply { message: VReg },

    /// Create a generator
    GeneratorCreate {
        dest: VReg,
        /// Block containing the generator body
        body_block: BlockId,
    },

    /// Yield a value from a generator
    Yield { value: VReg },

    /// Get next value from a generator
    GeneratorNext { dest: VReg, generator: VReg },

    // =========================================================================
    // Error handling instructions (Phase 7)
    // =========================================================================
    /// Try to unwrap a Result/Option, branching on error
    TryUnwrap {
        dest: VReg,
        value: VReg,
        /// Block to jump to on error
        error_block: BlockId,
        /// Register to store error value
        error_dest: VReg,
    },

    /// Create Option::Some
    OptionSome { dest: VReg, value: VReg },

    /// Create Option::None
    OptionNone { dest: VReg },

    /// Create Result::Ok
    ResultOk { dest: VReg, value: VReg },

    /// Create Result::Err
    ResultErr { dest: VReg, value: VReg },

    // =========================================================================
    // Contract instructions (Design by Contract support)
    // =========================================================================
    /// Check a contract condition (precondition, postcondition, or invariant).
    /// Panics with contract violation error if condition is false.
    ContractCheck {
        /// The condition to check (should be boolean)
        condition: VReg,
        /// Type of contract being checked
        kind: ContractKind,
        /// Function name for error message
        func_name: String,
        /// Optional custom error message
        message: Option<String>,
    },

    /// Capture a value at function entry for use in postconditions with old().
    /// The captured value is stored in a temporary slot.
    ContractOldCapture {
        /// Destination for the captured value
        dest: VReg,
        /// The expression value to capture
        value: VReg,
    },

    // =========================================================================
    // Coverage instrumentation instructions
    // =========================================================================
    /// Record a decision evaluation for decision coverage.
    /// Tracks both true and false outcomes of boolean decisions (if/while/match guards).
    DecisionProbe {
        /// Unique ID of this decision within the function
        decision_id: u32,
        /// The decision result (boolean value)
        result: VReg,
        /// Source location for mapping back to source
        file: String,
        line: u32,
        column: u32,
    },

    /// Record a condition evaluation for condition/MC-DC coverage.
    /// Tracks individual conditions within compound boolean expressions.
    ConditionProbe {
        /// ID of the parent decision
        decision_id: u32,
        /// Unique ID of this condition within the decision
        condition_id: u32,
        /// The condition result (boolean value)
        result: VReg,
        /// Source location
        file: String,
        line: u32,
        column: u32,
    },

    /// Record block entry for path coverage.
    /// Tracks which execution paths are taken through functions.
    PathProbe {
        /// Unique ID of the execution path
        path_id: u32,
        /// ID of the current block in the path
        block_id: u32,
    },

    /// Check that a value is within the bounds of a unit type.
    /// In debug mode, panics if the value is out of range.
    /// In release mode, applies the overflow behavior (wrap, saturate, or no-op).
    UnitBoundCheck {
        /// The value to check
        value: VReg,
        /// Unit type name for error messages
        unit_name: String,
        /// Lower bound (inclusive)
        min: i64,
        /// Upper bound (inclusive)
        max: i64,
        /// Overflow behavior (default=panic in debug, no-op in release)
        overflow: UnitOverflowBehavior,
    },

    /// Widen a unit value to a larger representation.
    /// Example: u8 distance → u16 distance (lossless conversion)
    UnitWiden {
        /// Destination register (wider type)
        dest: VReg,
        /// Source value (narrow type)
        value: VReg,
        /// Source type bit width
        from_bits: u8,
        /// Destination type bit width
        to_bits: u8,
        /// Whether source is signed
        signed: bool,
    },

    /// Narrow a unit value to a smaller representation with bounds checking.
    /// Example: u16 distance → u8 distance (may overflow)
    UnitNarrow {
        /// Destination register (narrower type)
        dest: VReg,
        /// Source value (wide type)
        value: VReg,
        /// Source type bit width
        from_bits: u8,
        /// Destination type bit width
        to_bits: u8,
        /// Whether types are signed
        signed: bool,
        /// Overflow behavior
        overflow: UnitOverflowBehavior,
    },

    /// Saturate a unit value to its type bounds.
    /// Clamps the value to [min, max] without error.
    UnitSaturate {
        /// Destination register
        dest: VReg,
        /// Source value
        value: VReg,
        /// Minimum bound
        min: i64,
        /// Maximum bound
        max: i64,
    },

    // =========================================================================
    // GPU instructions (software backend + future hardware)
    // =========================================================================
    /// Get global work item ID for a dimension (0=x, 1=y, 2=z)
    GpuGlobalId { dest: VReg, dim: u8 },

    /// Get local work item ID within work group
    GpuLocalId { dest: VReg, dim: u8 },

    /// Get work group ID
    GpuGroupId { dest: VReg, dim: u8 },

    /// Get global work size (total work items)
    GpuGlobalSize { dest: VReg, dim: u8 },

    /// Get local work group size
    GpuLocalSize { dest: VReg, dim: u8 },

    /// Get number of work groups
    GpuNumGroups { dest: VReg, dim: u8 },

    /// Work group barrier (synchronize all work items in group)
    GpuBarrier,

    /// Memory fence (ensure memory ordering)
    GpuMemFence { scope: GpuMemoryScope },

    /// SIMD neighbor load: load from array at (this.index() +/- 1)
    NeighborLoad {
        dest: VReg,
        array: VReg,
        direction: NeighborDirection,
    },

    /// Allocate shared memory (work group local)
    GpuSharedAlloc {
        dest: VReg,
        element_type: TypeId,
        size: u32,
    },

    /// GPU memory load f64: load f64 value from ptr[index]
    GpuLoadF64 { dest: VReg, ptr: VReg, index: VReg },

    /// GPU memory store f64: store f64 value to ptr[index]
    GpuStoreF64 { ptr: VReg, index: VReg, value: VReg },

    /// GPU memory load i64: load i64 value from ptr[index]
    GpuLoadI64 { dest: VReg, ptr: VReg, index: VReg },

    /// GPU memory store i64: store i64 value to ptr[index]
    GpuStoreI64 { ptr: VReg, index: VReg, value: VReg },

    // =========================================================================
    // Parallel Iterator Instructions (#415)
    // =========================================================================
    /// Parallel map: applies a closure to each element in parallel
    /// `dest = par_map(input, closure)`
    ParMap {
        dest: VReg,
        input: VReg,
        closure: VReg,
        /// Backend preference: None = auto, Some = force specific backend
        backend: Option<ParallelBackend>,
    },

    /// Parallel reduce: combines elements using a binary operation
    /// `dest = par_reduce(input, initial, closure)`
    ParReduce {
        dest: VReg,
        input: VReg,
        initial: VReg,
        closure: VReg,
        backend: Option<ParallelBackend>,
    },

    /// Parallel filter: keeps elements matching predicate
    /// `dest = par_filter(input, predicate)`
    ParFilter {
        dest: VReg,
        input: VReg,
        predicate: VReg,
        backend: Option<ParallelBackend>,
    },

    /// Parallel for_each: executes closure for side effects
    /// `par_for_each(input, closure)`
    ParForEach {
        input: VReg,
        closure: VReg,
        backend: Option<ParallelBackend>,
    },

    // =========================================================================
    // Value Boxing Instructions (for SFFI boundary)
    // =========================================================================
    /// Box a native integer as RuntimeValue for SFFI calls.
    /// RuntimeValue layout: (value << 3) | TAG_INT, where TAG_INT = 0.
    /// Used when passing native integers to SFFI functions that expect RuntimeValue.
    BoxInt { dest: VReg, value: VReg },

    /// Box a native float as RuntimeValue for SFFI calls.
    /// RuntimeValue layout: (bits >> 3) << 3 | TAG_FLOAT, where TAG_FLOAT = 2.
    BoxFloat { dest: VReg, value: VReg },

    /// Unbox a RuntimeValue to native integer.
    /// Extracts: value >> 3 (sign-extended)
    UnboxInt { dest: VReg, value: VReg },

    /// Unbox a RuntimeValue to native float.
    /// Extracts: (value >> 3) << 3 as f64 bits
    UnboxFloat { dest: VReg, value: VReg },
}
