use super::contracts::HirContractClause;
use super::*;
use simple_parser::ast::Mutability;

/// Assembly syntax is semantic metadata, independent of memory clobbers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum AsmDialect {
    /// Preserve each backend's established syntax when no option is written.
    #[default]
    Default,
    Att,
    Intel,
}

impl AsmDialect {
    pub fn from_options<'a>(options: impl IntoIterator<Item = &'a str>) -> Result<Self, String> {
        let mut explicit = None;
        for option in options {
            let dialect = match option {
                "att_syntax" => Self::Att,
                "intel_syntax" => Self::Intel,
                _ => continue, // Unrelated options retain their existing policy.
            };
            if explicit.is_some_and(|previous| previous != dialect) {
                return Err("E-ASM-DIALECT: conflicting att_syntax and intel_syntax options".to_string());
            }
            explicit = Some(dialect);
        }
        Ok(explicit.unwrap_or_default())
    }
}

/// HIR statement
#[derive(Debug, Clone, PartialEq)]
pub enum HirStmt {
    Let {
        local_index: usize,
        ty: TypeId,
        value: Option<HirExpr>,
    },
    Assign {
        target: HirExpr,
        value: HirExpr,
    },
    Return(Option<HirExpr>),
    Expr(HirExpr),
    If {
        condition: HirExpr,
        then_block: Vec<HirStmt>,
        else_block: Option<Vec<HirStmt>>,
        /// Source (line, column) of the `if`/`elif` keyword, for decision-coverage
        /// probes emitted during MIR lowering (#674 follow-up: MIR-path probes
        /// previously always carried `line: 0, column: 0` because HIR had no
        /// span to thread through). `None` for synthesized/desugared ifs that
        /// have no single source location (e.g. `elif val` chains, SIMD-loop
        /// rewrites) — those still probe, just without a precise location.
        span: Option<(u32, u32)>,
    },
    While {
        condition: HirExpr,
        body: Vec<HirStmt>,
        /// Explicit loop-level SIMD request from `@simd`.
        simd_requested: bool,
        /// Loop invariants for verification
        invariants: Vec<HirContractClause>,
        /// Source (line, column) of the `while` keyword; see `If::span`.
        span: Option<(u32, u32)>,
    },
    /// For loop (lowered from ForStmt)
    /// Note: for loops can have invariants for verification
    For {
        /// Pattern binding for the loop variable
        pattern: String,
        /// Local index of the loop variable as allocated during HIR lowering.
        /// The body's `HirExprKind::Local(idx)` references this exact slot;
        /// binding by name in later stages is ambiguous because `add_local`
        /// appends a fresh slot for every same-named `val`/`var`/loop var
        /// (shadowing + sequential same-named loops both create duplicates).
        pattern_local: Option<usize>,
        /// The iterator expression
        iterable: HirExpr,
        /// Loop body
        body: Vec<HirStmt>,
        /// Explicit loop-level SIMD request from `@simd`.
        simd_requested: bool,
        /// Loop invariants for verification
        invariants: Vec<HirContractClause>,
    },
    Loop {
        body: Vec<HirStmt>,
        /// Explicit loop-level SIMD request from `@simd`.
        simd_requested: bool,
    },
    Break,
    Continue,
    /// Assert statement for inline contract checks
    /// assert condition, "message"
    Assert {
        condition: HirExpr,
        message: Option<String>,
        /// Source (line, column) of the `assert` keyword; see `HirStmt::If::span`.
        span: Option<(u32, u32)>,
    },
    /// Assume statement for verification assumptions
    /// assume condition, "message"
    /// In verification: creates hypothesis without proof (axiom-like)
    /// At runtime: behaves like assert (debug) or erased (release)
    Assume {
        condition: HirExpr,
        message: Option<String>,
        /// Source (line, column) of the `assume` keyword; see `HirStmt::If::span`.
        span: Option<(u32, u32)>,
    },
    /// Admit statement for skipping proofs (tracked)
    /// admit condition, "reason"
    /// In verification: marks as axiom, requires tracking
    /// At runtime: behaves like assert
    Admit {
        condition: HirExpr,
        message: Option<String>,
    },
    /// Proof hint for guiding Lean proof tactics (VER-020)
    /// lean hint: "simp"
    /// In verification: provides tactic hint for Lean prover
    /// At runtime: no-op (erased)
    ProofHint {
        hint: String,
    },
    /// Calculational proof block for step-by-step equational reasoning (VER-021)
    /// calc:
    ///     sum(0..=n)
    ///     == sum(0..n) + n        by: "definition"
    ///     == n * (n + 1) / 2      by: "factor"
    /// In verification: generates Lean calc proof
    /// At runtime: no-op (erased)
    Calc {
        steps: Vec<HirCalcStep>,
    },
    /// Inline assembly block. `operands` is empty for a raw block; otherwise it
    /// carries the `in(reg) expr` / `out(reg) place` / `inout(reg) place`
    /// bindings in source order so codegen can build the LLVM constraint string
    /// and substitute `{name}` placeholders. `clobbers` lists `clobber(reg)`
    /// register names.
    InlineAsm {
        dialect: AsmDialect,
        instructions: Vec<String>,
        volatile: bool,
        operands: Vec<HirAsmOperand>,
        clobbers: Vec<String>,
    },
    /// Defer statement for RAII/cleanup patterns
    /// defer: body or defer expr
    /// Semantics: LIFO execution at all exit points (return, end-of-block, error)
    /// In codegen: injected at scope exit points
    Defer {
        body: Vec<HirStmt>,
    },
}

/// Direction of an inline-asm operand binding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HirAsmOperandKind {
    /// `in(reg) expr` — value read by the asm.
    In,
    /// `out(reg) place` / `lateout(reg) place` — value written by the asm.
    Out,
    /// `inout(reg) place` — read then written through the same register.
    InOut,
}

/// One `name = in(reg) expr` style operand of an inline-asm block.
#[derive(Debug, Clone, PartialEq)]
pub struct HirAsmOperand {
    /// Placeholder name used as `{name}` in the template, if any.
    pub name: Option<String>,
    pub kind: HirAsmOperandKind,
    /// Register class (`reg`) or an explicit register name (`eax`, `a0`, `x0`).
    pub reg: String,
    /// The bound expression: any expression for `In`, an lvalue for `Out`/`InOut`.
    pub expr: HirExpr,
}

/// A single step in a calculational proof
#[derive(Debug, Clone, PartialEq)]
pub struct HirCalcStep {
    /// The expression in this step
    pub expr: HirExpr,
    /// Optional justification string (by: "reason")
    pub justification: Option<String>,
}

/// Immutable owner-qualified trait table shared by returned receiver locals.
#[derive(Debug, Clone)]
pub struct HirTraitDeclarationOwner {
    pub owner: String,
    pub source_file: std::path::PathBuf,
    pub info: HirTraitInfo,
    pub declaration: simple_parser::ast::TraitDef,
}

pub type HirTraitDispatch = std::sync::Arc<HirTraitDeclarationOwner>;

/// Local variable info
#[derive(Debug, Clone)]
pub struct LocalVar {
    pub name: String,
    pub ty: TypeId,
    /// Authored type name when available. This preserves trait/interface names
    /// that may erase to `Any` in the type registry.
    pub type_name_hint: Option<String>,
    /// Exact declared trait owner for dispatch only; never used for DI/security.
    pub trait_dispatch_owner: Option<HirTraitDispatch>,
    pub mutability: Mutability,
    /// A `&mut T` parameter, lowered as a mutable parameter of type `T`:
    /// assigning to it replaces the caller's value.
    pub borrowed_mut: bool,
    /// Per-parameter DI injection flag (#1013)
    pub inject: bool,
    /// Ghost variable - only exists for verification, erased at runtime
    /// Ghost variables can only be used in verified contexts
    pub is_ghost: bool,
}

impl LocalVar {
    /// Check if this variable is mutable (helper for backwards compatibility)
    pub fn is_mutable(&self) -> bool {
        self.mutability.is_mutable()
    }

    /// Check if this is a ghost variable (verification-only)
    pub fn is_ghost(&self) -> bool {
        self.is_ghost
    }
}
