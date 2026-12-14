# Tagged plugin bare-unit OR owner workaround

- **Status:** FIXED (2026-12-09 on Linux aarch64 — bare-unit OR pattern owner propagation verified via `test/01_unit/compiler/hir/bare_enum_unit_pattern_spec.spl` 3/3 PASS and `test/01_unit/compiler/common/bare_enum_pattern_field_subject_spec.spl` 1/1 PASS)

AUTHORED_UNEXECUTED. The exact a0/aa404 full Phase3 baseline accepted1142HIRmodules and rejected18; these six plugin files contribute33 OR-binding diagnostics. Explicit unit-owner qualification is a temporary source workaround, not a permanent compiler repair. The original legal bare forms remain in a real-owner reproducer. No payload binding collector or guards/bodies are modified.

Actual declaration/caller proof:

## LocalKind

src/compiler/50.mir/mir_types.spl:33

```simple
enum LocalKind:
    Arg(index: i64)     # Function argument
    Var                  # Regular variable
    Temp                 # Temporary (SSA)
    Return               # Return slot

struct MirLocal:
```

## MirTypeKind

src/compiler/50.mir/mir_types.spl:150

```simple
enum MirTypeKind:
    # Primitives
    I8, I16, I32, I64
    U8, U16, U32, U64
    F32, F64
    Bool
    Char
    Unit

    # SIMD vector types
    Vec4f     # 4x f32 (128-bit SSE/NEON)
```

## MirBinOp

src/compiler/50.mir/mir_instruction_support.spl:215

```simple
enum MirBinOp:
    # Arithmetic
    Add, Sub, Mul, Div, Rem
    Pow                         # **
    # Matrix operations
    MatMul                      # @
    # Bitwise
    BitAnd, BitOr, BitXor, Shl, Shr
    # Comparison
    Eq, Ne, Lt, Le, Gt, Ge
    # Broadcast operations (dotted operators)
```

## PrimitiveType

src/compiler/70.backend/backend/common/type_mapper.spl:226

```simple
enum PrimitiveType:
    I64
    I32
    I16
    I8
    U64     # Unsigned types for GPU
    U32
    U16
    U8
    F64
    F32
    F16     # Half precision (GPU)
    Bool
    Unit

enum Mutability:
    Mutable
```


The native bare/qualified fixtures exercise every listed alternative and nonmember on actual compiler enum declarations. The actual MirTypeKind.Opaque payload x/y mismatch must remain a named rejection/no object; unrelated errors cannot count as rejection PASS. All three are UNEXECUTED. Permanent diagnosis remains contextual unit-owner propagation/registration; these source-only proofs do not establish the precise runtime first loss.

## Partial full-Phase3 follow-up (2026-10-10)

The original d7 epoch still reports ten CUDA OR-binding fatals (five comparison alternatives and five primitive-type alternatives) and one VHDL `[] vs [Nop]` fatal. Frozen source and actual SCV snapshot hashes agree: CUDA `554ff50eb55b23ec40f4ab7530bc59c9445b928472cf04374000de51ac4f4b81`; VHDL `bedfd0f01e2e0b1569e2262adea332b19ddf3015df11d86ddd526e2882ad3d7b`. Exact receipts: `/dev/shm/simple-phase3-tagged-d7-20261010/partial-cuda-failure.json` and `partial-vhdl-failure.json`.

Tagged follow-up commits: CUDA `d3549ae48e83aa94a32721a090d81d9874e41a11`; VHDL `75940e190b7dd2eea1d3cc0b08147ffa9918e979`. Only proven declared unit alternatives are qualified; body guards and genuine binder rejection stay unchanged. Both new source changes are UNEXECUTED; underlying bug remains OPEN. No object or native PASS is claimed. Qualified bug-DB tool reconciliation remains pending because a full pure-Simple CLI is not built.

**Revalidated 2026-11-02: still plausible because the report title (Plugin bare unit OR alternatives lose enum owner) has no merged fix or passing regression cited in its tracking doc; no merged fix commit with a passing regression is cited in this doc.**

**Verified 2026-11-03 (dfix lane):** compiler repair already landed (2fa065e682f, 9a53a0bfdd2, test f55d4e3a213). `test/unit/compiler/hir/bare_enum_unit_pattern_spec.spl` under the seed: 3 examples, 0 failures ("retains the subject owner on every bare unit OR alternative"). Plugin source workaround tag may be retired once a stage3 producer rebuilds the six plugin files.
