//! JIR v1 seed entry: a narrow, versioned IR container for the shared
//! hotspot/JIT service.
//!
//! Design: `doc/05_design/compiler/jit/shared_hotspot_execution_service.md` §8.
//! Wire format reference and the producer-side twin:
//! `src/lib/common/exec_contract/jir_v1.spl`.
//!
//! The producer validates for its own language. This module trusts nothing: it
//! decodes the container, re-validates it structurally and by type, lowers it
//! to MIR and only then calls the existing `compile_module`. A module that
//! fails any check compiles nothing and reports a stable `E-JIR-<code>`.
//!
//! This is the phase-A numeric/control/call slice. What it lowers:
//! `I32`, `I64`, `F32`, `F64`, and `Bool` registers; constants (`i32`, `i64`,
//! `f32`, `f64`, `bool`); wrapping add/sub/mul; signed and unsigned div/rem; and/or/xor;
//! shifts and rotates (`rotl`/`rotr`) with width-masked counts; bit counts
//! (`clz`/`ctz`/`popcnt`); signed and unsigned int comparisons;
//! int width conversions (`0x40..=0x42`); `f64` arithmetic (`0x50..=0x53`),
//! comparisons (`0x58..=0x5D`), and conversions (`0x60..=0x65`); `select` (`0x70`);
//! direct `call` (`0x78`); allow-listed `host_call` (`0x79`); and `ret`, `jump`,
//! `branch`, `switch`, `trap`. An `f32` register is a real MIR `F32` local and
//! an `f32` constant is its exact `f64` widening narrowed back with one cast.
//! `f32` signature parameters/results (the uniform-i64 call boundary does not
//! carry f32 yet) and `f32` loads/stores (an f32 crosses that boundary as a
//! promoted f64, which does not keep a signalling NaN) keep frozen numbers and
//! are answered with `E-JIR-900` (valid, not lowered here), never an
//! "invalid" code.
//!
//! Phase B, linear memory (`0x80..=0x98`, `memory.size` `0xA0`), is lowered on
//! sandbox handles only. A module declares at most one memory; the instance
//! owns its bytes, zero-filled at `min_pages` when the module compiles and
//! charged to the instance's memory budget. Generated code never holds the
//! base address: every access is a call to a bounds-checked helper of
//! `jit_sandbox_native.rs` that reads the current length, so a wrong lowering
//! can trap but cannot reach memory outside the instance. An access whose
//! address + offset + width ends past the length traps with code 256 before it
//! reads or writes a byte. There is no `memory.grow` opcode. The host fills
//! and reads a memory through functions the module exports.
//!
//! Named seed gaps and how this file closes them (design §8.3):
//! - MIR has no trap terminator. A trap is lowered to an explicit sequence:
//!   store the trap code into a module-private global cell, return 0. The
//!   caller reads and clears the cell around every call.
//! - MIR integer division faults the process on a zero divisor and wraps
//!   `MIN / -1`. Both are lowered to compare-and-branch-to-trap before
//!   the divide instruction is reached.
//! - Shift counts are masked with `& 31` for `I32` and `& 63` for `I64`.
//! - The backend's switch builder panics on a negative case value, so a JIR
//!   switch with one is lowered to a compare chain instead of a MIR `Switch`.
//! - `rem_s` by -1 is answered with 0 by the lowering itself, so
//!   `MIN % -1` never reaches an x86_64 `idiv` whatever the backend does.
//!
//! Caps bound what reaches `compile_module`, not only the JIR: `max_blocks`
//! charges the MIR blocks lowering will produce and, like
//! `max_instructions`, is a total over the module.
//!
//! Fuel & import allow-list gate (design §8.5 / D06):
//! - Fuelled/allow-listed `rt_jit_sandbox_create` handles compile and execute
//!   JIR modules directly under fuel/deadline/memory/stack/import budgets.
//! - Raw unfuelled `rt_jit_create()` handles remain refused with `E-JIR-060`
//!   unless `SIMPLE_JIT_IR_UNFUELLED=1` is explicitly set in the process.

use std::collections::HashMap;
use std::sync::{LazyLock, Mutex};

use simple_parser::ast::Visibility;

use super::jit_native::{get_jit_instance, lock_jit_instance};
use super::jit_sandbox_native::{self, JirImportTarget};
use crate::codegen::execution_manager::ExecutionManager;
use crate::error::CompileError;
use crate::hir::{BinOp, TypeId};
use crate::mir::{BlockId, CallTarget, LocalKind, MirFunction, MirInst, MirLocal, MirModule, Terminator, VReg};
use crate::value::Value;

// ---------------------------------------------------------------------------
// Wire constants (frozen for `version = 1`)
// ---------------------------------------------------------------------------

pub const JIR_MAGIC: [u8; 4] = *b"SJIR";
pub const JIR_VERSION: u32 = 1;
pub const JIR_HEADER_LEN: usize = 40;

pub const SECTION_TYPES: u32 = 1;
pub const SECTION_IMPORTS: u32 = 2;
pub const SECTION_MEMORIES: u32 = 3;
pub const SECTION_FUNCTIONS: u32 = 4;
pub const SECTION_EVIDENCE: u32 = 5;

pub const TYPE_I32: u8 = 1;
pub const TYPE_I64: u8 = 2;
pub const TYPE_F32: u8 = 3;
pub const TYPE_F64: u8 = 4;
pub const TYPE_BOOL: u8 = 5;
/// Result code of a signature that returns nothing.
pub const TYPE_UNIT: u8 = 9;

pub const OP_CONST_I32: u8 = 0x01;
pub const OP_CONST_I64: u8 = 0x02;
pub const OP_CONST_F32: u8 = 0x03;
pub const OP_CONST_F64: u8 = 0x04;
pub const OP_CONST_BOOL: u8 = 0x05;
pub const OP_COPY: u8 = 0x06;
pub const OP_ADD: u8 = 0x10;
pub const OP_SUB: u8 = 0x11;
pub const OP_MUL: u8 = 0x12;
pub const OP_DIV_S: u8 = 0x13;
pub const OP_DIV_U: u8 = 0x14;
pub const OP_REM_S: u8 = 0x15;
pub const OP_REM_U: u8 = 0x16;
pub const OP_AND: u8 = 0x17;
pub const OP_OR: u8 = 0x18;
pub const OP_XOR: u8 = 0x19;
pub const OP_SHL: u8 = 0x1A;
pub const OP_SHR_S: u8 = 0x1B;
pub const OP_SHR_U: u8 = 0x1C;
pub const OP_ROTL: u8 = 0x1D;
pub const OP_ROTR: u8 = 0x1E;
pub const OP_CLZ: u8 = 0x20;
pub const OP_CTZ: u8 = 0x21;
pub const OP_POPCNT: u8 = 0x22;
pub const OP_EQ: u8 = 0x30;
pub const OP_NE: u8 = 0x31;
pub const OP_LT_S: u8 = 0x32;
pub const OP_LT_U: u8 = 0x33;
pub const OP_LE_S: u8 = 0x34;
pub const OP_LE_U: u8 = 0x35;
pub const OP_GT_S: u8 = 0x36;
pub const OP_GT_U: u8 = 0x37;
pub const OP_GE_S: u8 = 0x38;
pub const OP_GE_U: u8 = 0x39;
pub const OP_I32_WRAP_I64: u8 = 0x40;
pub const OP_I64_EXTEND_I32_S: u8 = 0x41;
pub const OP_I64_EXTEND_I32_U: u8 = 0x42;
pub const OP_FADD: u8 = 0x50;
pub const OP_FSUB: u8 = 0x51;
pub const OP_FMUL: u8 = 0x52;
pub const OP_FDIV: u8 = 0x53;
pub const OP_FEQ: u8 = 0x58;
pub const OP_FNE: u8 = 0x59;
pub const OP_FLT: u8 = 0x5A;
pub const OP_FLE: u8 = 0x5B;
pub const OP_FGT: u8 = 0x5C;
pub const OP_FGE: u8 = 0x5D;
pub const OP_F64_CONVERT_I32_S: u8 = 0x60;
pub const OP_F64_CONVERT_I32_U: u8 = 0x61;
pub const OP_F64_CONVERT_I64_S: u8 = 0x62;
pub const OP_F64_CONVERT_I64_U: u8 = 0x63;
pub const OP_I32_TRUNC_F64_S: u8 = 0x64;
pub const OP_I64_TRUNC_F64_S: u8 = 0x65;
pub const OP_SELECT: u8 = 0x70;
pub const OP_CALL: u8 = 0x78;
pub const OP_HOST_CALL: u8 = 0x79;

// Loads (dst, address i32, offset u32) and stores (address i32, value,
// offset u32), in the order of the WebAssembly opcodes 0x28..=0x3E.
pub const OP_I32_LOAD: u8 = 0x80;
pub const OP_I64_LOAD: u8 = 0x81;
pub const OP_F32_LOAD: u8 = 0x82;
pub const OP_F64_LOAD: u8 = 0x83;
pub const OP_I32_LOAD8_S: u8 = 0x84;
pub const OP_I32_LOAD8_U: u8 = 0x85;
pub const OP_I32_LOAD16_S: u8 = 0x86;
pub const OP_I32_LOAD16_U: u8 = 0x87;
pub const OP_I64_LOAD8_S: u8 = 0x88;
pub const OP_I64_LOAD8_U: u8 = 0x89;
pub const OP_I64_LOAD16_S: u8 = 0x8A;
pub const OP_I64_LOAD16_U: u8 = 0x8B;
pub const OP_I64_LOAD32_S: u8 = 0x8C;
pub const OP_I64_LOAD32_U: u8 = 0x8D;
pub const OP_I32_STORE: u8 = 0x90;
pub const OP_I64_STORE: u8 = 0x91;
pub const OP_F32_STORE: u8 = 0x92;
pub const OP_F64_STORE: u8 = 0x93;
pub const OP_I32_STORE8: u8 = 0x94;
pub const OP_I32_STORE16: u8 = 0x95;
pub const OP_I64_STORE8: u8 = 0x96;
pub const OP_I64_STORE16: u8 = 0x97;
pub const OP_I64_STORE32: u8 = 0x98;
/// dst (i32): the current length in pages.
pub const OP_MEMORY_SIZE: u8 = 0xA0;

/// Bytes of one linear-memory page.
pub const JIR_PAGE_BYTES: usize = 65536;
/// Largest `min_pages` a module may declare (1 GiB, the cap of the
/// WebAssembly interpreter tier).
pub const MAX_MEMORY_PAGES: u32 = 16384;

pub const HOST_EFFECT_ALL: u32 = 0x3F;
pub const MAX_JIR_CALL_ARGS: usize = 6;

pub const TERM_RET: u8 = 0x01;
pub const TERM_JUMP: u8 = 0x02;
pub const TERM_BRANCH: u8 = 0x03;
pub const TERM_SWITCH: u8 = 0x04;
pub const TERM_TRAP: u8 = 0x05;

pub const EVIDENCE_ENTRY_COUNTER: u8 = 0x01;

/// Trap codes written by lowered checks. `trap(code)` terminators carry the
/// producer's own non-zero code. Provisional until the seed sandbox lane
/// defines the shared table (design §8.5).
pub const TRAP_DIV_BY_ZERO: i64 = 1;
pub const TRAP_INT_OVERFLOW: i64 = 2;
/// Outside the sandbox's own status codes (codegen/jit_sandbox.rs, 1..=8), so a
/// call status names one cause.
pub const TRAP_MEMORY_OUT_OF_BOUNDS: i64 = 256;

// Stable error codes. Tests and the Simple twin compare these numbers.
pub const E_TRUNCATED: u16 = 1;
pub const E_MAGIC: u16 = 2;
pub const E_VERSION: u16 = 3;
pub const E_TOTAL_LENGTH: u16 = 4;
pub const E_SECTION_ORDER: u16 = 5;
pub const E_SECTION_LENGTH: u16 = 6;
pub const E_SECTION_MISSING: u16 = 7;
pub const E_TYPE_CODE: u16 = 10;
pub const E_SIGNATURE_INDEX: u16 = 11;
pub const E_LIMIT: u16 = 12;
pub const E_IMPORT_NOT_ALLOWED: u16 = 13;
pub const E_MEMORY: u16 = 14;
pub const E_OPCODE: u16 = 20;
pub const E_REGISTER_INDEX: u16 = 21;
pub const E_OPERAND_TYPE: u16 = 22;
pub const E_UNDEFINED_REGISTER: u16 = 23;
pub const E_BLOCK_INDEX: u16 = 24;
pub const E_TERMINATOR: u16 = 25;
pub const E_RETURN_TYPE: u16 = 26;
pub const E_NO_BLOCKS: u16 = 27;
pub const E_HEADER_FIELD: u16 = 28;
pub const E_EVIDENCE: u16 = 29;
pub const E_IMMEDIATE: u16 = 30;
pub const E_SWITCH_DUPLICATE: u16 = 31;
pub const E_TRAP_CODE: u16 = 32;
pub const E_FUNCTION_INDEX: u16 = 33;
pub const E_IMPORT_INDEX: u16 = 34;
pub const E_MODULE_ID_IN_USE: u16 = 40;
pub const E_LIMITS_BLOB: u16 = 41;
pub const E_CODEGEN: u16 = 50;
/// The extern is disabled while the entry has no fuel.
pub const E_UNFUELLED: u16 = 60;
/// Valid JIR v1 that this seed slice does not lower.
pub const E_NOT_LOWERED: u16 = 900;

// Call status codes of `rt_jit_call_desc` (0 = ok, > 0 = trap code).
pub const CALL_UNKNOWN_FUNCTION: i64 = -1;
pub const CALL_DESCRIPTOR_MISMATCH: i64 = -2;
pub const CALL_ARITY_NOT_SUPPORTED: i64 = -3;
pub const CALL_ARGUMENT_COUNT: i64 = -4;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JirError {
    pub code: u16,
    pub detail: String,
}

impl JirError {
    fn new(code: u16, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }

    pub fn text(&self) -> String {
        format!("E-JIR-{:03}: {}", self.code, self.detail)
    }
}

type JirResult<T> = Result<T, JirError>;

/// Caps a module must stay within. A caller may only lower them.
/// - `max_functions`: functions in the module.
/// - `max_blocks`: MIR blocks lowering produces, summed over the module
///   (see `lowered_block_count`); a single function's JIR blocks too.
/// - `max_instructions`: instructions, switch cases and local registers,
///   summed over the module.
/// - `max_registers`: registers of one function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct JirLimits {
    pub max_functions: u32,
    pub max_blocks: u32,
    pub max_instructions: u32,
    pub max_registers: u32,
}

impl JirLimits {
    pub const HARD: JirLimits = JirLimits {
        max_functions: 1024,
        max_blocks: 4096,
        max_instructions: 65536,
        max_registers: 1024,
    };

    /// `[]` selects the hard caps; otherwise four little-endian `u32`, each no
    /// larger than its hard cap.
    pub fn decode(blob: &[u8]) -> JirResult<JirLimits> {
        if blob.is_empty() {
            return Ok(Self::HARD);
        }
        if blob.len() != 16 {
            return Err(JirError::new(E_LIMITS_BLOB, "limits must be empty or 16 bytes"));
        }
        let word = |i: usize| u32::from_le_bytes([blob[i], blob[i + 1], blob[i + 2], blob[i + 3]]);
        let limits = JirLimits {
            max_functions: word(0),
            max_blocks: word(4),
            max_instructions: word(8),
            max_registers: word(12),
        };
        if limits.max_functions > Self::HARD.max_functions
            || limits.max_blocks > Self::HARD.max_blocks
            || limits.max_instructions > Self::HARD.max_instructions
            || limits.max_registers > Self::HARD.max_registers
        {
            return Err(JirError::new(E_LIMITS_BLOB, "a limit exceeds the seed's hard cap"));
        }
        Ok(limits)
    }
}

// ---------------------------------------------------------------------------
// Decoded form
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JirSignature {
    pub params: Vec<u8>,
    pub result: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JirImport {
    pub op_id: u32,
    pub signature: u32,
    pub effects: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JirInst {
    ConstI32 { dst: u32, value: i32 },
    ConstI64 { dst: u32, value: i64 },
    ConstF32 { dst: u32, bits: u32 },
    ConstF64 { dst: u32, bits: u64 },
    ConstBool { dst: u32, value: bool },
    Copy { dst: u32, src: u32 },
    Unary { op: u8, dst: u32, src: u32 },
    Binary { op: u8, dst: u32, a: u32, b: u32 },
    Compare { op: u8, dst: u32, a: u32, b: u32 },
    Select { dst: u32, cond: u32, then_reg: u32, else_reg: u32 },
    Call { dst: Option<u32>, callee: u32, args: Vec<u32> },
    HostCall { dst: Option<u32>, import_index: u32, args: Vec<u32> },
    MemLoad { op: u8, dst: u32, addr: u32, offset: u32 },
    MemStore { op: u8, addr: u32, value: u32, offset: u32 },
    MemSize { dst: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JirTerminator {
    Ret(Option<u32>),
    Jump(u32),
    Branch {
        cond: u32,
        then_block: u32,
        else_block: u32,
    },
    Switch {
        reg: u32,
        cases: Vec<(i64, u32)>,
        default: u32,
    },
    Trap(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JirBlock {
    pub insts: Vec<JirInst>,
    pub term: JirTerminator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JirFunction {
    pub signature: u32,
    pub param_count: usize,
    /// Parameter registers first, then locals.
    pub reg_types: Vec<u8>,
    pub blocks: Vec<JirBlock>,
    pub entry_counter: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JirModule {
    pub language: u32,
    pub semantic_version: u32,
    pub target_id: u64,
    pub host_abi_id: u64,
    pub signatures: Vec<JirSignature>,
    pub imports: Vec<JirImport>,
    /// `min_pages` of the declared memory.
    pub memory_pages: Option<u32>,
    pub functions: Vec<JirFunction>,
}

// ---------------------------------------------------------------------------
// Decoder
// ---------------------------------------------------------------------------

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }

    fn take(&mut self, n: usize) -> JirResult<&'a [u8]> {
        if n > self.remaining() {
            return Err(JirError::new(E_TRUNCATED, format!("read of {n} byte(s) past the end")));
        }
        let slice = &self.bytes[self.pos..self.pos + n];
        self.pos += n;
        Ok(slice)
    }

    fn u8(&mut self) -> JirResult<u8> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> JirResult<u32> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn u64(&mut self) -> JirResult<u64> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
    }

    fn i64(&mut self) -> JirResult<i64> {
        Ok(self.u64()? as i64)
    }
}

fn is_value_type(code: u8) -> bool {
    (TYPE_I32..=TYPE_BOOL).contains(&code)
}

fn is_lowered_value_type(code: u8) -> bool {
    matches!(code, TYPE_I32 | TYPE_I64 | TYPE_F64 | TYPE_BOOL)
}

fn is_int_unary_opcode(op: u8) -> bool {
    matches!(op, OP_CLZ | OP_CTZ | OP_POPCNT)
}

fn is_int_binary_opcode(op: u8) -> bool {
    matches!(
        op,
        OP_ADD
            | OP_SUB
            | OP_MUL
            | OP_DIV_S
            | OP_DIV_U
            | OP_REM_S
            | OP_REM_U
            | OP_AND
            | OP_OR
            | OP_XOR
            | OP_SHL
            | OP_SHR_S
            | OP_SHR_U
            | OP_ROTL
            | OP_ROTR
    )
}

fn is_float_binary_opcode(op: u8) -> bool {
    matches!(op, OP_FADD | OP_FSUB | OP_FMUL | OP_FDIV)
}

fn is_int_compare_opcode(op: u8) -> bool {
    (OP_EQ..=OP_GE_U).contains(&op)
}

fn is_float_compare_opcode(op: u8) -> bool {
    (OP_FEQ..=OP_FGE).contains(&op)
}

/// Width in bytes and value register type of a load or store opcode.
pub(crate) fn memory_access_shape(op: u8) -> Option<(u64, u8)> {
    Some(match op {
        OP_I32_LOAD | OP_I32_STORE => (4, TYPE_I32),
        OP_I64_LOAD | OP_I64_STORE => (8, TYPE_I64),
        OP_F32_LOAD | OP_F32_STORE => (4, TYPE_F32),
        OP_F64_LOAD | OP_F64_STORE => (8, TYPE_F64),
        OP_I32_LOAD8_S | OP_I32_LOAD8_U | OP_I32_STORE8 => (1, TYPE_I32),
        OP_I32_LOAD16_S | OP_I32_LOAD16_U | OP_I32_STORE16 => (2, TYPE_I32),
        OP_I64_LOAD8_S | OP_I64_LOAD8_U | OP_I64_STORE8 => (1, TYPE_I64),
        OP_I64_LOAD16_S | OP_I64_LOAD16_U | OP_I64_STORE16 => (2, TYPE_I64),
        OP_I64_LOAD32_S | OP_I64_LOAD32_U | OP_I64_STORE32 => (4, TYPE_I64),
        _ => return None,
    })
}

fn is_unary_conversion_opcode(op: u8) -> bool {
    matches!(
        op,
        OP_I32_WRAP_I64
            | OP_I64_EXTEND_I32_S
            | OP_I64_EXTEND_I32_U
            | OP_F64_CONVERT_I32_S
            | OP_F64_CONVERT_I32_U
            | OP_F64_CONVERT_I64_S
            | OP_F64_CONVERT_I64_U
            | OP_I32_TRUNC_F64_S
            | OP_I64_TRUNC_F64_S
    )
}

fn decode_signatures(payload: &[u8], limits: &JirLimits) -> JirResult<Vec<JirSignature>> {
    let mut r = Reader::new(payload);
    let count = r.u32()?;
    let mut signatures = Vec::new();
    for _ in 0..count {
        let param_count = r.u32()?;
        if param_count > limits.max_registers {
            return Err(JirError::new(
                E_LIMIT,
                "signature parameter count exceeds the register cap",
            ));
        }
        let params = r.take(param_count as usize)?.to_vec();
        let result = r.u8()?;
        for &code in &params {
            if !is_value_type(code) {
                return Err(JirError::new(E_TYPE_CODE, format!("parameter type code {code}")));
            }
        }
        if !is_value_type(result) && result != TYPE_UNIT {
            return Err(JirError::new(E_TYPE_CODE, format!("result type code {result}")));
        }
        signatures.push(JirSignature { params, result });
    }
    if r.remaining() != 0 {
        return Err(JirError::new(E_SECTION_LENGTH, "types section has trailing bytes"));
    }
    Ok(signatures)
}

/// Returns decoded imports after checking their shape.
fn decode_imports(payload: &[u8], signature_count: usize) -> JirResult<Vec<JirImport>> {
    let mut r = Reader::new(payload);
    let count = r.u32()?;
    let mut imports = Vec::new();
    for _ in 0..count {
        let op_id = r.u32()?;
        let signature = r.u32()?;
        let effects = r.u32()?;
        if signature as usize >= signature_count {
            return Err(JirError::new(E_SIGNATURE_INDEX, "import signature index out of range"));
        }
        if (effects & !HOST_EFFECT_ALL) != 0 {
            return Err(JirError::new(E_IMMEDIATE, "unknown host import effect bit"));
        }
        imports.push(JirImport {
            op_id,
            signature,
            effects,
        });
    }
    if r.remaining() != 0 {
        return Err(JirError::new(E_SECTION_LENGTH, "imports section has trailing bytes"));
    }
    Ok(imports)
}

/// Returns `min_pages` of the declared memory after checking its shape.
fn decode_memories(payload: &[u8]) -> JirResult<Option<u32>> {
    let mut r = Reader::new(payload);
    let count = r.u32()?;
    if count > 1 {
        return Err(JirError::new(E_MEMORY, "at most one memory"));
    }
    let mut memory = None;
    for _ in 0..count {
        let min_pages = r.u32()?;
        let max_pages = r.u32()?;
        if min_pages > max_pages {
            return Err(JirError::new(E_MEMORY, "memory minimum exceeds its maximum"));
        }
        memory = Some(min_pages);
    }
    if r.remaining() != 0 {
        return Err(JirError::new(E_SECTION_LENGTH, "memories section has trailing bytes"));
    }
    Ok(memory)
}

fn decode_instruction(r: &mut Reader<'_>, max_registers: u32) -> JirResult<JirInst> {
    let op = r.u8()?;
    if op == OP_CONST_I32 {
        let dst = r.u32()?;
        let value = r.u32()? as i32;
        return Ok(JirInst::ConstI32 { dst, value });
    }
    if op == OP_CONST_I64 {
        let dst = r.u32()?;
        let value = r.i64()?;
        return Ok(JirInst::ConstI64 { dst, value });
    }
    if op == OP_CONST_F32 {
        let dst = r.u32()?;
        let bits = r.u32()?;
        return Ok(JirInst::ConstF32 { dst, bits });
    }
    if op == OP_CONST_F64 {
        let dst = r.u32()?;
        let bits = r.u64()?;
        return Ok(JirInst::ConstF64 { dst, bits });
    }
    if op == OP_CONST_BOOL {
        let dst = r.u32()?;
        let raw = r.u8()?;
        if raw > 1 {
            return Err(JirError::new(E_IMMEDIATE, "bool immediate must be 0 or 1"));
        }
        return Ok(JirInst::ConstBool { dst, value: raw == 1 });
    }
    if op == OP_COPY {
        let dst = r.u32()?;
        let src = r.u32()?;
        return Ok(JirInst::Copy { dst, src });
    }
    if is_unary_conversion_opcode(op) || is_int_unary_opcode(op) {
        let dst = r.u32()?;
        let src = r.u32()?;
        return Ok(JirInst::Unary { op, dst, src });
    }
    if is_int_binary_opcode(op) || is_float_binary_opcode(op) {
        let dst = r.u32()?;
        let a = r.u32()?;
        let b = r.u32()?;
        return Ok(JirInst::Binary { op, dst, a, b });
    }
    if is_int_compare_opcode(op) || is_float_compare_opcode(op) {
        let dst = r.u32()?;
        let a = r.u32()?;
        let b = r.u32()?;
        return Ok(JirInst::Compare { op, dst, a, b });
    }
    if op == OP_SELECT {
        let dst = r.u32()?;
        let cond = r.u32()?;
        let then_reg = r.u32()?;
        let else_reg = r.u32()?;
        return Ok(JirInst::Select {
            dst,
            cond,
            then_reg,
            else_reg,
        });
    }
    if op == OP_CALL || op == OP_HOST_CALL {
        let has_dst = r.u8()?;
        let dst = match has_dst {
            0 => None,
            1 => Some(r.u32()?),
            _ => return Err(JirError::new(E_IMMEDIATE, "call dst flag must be 0 or 1")),
        };
        let target = r.u32()?;
        let argc = r.u32()?;
        if argc > max_registers {
            return Err(JirError::new(E_LIMIT, "call argument count exceeds the register cap"));
        }
        let mut args = Vec::with_capacity(argc as usize);
        for _ in 0..argc {
            args.push(r.u32()?);
        }
        return Ok(if op == OP_CALL {
            JirInst::Call {
                dst,
                callee: target,
                args,
            }
        } else {
            JirInst::HostCall {
                dst,
                import_index: target,
                args,
            }
        });
    }
    if memory_access_shape(op).is_some() {
        let first = r.u32()?;
        let second = r.u32()?;
        let offset = r.u32()?;
        return Ok(if op < OP_I32_STORE {
            JirInst::MemLoad {
                op,
                dst: first,
                addr: second,
                offset,
            }
        } else {
            JirInst::MemStore {
                op,
                addr: first,
                value: second,
                offset,
            }
        });
    }
    if op == OP_MEMORY_SIZE {
        return Ok(JirInst::MemSize { dst: r.u32()? });
    }
    Err(JirError::new(E_OPCODE, format!("unknown opcode 0x{op:02X}")))
}

fn decode_terminator(r: &mut Reader<'_>) -> JirResult<JirTerminator> {
    let tag = r.u8()?;
    match tag {
        TERM_RET => {
            let has_value = r.u8()?;
            match has_value {
                0 => Ok(JirTerminator::Ret(None)),
                1 => Ok(JirTerminator::Ret(Some(r.u32()?))),
                _ => Err(JirError::new(E_IMMEDIATE, "ret value flag must be 0 or 1")),
            }
        }
        TERM_JUMP => Ok(JirTerminator::Jump(r.u32()?)),
        TERM_BRANCH => {
            let cond = r.u32()?;
            let then_block = r.u32()?;
            let else_block = r.u32()?;
            Ok(JirTerminator::Branch {
                cond,
                then_block,
                else_block,
            })
        }
        TERM_SWITCH => {
            let reg = r.u32()?;
            let case_count = r.u32()?;
            let mut cases = Vec::new();
            for _ in 0..case_count {
                let value = r.i64()?;
                let block = r.u32()?;
                cases.push((value, block));
            }
            let default = r.u32()?;
            Ok(JirTerminator::Switch { reg, cases, default })
        }
        TERM_TRAP => Ok(JirTerminator::Trap(r.u32()?)),
        _ => Err(JirError::new(
            E_TERMINATOR,
            format!("unknown terminator tag 0x{tag:02X}"),
        )),
    }
}

fn decode_functions(payload: &[u8], signatures: &[JirSignature], limits: &JirLimits) -> JirResult<Vec<JirFunction>> {
    let mut r = Reader::new(payload);
    let count = r.u32()?;
    if count > limits.max_functions {
        return Err(JirError::new(E_LIMIT, "function count exceeds the cap"));
    }
    let mut functions = Vec::new();
    let mut instruction_total: u64 = 0;
    for _ in 0..count {
        let signature = r.u32()?;
        let Some(sig) = signatures.get(signature as usize) else {
            return Err(JirError::new(
                E_SIGNATURE_INDEX,
                "function signature index out of range",
            ));
        };
        let local_count = r.u32()?;
        if local_count > limits.max_registers || sig.params.len() + local_count as usize > limits.max_registers as usize
        {
            return Err(JirError::new(E_LIMIT, "register count exceeds the cap"));
        }
        instruction_total += u64::from(local_count);
        if instruction_total > u64::from(limits.max_instructions) {
            return Err(JirError::new(E_LIMIT, "instruction count exceeds the cap"));
        }
        let locals = r.take(local_count as usize)?;
        for &code in locals {
            if !is_value_type(code) {
                return Err(JirError::new(E_TYPE_CODE, format!("local type code {code}")));
            }
        }
        let mut reg_types = sig.params.clone();
        reg_types.extend_from_slice(locals);

        let block_count = r.u32()?;
        if block_count == 0 {
            return Err(JirError::new(E_NO_BLOCKS, "a function needs at least one block"));
        }
        if block_count > limits.max_blocks {
            return Err(JirError::new(E_LIMIT, "block count exceeds the cap"));
        }
        let mut blocks = Vec::new();
        for _ in 0..block_count {
            let inst_count = r.u32()?;
            instruction_total += u64::from(inst_count);
            if instruction_total > u64::from(limits.max_instructions) {
                return Err(JirError::new(E_LIMIT, "instruction count exceeds the cap"));
            }
            let mut insts = Vec::new();
            for _ in 0..inst_count {
                insts.push(decode_instruction(&mut r, limits.max_registers)?);
            }
            let term = decode_terminator(&mut r)?;
            if let JirTerminator::Switch { cases, .. } = &term {
                instruction_total += cases.len() as u64;
                if instruction_total > u64::from(limits.max_instructions) {
                    return Err(JirError::new(E_LIMIT, "instruction count exceeds the cap"));
                }
            }
            blocks.push(JirBlock { insts, term });
        }
        functions.push(JirFunction {
            signature,
            param_count: sig.params.len(),
            reg_types,
            blocks,
            entry_counter: false,
        });
    }
    if r.remaining() != 0 {
        return Err(JirError::new(E_SECTION_LENGTH, "functions section has trailing bytes"));
    }
    Ok(functions)
}

fn decode_evidence(payload: &[u8], functions: &mut [JirFunction]) -> JirResult<()> {
    let mut r = Reader::new(payload);
    let count = r.u32()?;
    if count as usize != functions.len() {
        return Err(JirError::new(
            E_EVIDENCE,
            "evidence count differs from the function count",
        ));
    }
    for function in functions.iter_mut() {
        let flags = r.u8()?;
        if flags & !EVIDENCE_ENTRY_COUNTER != 0 {
            return Err(JirError::new(E_EVIDENCE, "unknown evidence flag"));
        }
        function.entry_counter = flags & EVIDENCE_ENTRY_COUNTER != 0;
    }
    if r.remaining() != 0 {
        return Err(JirError::new(E_SECTION_LENGTH, "evidence section has trailing bytes"));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Validation
// ---------------------------------------------------------------------------

fn check_register(function: &JirFunction, reg: u32) -> JirResult<u8> {
    function
        .reg_types
        .get(reg as usize)
        .copied()
        .ok_or_else(|| JirError::new(E_REGISTER_INDEX, format!("register {reg} out of range")))
}

fn expect_type(function: &JirFunction, reg: u32, want: u8) -> JirResult<()> {
    let got = check_register(function, reg)?;
    if got != want {
        return Err(JirError::new(
            E_OPERAND_TYPE,
            format!("register {reg} has type {got}, expected {want}"),
        ));
    }
    Ok(())
}

fn check_block(function: &JirFunction, block: u32) -> JirResult<()> {
    if block as usize >= function.blocks.len() {
        return Err(JirError::new(E_BLOCK_INDEX, format!("block {block} out of range")));
    }
    Ok(())
}

fn inst_def(inst: &JirInst) -> Option<u32> {
    match inst {
        JirInst::ConstI32 { dst, .. }
        | JirInst::ConstI64 { dst, .. }
        | JirInst::ConstF32 { dst, .. }
        | JirInst::ConstF64 { dst, .. }
        | JirInst::ConstBool { dst, .. }
        | JirInst::Copy { dst, .. }
        | JirInst::Unary { dst, .. }
        | JirInst::Binary { dst, .. }
        | JirInst::Compare { dst, .. }
        | JirInst::Select { dst, .. }
        | JirInst::MemLoad { dst, .. }
        | JirInst::MemSize { dst } => Some(*dst),
        JirInst::MemStore { .. } => None,
        JirInst::Call { dst, .. } | JirInst::HostCall { dst, .. } => *dst,
    }
}

fn inst_uses(inst: &JirInst) -> Vec<u32> {
    match inst {
        JirInst::ConstI32 { .. }
        | JirInst::ConstI64 { .. }
        | JirInst::ConstF32 { .. }
        | JirInst::ConstF64 { .. }
        | JirInst::ConstBool { .. }
        | JirInst::MemSize { .. } => Vec::new(),
        JirInst::MemLoad { addr, .. } => vec![*addr],
        JirInst::MemStore { addr, value, .. } => vec![*addr, *value],
        JirInst::Copy { src, .. } | JirInst::Unary { src, .. } => vec![*src],
        JirInst::Binary { a, b, .. } | JirInst::Compare { a, b, .. } => vec![*a, *b],
        JirInst::Select {
            cond,
            then_reg,
            else_reg,
            ..
        } => vec![*cond, *then_reg, *else_reg],
        JirInst::Call { args, .. } | JirInst::HostCall { args, .. } => args.clone(),
    }
}

fn terminator_use(term: &JirTerminator) -> Option<u32> {
    match term {
        JirTerminator::Ret(reg) => *reg,
        JirTerminator::Branch { cond, .. } => Some(*cond),
        JirTerminator::Switch { reg, .. } => Some(*reg),
        JirTerminator::Jump(_) | JirTerminator::Trap(_) => None,
    }
}

fn successors(term: &JirTerminator) -> Vec<u32> {
    match term {
        JirTerminator::Jump(target) => vec![*target],
        JirTerminator::Branch {
            then_block, else_block, ..
        } => vec![*then_block, *else_block],
        JirTerminator::Switch { cases, default, .. } => {
            let mut targets: Vec<u32> = cases.iter().map(|(_, block)| *block).collect();
            targets.push(*default);
            targets
        }
        JirTerminator::Ret(_) | JirTerminator::Trap(_) => Vec::new(),
    }
}

fn check_call_shape(
    function: &JirFunction,
    sig: &JirSignature,
    dst: Option<u32>,
    args: &[u32],
) -> JirResult<()> {
    if args.len() != sig.params.len() {
        return Err(JirError::new(
            E_OPERAND_TYPE,
            format!(
                "call passes {} argument(s), signature expects {}",
                args.len(),
                sig.params.len()
            ),
        ));
    }
    for (arg, &param_ty) in args.iter().zip(sig.params.iter()) {
        expect_type(function, *arg, param_ty)?;
    }
    match (dst, sig.result) {
        (None, TYPE_UNIT) => Ok(()),
        (Some(d), res) if res != TYPE_UNIT => expect_type(function, d, res),
        _ => Err(JirError::new(
            E_OPERAND_TYPE,
            "call destination presence does not match callee result type",
        )),
    }
}

/// Index, type and terminator rules for one function.
fn validate_shape(
    function: &JirFunction,
    result: u8,
    signatures: &[JirSignature],
    functions: &[JirFunction],
    imports: &[JirImport],
    has_memory: bool,
) -> JirResult<()> {
    for block in &function.blocks {
        for inst in &block.insts {
            let touches_memory = matches!(
                inst,
                JirInst::MemLoad { .. } | JirInst::MemStore { .. } | JirInst::MemSize { .. }
            );
            if touches_memory && !has_memory {
                return Err(JirError::new(E_MEMORY, "memory instruction in a module without a memory"));
            }
            match inst {
                JirInst::MemLoad { op, dst: value, addr, .. } | JirInst::MemStore { op, addr, value, .. } => {
                    let Some((_, value_type)) = memory_access_shape(*op) else {
                        return Err(JirError::new(E_OPCODE, format!("unknown memory opcode 0x{op:02X}")));
                    };
                    expect_type(function, *addr, TYPE_I32)?;
                    expect_type(function, *value, value_type)?;
                }
                JirInst::MemSize { dst } => expect_type(function, *dst, TYPE_I32)?,
                JirInst::ConstI32 { dst, .. } => expect_type(function, *dst, TYPE_I32)?,
                JirInst::ConstI64 { dst, .. } => expect_type(function, *dst, TYPE_I64)?,
                JirInst::ConstF32 { dst, .. } => expect_type(function, *dst, TYPE_F32)?,
                JirInst::ConstF64 { dst, .. } => expect_type(function, *dst, TYPE_F64)?,
                JirInst::ConstBool { dst, .. } => expect_type(function, *dst, TYPE_BOOL)?,
                JirInst::Copy { dst, src } => {
                    let src_type = check_register(function, *src)?;
                    expect_type(function, *dst, src_type)?;
                }
                JirInst::Unary { op, dst, src } => {
                    if is_int_unary_opcode(*op) {
                        let ty = check_register(function, *src)?;
                        if ty != TYPE_I32 && ty != TYPE_I64 {
                            return Err(JirError::new(
                                E_OPERAND_TYPE,
                                format!("register {src} has type {ty}, expected i32 or i64"),
                            ));
                        }
                        expect_type(function, *dst, ty)?;
                    } else {
                        let (want_src, want_dst) = match *op {
                            OP_I32_WRAP_I64 => (TYPE_I64, TYPE_I32),
                            OP_I64_EXTEND_I32_S | OP_I64_EXTEND_I32_U => (TYPE_I32, TYPE_I64),
                            OP_F64_CONVERT_I32_S | OP_F64_CONVERT_I32_U => (TYPE_I32, TYPE_F64),
                            OP_F64_CONVERT_I64_S | OP_F64_CONVERT_I64_U => (TYPE_I64, TYPE_F64),
                            OP_I32_TRUNC_F64_S => (TYPE_F64, TYPE_I32),
                            OP_I64_TRUNC_F64_S => (TYPE_F64, TYPE_I64),
                            _ => return Err(JirError::new(E_OPCODE, format!("unknown unary opcode 0x{op:02X}"))),
                        };
                        expect_type(function, *src, want_src)?;
                        expect_type(function, *dst, want_dst)?;
                    }
                }
                JirInst::Binary { op, dst, a, b } => {
                    if is_float_binary_opcode(*op) {
                        expect_type(function, *a, TYPE_F64)?;
                        expect_type(function, *b, TYPE_F64)?;
                        expect_type(function, *dst, TYPE_F64)?;
                    } else {
                        let lhs_ty = check_register(function, *a)?;
                        if lhs_ty != TYPE_I32 && lhs_ty != TYPE_I64 {
                            return Err(JirError::new(
                                E_OPERAND_TYPE,
                                format!("register {a} has type {lhs_ty}, expected i32 or i64"),
                            ));
                        }
                        expect_type(function, *b, lhs_ty)?;
                        expect_type(function, *dst, lhs_ty)?;
                    }
                }
                JirInst::Compare { op, dst, a, b } => {
                    if is_float_compare_opcode(*op) {
                        expect_type(function, *a, TYPE_F64)?;
                        expect_type(function, *b, TYPE_F64)?;
                    } else {
                        let lhs_ty = check_register(function, *a)?;
                        if lhs_ty != TYPE_I32 && lhs_ty != TYPE_I64 {
                            return Err(JirError::new(
                                E_OPERAND_TYPE,
                                format!("register {a} has type {lhs_ty}, expected i32 or i64"),
                            ));
                        }
                        expect_type(function, *b, lhs_ty)?;
                    }
                    expect_type(function, *dst, TYPE_BOOL)?;
                }
                JirInst::Select {
                    dst,
                    cond,
                    then_reg,
                    else_reg,
                } => {
                    expect_type(function, *cond, TYPE_BOOL)?;
                    let val_ty = check_register(function, *then_reg)?;
                    expect_type(function, *else_reg, val_ty)?;
                    expect_type(function, *dst, val_ty)?;
                }
                JirInst::Call { dst, callee, args } => {
                    let Some(target_fn) = functions.get(*callee as usize) else {
                        return Err(JirError::new(
                            E_FUNCTION_INDEX,
                            format!("call target function {callee} out of range"),
                        ));
                    };
                    let sig = &signatures[target_fn.signature as usize];
                    check_call_shape(function, sig, *dst, args)?;
                }
                JirInst::HostCall {
                    dst,
                    import_index,
                    args,
                } => {
                    let Some(imp) = imports.get(*import_index as usize) else {
                        return Err(JirError::new(
                            E_IMPORT_INDEX,
                            format!("host_call import {import_index} out of range"),
                        ));
                    };
                    let sig = &signatures[imp.signature as usize];
                    check_call_shape(function, sig, *dst, args)?;
                }
            }
        }
        match &block.term {
            JirTerminator::Ret(None) => {
                if result != TYPE_UNIT {
                    return Err(JirError::new(
                        E_RETURN_TYPE,
                        "ret without a value in a function with a result",
                    ));
                }
            }
            JirTerminator::Ret(Some(reg)) => {
                let got = check_register(function, *reg)?;
                if got != result {
                    return Err(JirError::new(
                        E_RETURN_TYPE,
                        format!("ret of type {got} in a function returning {result}"),
                    ));
                }
            }
            JirTerminator::Jump(target) => check_block(function, *target)?,
            JirTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                expect_type(function, *cond, TYPE_BOOL)?;
                check_block(function, *then_block)?;
                check_block(function, *else_block)?;
            }
            JirTerminator::Switch { reg, cases, default } => {
                let disc_ty = check_register(function, *reg)?;
                if disc_ty != TYPE_I64 && disc_ty != TYPE_I32 {
                    return Err(JirError::new(
                        E_OPERAND_TYPE,
                        format!("register {reg} has type {disc_ty}, expected i32 or i64"),
                    ));
                }
                check_block(function, *default)?;
                let mut seen = std::collections::HashSet::new();
                for (value, target) in cases {
                    if disc_ty == TYPE_I32 && i32::try_from(*value).is_err() {
                        return Err(JirError::new(
                            E_IMMEDIATE,
                            format!("i32 switch case {value} out of i32 range"),
                        ));
                    }
                    check_block(function, *target)?;
                    if !seen.insert(*value) {
                        return Err(JirError::new(
                            E_SWITCH_DUPLICATE,
                            format!("switch case {value} repeated"),
                        ));
                    }
                }
            }
            JirTerminator::Trap(code) => {
                if *code == 0 {
                    return Err(JirError::new(E_TRAP_CODE, "trap code 0 is reserved for no trap"));
                }
            }
        }
    }
    Ok(())
}

/// Definitely-assigned register set, one bit per register.
#[derive(Clone, PartialEq, Eq)]
struct RegSet(Vec<u64>);

impl RegSet {
    fn empty(reg_count: usize) -> Self {
        RegSet(vec![0; reg_count.div_ceil(64)])
    }

    fn insert(&mut self, reg: u32) {
        self.0[reg as usize / 64] |= 1u64 << (reg % 64);
    }

    fn contains(&self, reg: u32) -> bool {
        self.0[reg as usize / 64] & (1u64 << (reg % 64)) != 0
    }

    /// Keep only what `other` also has. Returns whether anything was dropped.
    fn intersect(&mut self, other: &RegSet) -> bool {
        let mut changed = false;
        for (word, incoming) in self.0.iter_mut().zip(other.0.iter()) {
            let kept = *word & *incoming;
            changed |= kept != *word;
            *word = kept;
        }
        changed
    }
}

/// Every register is defined before use on every path from the entry block.
/// Forward dataflow over definitely-assigned sets; parameters start defined.
/// A block that the entry cannot reach is not checked here: it can still fail
/// the index and type rules, and it is never entered.
fn validate_definite_assignment(function: &JirFunction) -> JirResult<()> {
    let reg_count = function.reg_types.len();
    let mut entry_in = RegSet::empty(reg_count);
    for reg in 0..function.param_count {
        entry_in.insert(reg as u32);
    }
    let mut block_in: Vec<Option<RegSet>> = vec![None; function.blocks.len()];
    block_in[0] = Some(entry_in);
    let mut worklist = vec![0usize];
    while let Some(index) = worklist.pop() {
        let Some(mut state) = block_in[index].clone() else {
            continue;
        };
        for inst in &function.blocks[index].insts {
            if let Some(dst) = inst_def(inst) {
                state.insert(dst);
            }
        }
        for target in successors(&function.blocks[index].term) {
            let target = target as usize;
            match &mut block_in[target] {
                None => {
                    block_in[target] = Some(state.clone());
                    worklist.push(target);
                }
                Some(existing) => {
                    if existing.intersect(&state) {
                        worklist.push(target);
                    }
                }
            }
        }
    }
    let undefined = |reg: u32| {
        JirError::new(
            E_UNDEFINED_REGISTER,
            format!("register {reg} read before it is defined"),
        )
    };
    for (index, block) in function.blocks.iter().enumerate() {
        let Some(mut state) = block_in[index].clone() else {
            continue;
        };
        for inst in &block.insts {
            for reg in inst_uses(inst) {
                if !state.contains(reg) {
                    return Err(undefined(reg));
                }
            }
            if let Some(dst) = inst_def(inst) {
                state.insert(dst);
            }
        }
        if let Some(reg) = terminator_use(&block.term) {
            if !state.contains(reg) {
                return Err(undefined(reg));
            }
        }
    }
    Ok(())
}

/// The backend's switch builder indexes its table with the case value as an
/// unsigned number and panics on a negative one.
fn switch_needs_chain(cases: &[(i64, u32)]) -> bool {
    cases.iter().any(|(value, _)| *value < 0)
}

/// MIR blocks `lower_function` produces for `function`: the prologue, one per
/// JIR block, the split blocks of each checked division, select diamond,
/// post-call trap check, compare-chain switch, unwind block, and one trap
/// block per distinct trap code.
pub fn lowered_block_count(function: &JirFunction) -> u64 {
    let mut count = 1 + function.blocks.len() as u64;
    let mut trap_codes = std::collections::HashSet::new();
    let mut has_call = false;
    for block in &function.blocks {
        for inst in &block.insts {
            match inst {
                JirInst::Binary { op, .. } => match *op {
                    OP_DIV_S => {
                        count += 3;
                        trap_codes.insert(TRAP_DIV_BY_ZERO);
                        trap_codes.insert(TRAP_INT_OVERFLOW);
                    }
                    OP_REM_S => {
                        // Zero check, then the -1 split: zero, remainder, join.
                        count += 4;
                        trap_codes.insert(TRAP_DIV_BY_ZERO);
                    }
                    OP_DIV_U | OP_REM_U => {
                        count += 1;
                        trap_codes.insert(TRAP_DIV_BY_ZERO);
                    }
                    _ => {}
                },
                JirInst::Select { .. } => {
                    count += 3;
                }
                JirInst::Call { .. }
                | JirInst::HostCall { .. }
                | JirInst::MemLoad { .. }
                | JirInst::MemStore { .. } => {
                    count += 1;
                    has_call = true;
                }
                _ => {}
            }
        }
        match &block.term {
            JirTerminator::Switch { cases, .. } if switch_needs_chain(cases) => count += cases.len() as u64 - 1,
            JirTerminator::Trap(code) => {
                trap_codes.insert(i64::from(*code));
            }
            _ => {}
        }
    }
    if has_call {
        count += 1;
    }
    count + trap_codes.len() as u64
}

/// Types and signatures of a structurally valid module that this slice lowers.
fn validate_lowerable(module: &JirModule) -> JirResult<()> {
    for function in &module.functions {
        let sig = &module.signatures[function.signature as usize];
        if sig.params.iter().any(|&code| !is_lowered_value_type(code))
            || (!is_lowered_value_type(sig.result) && sig.result != TYPE_UNIT)
        {
            return Err(JirError::new(
                E_NOT_LOWERED,
                "this seed lowers i32, i64, f64, and bool parameters and i32, i64, f64, bool, or unit results",
            ));
        }
        if function
            .reg_types
            .iter()
            .any(|&code| code != TYPE_F32 && !is_lowered_value_type(code))
        {
            return Err(JirError::new(
                E_NOT_LOWERED,
                "this seed lowers i32, i64, f32, f64, and bool registers only",
            ));
        }
        for block in &function.blocks {
            for inst in &block.insts {
                if let JirInst::HostCall { args, .. } = inst {
                    if args.len() > MAX_JIR_CALL_ARGS {
                        return Err(JirError::new(
                            E_NOT_LOWERED,
                            format!("host_call supports at most {MAX_JIR_CALL_ARGS} arguments"),
                        ));
                    }
                }
                if let JirInst::MemLoad { op: OP_F32_LOAD, .. } | JirInst::MemStore { op: OP_F32_STORE, .. } = inst {
                    return Err(JirError::new(E_NOT_LOWERED, "f32 loads and stores are not lowered"));
                }
            }
        }
    }
    Ok(())
}

/// Decode and validate a JIR v1 container, allowing imports and a linear
/// memory only when `allow_imports` is true (fuelled sandbox handles).
pub(crate) fn decode_and_validate_with_imports(
    bytes: &[u8],
    limits: &JirLimits,
    allow_imports: bool,
) -> JirResult<JirModule> {
    let mut r = Reader::new(bytes);
    if r.take(4)? != JIR_MAGIC {
        return Err(JirError::new(E_MAGIC, "missing SJIR magic"));
    }
    let version = r.u32()?;
    if version != JIR_VERSION {
        return Err(JirError::new(E_VERSION, format!("unsupported version {version}")));
    }
    let language = r.u32()?;
    let semantic_version = r.u32()?;
    let target_id = r.u64()?;
    let host_abi_id = r.u64()?;
    let section_count = r.u32()?;
    let total_length = r.u32()?;
    if !(1..=4).contains(&language) {
        return Err(JirError::new(E_HEADER_FIELD, format!("unknown language {language}")));
    }
    if total_length as usize != bytes.len() {
        return Err(JirError::new(
            E_TOTAL_LENGTH,
            "header total length differs from the container",
        ));
    }

    let mut sections: HashMap<u32, &[u8]> = HashMap::new();
    let mut last_id = 0u32;
    for _ in 0..section_count {
        let id = r.u32()?;
        let length = r.u32()?;
        if !(SECTION_TYPES..=SECTION_EVIDENCE).contains(&id) || id <= last_id {
            return Err(JirError::new(
                E_SECTION_ORDER,
                format!("section id {id} is unknown, repeated or out of order"),
            ));
        }
        last_id = id;
        sections.insert(id, r.take(length as usize)?);
    }
    if r.remaining() != 0 {
        return Err(JirError::new(E_SECTION_LENGTH, "bytes after the last section"));
    }

    let Some(types_payload) = sections.get(&SECTION_TYPES) else {
        return Err(JirError::new(E_SECTION_MISSING, "types section missing"));
    };
    let Some(functions_payload) = sections.get(&SECTION_FUNCTIONS) else {
        return Err(JirError::new(E_SECTION_MISSING, "functions section missing"));
    };
    let signatures = decode_signatures(types_payload, limits)?;
    let imports = match sections.get(&SECTION_IMPORTS) {
        Some(payload) => decode_imports(payload, signatures.len())?,
        None => Vec::new(),
    };
    let memory_pages = match sections.get(&SECTION_MEMORIES) {
        Some(payload) => decode_memories(payload)?,
        None => None,
    };
    let mut functions = decode_functions(functions_payload, &signatures, limits)?;
    if let Some(payload) = sections.get(&SECTION_EVIDENCE) {
        decode_evidence(payload, &mut functions)?;
    }

    for function in &functions {
        let result = signatures[function.signature as usize].result;
        validate_shape(function, result, &signatures, &functions, &imports, memory_pages.is_some())?;
        validate_definite_assignment(function)?;
    }
    let lowered_blocks: u64 = functions.iter().map(lowered_block_count).sum();
    if lowered_blocks > u64::from(limits.max_blocks) {
        return Err(JirError::new(
            E_LIMIT,
            format!("{lowered_blocks} lowered block(s) exceed the cap"),
        ));
    }
    if !allow_imports && !imports.is_empty() {
        return Err(JirError::new(
            E_IMPORT_NOT_ALLOWED,
            "the handle has no import allow-list; every import is refused",
        ));
    }
    if let Some(pages) = memory_pages {
        if !allow_imports {
            return Err(JirError::new(E_NOT_LOWERED, "linear memory needs a sandbox handle"));
        }
        if pages > MAX_MEMORY_PAGES {
            return Err(JirError::new(
                E_LIMIT,
                format!("{pages} memory page(s) exceed the cap of {MAX_MEMORY_PAGES}"),
            ));
        }
    }
    let module = JirModule {
        language,
        semantic_version,
        target_id,
        host_abi_id,
        signatures,
        imports,
        memory_pages,
        functions,
    };
    validate_lowerable(&module)?;
    Ok(module)
}

/// Decode and validate a JIR v1 container with an empty allow-list. Nothing is compiled here.
pub fn decode_and_validate(bytes: &[u8], limits: &JirLimits) -> JirResult<JirModule> {
    decode_and_validate_with_imports(bytes, limits, false)
}

// ---------------------------------------------------------------------------
// Lowering to MIR
// ---------------------------------------------------------------------------

fn mir_type(code: u8) -> TypeId {
    match code {
        TYPE_I32 => TypeId::I32,
        TYPE_F32 => TypeId::F32,
        TYPE_F64 => TypeId::F64,
        TYPE_BOOL => TypeId::BOOL,
        _ => TypeId::I64,
    }
}

struct FunctionLowering<'a> {
    func: MirFunction,
    current: BlockId,
    reg_types: &'a [u8],
    trap_global: &'a str,
    trap_blocks: HashMap<i64, BlockId>,
    unwind_block: Option<BlockId>,
    serial: u64,
    resolved_imports: &'a [JirImportTarget],
    imports: &'a [JirImport],
    signatures: &'a [JirSignature],
}

impl FunctionLowering<'_> {
    /// The block being filled. `MirFunction::new_block` hands out ids in push
    /// order starting after the entry block, so an id is its index;
    /// `block_mut` would search the whole block list on every instruction.
    fn current_block(&mut self) -> &mut crate::mir::MirBlock {
        let index = self.current.0 as usize;
        debug_assert_eq!(self.func.blocks[index].id, self.current);
        &mut self.func.blocks[index]
    }

    fn emit(&mut self, inst: MirInst) {
        self.current_block().instructions.push(inst);
    }

    fn terminate(&mut self, terminator: Terminator) {
        self.current_block().terminator = terminator;
    }

    /// Compare chain for a switch the backend's jump-table path cannot take.
    fn lower_switch_chain(&mut self, reg: u32, cases: &[(i64, BlockId)], default: BlockId) {
        for (index, (value, target)) in cases.iter().enumerate() {
            let discriminant = self.load(reg);
            let constant = self.const_int(*value);
            let cond = self.binop(BinOp::Eq, discriminant, constant);
            let next = if index + 1 == cases.len() {
                default
            } else {
                self.func.new_block()
            };
            self.terminate(Terminator::Branch {
                cond,
                then_block: *target,
                else_block: next,
            });
            self.current = next;
        }
    }

    fn const_int(&mut self, value: i64) -> VReg {
        let dest = self.func.new_vreg();
        self.emit(MirInst::ConstInt { dest, value });
        dest
    }

    fn const_float(&mut self, value: f64) -> VReg {
        let dest = self.func.new_vreg();
        self.emit(MirInst::ConstFloat { dest, value });
        dest
    }

    /// Read a register. Registers live in MIR locals, so a value never has to
    /// cross a MIR block boundary in a virtual register.
    fn load_as(&mut self, reg: u32, ty: TypeId) -> VReg {
        let addr = self.func.new_vreg();
        self.emit(MirInst::LocalAddr {
            dest: addr,
            local_index: reg as usize,
        });
        let dest = self.func.new_vreg();
        self.emit(MirInst::Load { dest, addr, ty });
        dest
    }

    fn load(&mut self, reg: u32) -> VReg {
        self.load_as(reg, mir_type(self.reg_types[reg as usize]))
    }

    fn store(&mut self, reg: u32, value: VReg) {
        let addr = self.func.new_vreg();
        self.emit(MirInst::LocalAddr {
            dest: addr,
            local_index: reg as usize,
        });
        let ty = mir_type(self.reg_types[reg as usize]);
        self.emit(MirInst::Store { addr, value, ty });
    }

    fn binop(&mut self, op: BinOp, left: VReg, right: VReg) -> VReg {
        let dest = self.func.new_vreg();
        self.emit(MirInst::BinOp { dest, op, left, right });
        dest
    }

    fn cast(&mut self, source: VReg, from_ty: TypeId, to_ty: TypeId) -> VReg {
        let dest = self.func.new_vreg();
        self.emit(MirInst::Cast {
            dest,
            source,
            from_ty,
            to_ty,
        });
        dest
    }

    /// Block that records `code` in the module's trap cell and returns 0.
    fn trap_block(&mut self, code: i64) -> BlockId {
        if let Some(block) = self.trap_blocks.get(&code) {
            return *block;
        }
        let block = self.func.new_block();
        let saved = self.current;
        self.current = block;
        let value = self.const_int(code);
        self.emit(MirInst::GlobalStore {
            global_name: self.trap_global.to_string(),
            value,
            ty: TypeId::I64,
        });
        let zero = self.const_int(0);
        self.terminate(Terminator::Return(Some(zero)));
        self.current = saved;
        self.trap_blocks.insert(code, block);
        block
    }

    /// Block that propagates an already-recorded callee trap without overwriting `trap_global`.
    fn unwind_block(&mut self) -> BlockId {
        if let Some(block) = self.unwind_block {
            return block;
        }
        let block = self.func.new_block();
        let saved = self.current;
        self.current = block;
        let zero = self.const_int(0);
        self.terminate(Terminator::Return(Some(zero)));
        self.current = saved;
        self.unwind_block = Some(block);
        block
    }

    /// Load a register and explicitly widen narrow `i32` operands to 64 bits
    /// before `BinOp::Div`/`BinOp::Mod`/`BinOp::Eq` so `compile_binop`'s
    /// `coerce_binop_operands` never zero-extends a signed `i32`.
    fn load_widened_int(&mut self, reg: u32, ty: TypeId) -> VReg {
        let val = self.load_as(reg, ty);
        match ty {
            TypeId::I32 => self.cast(val, TypeId::I32, TypeId::I64),
            TypeId::U32 => self.cast(val, TypeId::U32, TypeId::U64),
            _ => val,
        }
    }

    /// Branch to the trap block for `code` when `reg == value`; lowering
    /// continues in the fall-through block.
    fn trap_if_equal(&mut self, reg: u32, value: i64, code: i64) {
        let ty = mir_type(self.reg_types[reg as usize]);
        let operand = self.load_widened_int(reg, ty);
        let constant = self.const_int(value);
        let cond = self.binop(BinOp::Eq, operand, constant);
        let trap = self.trap_block(code);
        let next = self.func.new_block();
        self.terminate(Terminator::Branch {
            cond,
            then_block: trap,
            else_block: next,
        });
        self.current = next;
    }

    fn load_unsigned_u64(&mut self, reg: u32) -> VReg {
        if self.reg_types[reg as usize] == TYPE_I32 {
            let val = self.load_as(reg, TypeId::U32);
            self.cast(val, TypeId::U32, TypeId::U64)
        } else {
            self.load_as(reg, TypeId::U64)
        }
    }

    /// Branchless 64-bit SWAR popcount; `x` must have `TypeId::U64` in MIR `vreg_types`
    /// so every `BinOp::ShiftRight` emits `ushr`.
    fn emit_popcnt_u64(&mut self, x: VReg) -> VReg {
        let m1 = self.const_int(0x5555_5555_5555_5555u64 as i64);
        let m2 = self.const_int(0x3333_3333_3333_3333u64 as i64);
        let m4 = self.const_int(0x0F0F_0F0F_0F0F_0F0Fu64 as i64);
        let h01 = self.const_int(0x0101_0101_0101_0101u64 as i64);
        let one = self.const_int(1);
        let two = self.const_int(2);
        let four = self.const_int(4);
        let shift56 = self.const_int(56);

        let s1 = self.binop(BinOp::ShiftRight, x, one);
        let s1_m = self.binop(BinOp::BitAnd, s1, m1);
        let x1 = self.binop(BinOp::Sub, x, s1_m);

        let x1_lo = self.binop(BinOp::BitAnd, x1, m2);
        let x1_hi = self.binop(BinOp::ShiftRight, x1, two);
        let x1_hi_m = self.binop(BinOp::BitAnd, x1_hi, m2);
        let x2 = self.binop(BinOp::Add, x1_lo, x1_hi_m);

        let x2_hi = self.binop(BinOp::ShiftRight, x2, four);
        let x2_sum = self.binop(BinOp::Add, x2, x2_hi);
        let x3 = self.binop(BinOp::BitAnd, x2_sum, m4);

        let prod = self.binop(BinOp::Mul, x3, h01);
        self.binop(BinOp::ShiftRight, prod, shift56)
    }

    fn lower_unary(&mut self, op: u8, dst: u32, src: u32) {
        if is_int_unary_opcode(op) {
            let is_i32 = self.reg_types[src as usize] == TYPE_I32;
            let x = self.load_unsigned_u64(src);
            let out_u64 = match op {
                OP_POPCNT => self.emit_popcnt_u64(x),
                OP_CLZ => {
                    let mut smeared = x;
                    for shift in [1i64, 2, 4, 8, 16] {
                        let s = self.const_int(shift);
                        let shifted = self.binop(BinOp::ShiftRight, smeared, s);
                        smeared = self.binop(BinOp::BitOr, smeared, shifted);
                    }
                    if !is_i32 {
                        let s = self.const_int(32);
                        let shifted = self.binop(BinOp::ShiftRight, smeared, s);
                        smeared = self.binop(BinOp::BitOr, smeared, shifted);
                    }
                    let ones = self.emit_popcnt_u64(smeared);
                    let width = self.const_int(if is_i32 { 32 } else { 64 });
                    self.binop(BinOp::Sub, width, ones)
                }
                OP_CTZ => {
                    let zero = self.const_int(0);
                    let neg_x = self.binop(BinOp::Sub, zero, x);
                    let lowest = self.binop(BinOp::BitAnd, x, neg_x);
                    let one = self.const_int(1);
                    let mut mask = self.binop(BinOp::Sub, lowest, one);
                    if is_i32 {
                        let low32 = self.const_int(0xFFFF_FFFFi64);
                        mask = self.binop(BinOp::BitAnd, mask, low32);
                    }
                    self.emit_popcnt_u64(mask)
                }
                _ => unreachable!("validated int unary opcode 0x{op:02X}"),
            };
            let out = if is_i32 {
                self.cast(out_u64, TypeId::U64, TypeId::I32)
            } else {
                out_u64
            };
            self.store(dst, out);
            return;
        }
        let out = match op {
            OP_I32_WRAP_I64 => {
                let val = self.load_as(src, TypeId::I64);
                self.cast(val, TypeId::I64, TypeId::I32)
            }
            OP_I64_EXTEND_I32_S => self.load_as(src, TypeId::I32),
            OP_I64_EXTEND_I32_U => self.load_as(src, TypeId::U32),
            OP_F64_CONVERT_I32_S => {
                let val = self.load_as(src, TypeId::I32);
                self.cast(val, TypeId::I32, TypeId::F64)
            }
            OP_F64_CONVERT_I32_U => {
                let val = self.load_as(src, TypeId::U32);
                self.cast(val, TypeId::U32, TypeId::F64)
            }
            OP_F64_CONVERT_I64_S => {
                let val = self.load_as(src, TypeId::I64);
                self.cast(val, TypeId::I64, TypeId::F64)
            }
            OP_F64_CONVERT_I64_U => {
                let val = self.load_as(src, TypeId::U64);
                self.cast(val, TypeId::U64, TypeId::F64)
            }
            OP_I32_TRUNC_F64_S => {
                let val = self.load_as(src, TypeId::F64);
                self.cast(val, TypeId::F64, TypeId::I32)
            }
            OP_I64_TRUNC_F64_S => {
                let val = self.load_as(src, TypeId::F64);
                self.cast(val, TypeId::F64, TypeId::I64)
            }
            _ => unreachable!("validated unary opcode 0x{op:02X}"),
        };
        self.store(dst, out);
    }

    fn lower_binary(&mut self, op: u8, dst: u32, a: u32, b: u32) {
        if is_float_binary_opcode(op) {
            let left = self.load_as(a, TypeId::F64);
            let right = self.load_as(b, TypeId::F64);
            let mir_op = match op {
                OP_FADD => BinOp::Add,
                OP_FSUB => BinOp::Sub,
                OP_FMUL => BinOp::Mul,
                _ => BinOp::Div,
            };
            let result = self.binop(mir_op, left, right);
            self.store(dst, result);
            return;
        }
        if matches!(op, OP_ROTL | OP_ROTR) {
            let is_i32 = self.reg_types[a as usize] == TYPE_I32;
            let x = self.load_unsigned_u64(a);
            let b_u64 = self.load_unsigned_u64(b);
            let mask = self.const_int(if is_i32 { 31 } else { 63 });
            let k = self.binop(BinOp::BitAnd, b_u64, mask);
            let width = self.const_int(if is_i32 { 32 } else { 64 });
            let w_minus_k = self.binop(BinOp::Sub, width, k);
            let rk = self.binop(BinOp::BitAnd, w_minus_k, mask);
            let combined = if op == OP_ROTL {
                let lo = self.binop(BinOp::ShiftLeft, x, k);
                let hi = self.binop(BinOp::ShiftRight, x, rk);
                self.binop(BinOp::BitOr, lo, hi)
            } else {
                let lo = self.binop(BinOp::ShiftRight, x, k);
                let hi = self.binop(BinOp::ShiftLeft, x, rk);
                self.binop(BinOp::BitOr, lo, hi)
            };
            let result = if is_i32 {
                self.cast(combined, TypeId::U64, TypeId::I32)
            } else {
                combined
            };
            self.store(dst, result);
            return;
        }
        let is_i32 = self.reg_types[a as usize] == TYPE_I32;
        let unsigned = matches!(op, OP_DIV_U | OP_REM_U | OP_SHR_U);
        let operand_type = match (is_i32, unsigned) {
            (true, true) => TypeId::U32,
            (true, false) => TypeId::I32,
            (false, true) => TypeId::U64,
            (false, false) => TypeId::I64,
        };
        if matches!(op, OP_DIV_S | OP_DIV_U | OP_REM_S | OP_REM_U) {
            self.trap_if_equal(b, 0, TRAP_DIV_BY_ZERO);
        }
        if op == OP_DIV_S {
            // MIN / -1 has no signed quotient: trap instead of wrapping.
            let divisor = self.load_widened_int(b, operand_type);
            let minus_one = self.const_int(-1);
            let is_minus_one = self.binop(BinOp::Eq, divisor, minus_one);
            let check_min = self.func.new_block();
            let divide = self.func.new_block();
            self.terminate(Terminator::Branch {
                cond: is_minus_one,
                then_block: check_min,
                else_block: divide,
            });
            self.current = check_min;
            let dividend = self.load_widened_int(a, operand_type);
            let min = self.const_int(if is_i32 { i64::from(i32::MIN) } else { i64::MIN });
            let is_min = self.binop(BinOp::Eq, dividend, min);
            let trap = self.trap_block(TRAP_INT_OVERFLOW);
            self.terminate(Terminator::Branch {
                cond: is_min,
                then_block: trap,
                else_block: divide,
            });
            self.current = divide;
        }
        if op == OP_REM_S {
            // x % -1 is 0 for every x, and MIN % -1 faults a raw x86_64
            // `idiv`: answer it here rather than rely on the backend's select.
            let divisor = self.load_widened_int(b, operand_type);
            let minus_one = self.const_int(-1);
            let is_minus_one = self.binop(BinOp::Eq, divisor, minus_one);
            let zero_block = self.func.new_block();
            let remainder = self.func.new_block();
            let join = self.func.new_block();
            self.terminate(Terminator::Branch {
                cond: is_minus_one,
                then_block: zero_block,
                else_block: remainder,
            });
            self.current = zero_block;
            let zero = self.const_int(0);
            self.store(dst, zero);
            self.terminate(Terminator::Jump(join));
            self.current = remainder;
            let left = self.load_widened_int(a, operand_type);
            let right = self.load_widened_int(b, operand_type);
            let result = self.binop(BinOp::Mod, left, right);
            self.store(dst, result);
            self.terminate(Terminator::Jump(join));
            self.current = join;
            return;
        }
        let div_or_rem = matches!(op, OP_DIV_S | OP_DIV_U | OP_REM_S | OP_REM_U);
        let left = if div_or_rem {
            self.load_widened_int(a, operand_type)
        } else {
            self.load_as(a, operand_type)
        };
        let mut right = if div_or_rem {
            self.load_widened_int(b, operand_type)
        } else {
            self.load_as(b, operand_type)
        };
        if matches!(op, OP_SHL | OP_SHR_S | OP_SHR_U) {
            let mask = self.const_int(if is_i32 { 31 } else { 63 });
            right = self.binop(BinOp::BitAnd, right, mask);
        }
        let mir_op = match op {
            OP_ADD => BinOp::Add,
            OP_SUB => BinOp::Sub,
            OP_MUL => BinOp::Mul,
            OP_DIV_S | OP_DIV_U => BinOp::Div,
            OP_REM_S | OP_REM_U => BinOp::Mod,
            OP_AND => BinOp::BitAnd,
            OP_OR => BinOp::BitOr,
            OP_XOR => BinOp::BitXor,
            OP_SHL => BinOp::ShiftLeft,
            _ => BinOp::ShiftRight,
        };
        let result = self.binop(mir_op, left, right);
        self.store(dst, result);
    }

    fn lower_compare(&mut self, op: u8, dst: u32, a: u32, b: u32) {
        if is_float_compare_opcode(op) {
            let left = self.load_as(a, TypeId::F64);
            let right = self.load_as(b, TypeId::F64);
            let mir_op = match op {
                OP_FEQ => BinOp::Eq,
                OP_FNE => BinOp::NotEq,
                OP_FLT => BinOp::Lt,
                OP_FLE => BinOp::LtEq,
                OP_FGT => BinOp::Gt,
                _ => BinOp::GtEq,
            };
            let result = self.binop(mir_op, left, right);
            self.store(dst, result);
            return;
        }
        if matches!(op, OP_ROTL | OP_ROTR) {
            let is_i32 = self.reg_types[a as usize] == TYPE_I32;
            let x = self.load_unsigned_u64(a);
            let b_u64 = self.load_unsigned_u64(b);
            let mask = self.const_int(if is_i32 { 31 } else { 63 });
            let k = self.binop(BinOp::BitAnd, b_u64, mask);
            let width = self.const_int(if is_i32 { 32 } else { 64 });
            let w_minus_k = self.binop(BinOp::Sub, width, k);
            let rk = self.binop(BinOp::BitAnd, w_minus_k, mask);
            let combined = if op == OP_ROTL {
                let lo = self.binop(BinOp::ShiftLeft, x, k);
                let hi = self.binop(BinOp::ShiftRight, x, rk);
                self.binop(BinOp::BitOr, lo, hi)
            } else {
                let lo = self.binop(BinOp::ShiftRight, x, k);
                let hi = self.binop(BinOp::ShiftLeft, x, rk);
                self.binop(BinOp::BitOr, lo, hi)
            };
            let result = if is_i32 {
                self.cast(combined, TypeId::U64, TypeId::I32)
            } else {
                combined
            };
            self.store(dst, result);
            return;
        }
        let is_i32 = self.reg_types[a as usize] == TYPE_I32;
        let unsigned = matches!(op, OP_LT_U | OP_LE_U | OP_GT_U | OP_GE_U);
        let operand_type = match (is_i32, unsigned) {
            (true, true) => TypeId::U32,
            (true, false) => TypeId::I32,
            (false, true) => TypeId::U64,
            (false, false) => TypeId::I64,
        };
        let left = self.load_as(a, operand_type);
        let right = self.load_as(b, operand_type);
        let mir_op = match op {
            OP_EQ => BinOp::Eq,
            OP_NE => BinOp::NotEq,
            OP_LT_S | OP_LT_U => BinOp::Lt,
            OP_LE_S | OP_LE_U => BinOp::LtEq,
            OP_GT_S | OP_GT_U => BinOp::Gt,
            _ => BinOp::GtEq,
        };
        let result = self.binop(mir_op, left, right);
        self.store(dst, result);
    }

    fn lower_select(&mut self, dst: u32, cond: u32, then_reg: u32, else_reg: u32) {
        let cond_v = self.load_as(cond, TypeId::BOOL);
        let then_block = self.func.new_block();
        let else_block = self.func.new_block();
        let join_block = self.func.new_block();
        self.terminate(Terminator::Branch {
            cond: cond_v,
            then_block,
            else_block,
        });
        self.current = then_block;
        let tv = self.load(then_reg);
        self.store(dst, tv);
        self.terminate(Terminator::Jump(join_block));
        self.current = else_block;
        let ev = self.load(else_reg);
        self.store(dst, ev);
        self.terminate(Terminator::Jump(join_block));
        self.current = join_block;
    }

    fn check_post_call_trap(&mut self) {
        let trap_val = self.func.new_vreg();
        self.emit(MirInst::GlobalLoad {
            dest: trap_val,
            global_name: self.trap_global.to_string(),
            ty: TypeId::I64,
        });
        let zero = self.const_int(0);
        let trapped = self.binop(BinOp::NotEq, trap_val, zero);
        let unwind = self.unwind_block();
        let cont = self.func.new_block();
        self.terminate(Terminator::Branch {
            cond: trapped,
            then_block: unwind,
            else_block: cont,
        });
        self.current = cont;
    }

    fn lower_call(&mut self, dst: Option<u32>, callee: u32, args: &[u32]) {
        let arg_vregs: Vec<VReg> = args.iter().map(|r| self.load(*r)).collect();
        let call_dest = dst.map(|_| self.func.new_vreg());
        self.emit(MirInst::Call {
            dest: call_dest,
            target: CallTarget::from_name(&function_symbol(self.serial, callee as usize)),
            args: arg_vregs,
        });
        if let (Some(d), Some(v)) = (dst, call_dest) {
            self.store(d, v);
        }
        self.check_post_call_trap();
    }

    /// Call a memory helper. The first argument names this module's memory;
    /// every argument and the result is one 64-bit word.
    fn call_memory_helper(&mut self, helper: &str, args: Vec<VReg>) -> VReg {
        let mut words = vec![self.const_int(self.serial as i64)];
        words.extend(args);
        let dest = self.func.new_vreg();
        self.emit(MirInst::Call {
            dest: Some(dest),
            target: CallTarget::from_name(helper),
            args: words,
        });
        dest
    }

    /// Leave through the unwind block when a helper answered a trap code. No
    /// trap is pending here, so storing its 0 keeps the cell clear.
    fn trap_on_code(&mut self, code: VReg) {
        self.emit(MirInst::GlobalStore {
            global_name: self.trap_global.to_string(),
            value: code,
            ty: TypeId::I64,
        });
        self.check_post_call_trap();
    }

    fn lower_mem_load(&mut self, op: u8, dst: u32, addr: u32, offset: u32) {
        let check_args = vec![
            self.load_unsigned_u64(addr),
            self.const_int(i64::from(offset)),
            self.const_int(i64::from(op)),
        ];
        let code = self.call_memory_helper(jit_sandbox_native::JIR_MEM_CHECK, check_args);
        self.trap_on_code(code);
        let load_args = vec![
            self.load_unsigned_u64(addr),
            self.const_int(i64::from(offset)),
            self.const_int(i64::from(op)),
        ];
        let value = self.call_memory_helper(jit_sandbox_native::JIR_MEM_LOAD, load_args);
        self.store(dst, value);
    }

    fn lower_mem_store(&mut self, op: u8, addr: u32, value: u32, offset: u32) {
        let word = if self.reg_types[value as usize] == TYPE_F64 {
            self.load(value)
        } else {
            self.load_unsigned_u64(value)
        };
        let args = vec![
            self.load_unsigned_u64(addr),
            self.const_int(i64::from(offset)),
            self.const_int(i64::from(op)),
            word,
        ];
        let code = self.call_memory_helper(jit_sandbox_native::JIR_MEM_STORE, args);
        self.trap_on_code(code);
    }

    fn lower_host_call(&mut self, dst: Option<u32>, import_index: u32, args: &[u32]) {
        let target_name = match &self.resolved_imports[import_index as usize] {
            JirImportTarget::Native(sym) => sym.clone(),
            JirImportTarget::Host { name, .. } => name.clone(),
        };
        let _sig = &self.signatures[self.imports[import_index as usize].signature as usize];
        let arg_vregs: Vec<VReg> = args.iter().map(|r| self.load(*r)).collect();
        let call_dest = dst.map(|_| self.func.new_vreg());
        self.emit(MirInst::Call {
            dest: call_dest,
            target: CallTarget::from_name(&target_name),
            args: arg_vregs,
        });
        if let (Some(d), Some(v)) = (dst, call_dest) {
            self.store(d, v);
        }
        self.check_post_call_trap();
    }
}

fn function_symbol(serial: u64, index: usize) -> String {
    format!("__jir_s{serial}_f{index}")
}

fn lower_function(
    function: &JirFunction,
    name: String,
    trap_global: &str,
    entry_global: Option<&str>,
    serial: u64,
    resolved_imports: &[JirImportTarget],
    imports: &[JirImport],
    signatures: &[JirSignature],
) -> MirFunction {
    let mut func = MirFunction::new(name, TypeId::I64, Visibility::Public);
    for index in 0..function.param_count {
        func.params.push(MirLocal {
            name: format!("r{index}"),
            ty: mir_type(function.reg_types[index]),
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
    }
    for index in function.param_count..function.reg_types.len() {
        func.locals.push(MirLocal {
            name: format!("r{index}"),
            ty: mir_type(function.reg_types[index]),
            kind: LocalKind::Local,
            is_ghost: false,
        });
    }
    let mut lowering = FunctionLowering {
        func,
        current: BlockId(0),
        reg_types: &function.reg_types,
        trap_global,
        trap_blocks: HashMap::new(),
        unwind_block: None,
        serial,
        resolved_imports,
        imports,
        signatures,
    };

    // Prologue: the evidence counter, then a defined start value for every
    // local so no backend variable is read before its first write.
    if let Some(global) = entry_global {
        let count = lowering.func.new_vreg();
        lowering.emit(MirInst::GlobalLoad {
            dest: count,
            global_name: global.to_string(),
            ty: TypeId::I64,
        });
        let one = lowering.const_int(1);
        let next = lowering.binop(BinOp::Add, count, one);
        lowering.emit(MirInst::GlobalStore {
            global_name: global.to_string(),
            value: next,
            ty: TypeId::I64,
        });
    }
    for reg in function.param_count..function.reg_types.len() {
        let initial = match function.reg_types[reg] {
            TYPE_BOOL => {
                let dest = lowering.func.new_vreg();
                lowering.emit(MirInst::ConstBool { dest, value: false });
                dest
            }
            TYPE_F32 => {
                let wide = lowering.const_float(0.0);
                lowering.cast(wide, TypeId::F64, TypeId::F32)
            }
            TYPE_F64 => lowering.const_float(0.0),
            _ => lowering.const_int(0),
        };
        lowering.store(reg as u32, initial);
    }
    let block_ids: Vec<BlockId> = function.blocks.iter().map(|_| lowering.func.new_block()).collect();
    lowering.terminate(Terminator::Jump(block_ids[0]));

    for (index, block) in function.blocks.iter().enumerate() {
        lowering.current = block_ids[index];
        for inst in &block.insts {
            match inst {
                JirInst::ConstI32 { dst, value } => {
                    let constant = lowering.const_int(i64::from(*value));
                    lowering.store(*dst, constant);
                }
                JirInst::ConstI64 { dst, value } => {
                    let constant = lowering.const_int(*value);
                    lowering.store(*dst, constant);
                }
                JirInst::ConstF32 { dst, bits } => {
                    // ConstFloat is an f64 constant; the f32 -> f64 widening is
                    // exact, and one cast narrows it back to the register's F32.
                    let wide = lowering.const_float(f32::from_bits(*bits) as f64);
                    let constant = lowering.cast(wide, TypeId::F64, TypeId::F32);
                    lowering.store(*dst, constant);
                }
                JirInst::ConstF64 { dst, bits } => {
                    let constant = lowering.const_float(f64::from_bits(*bits));
                    lowering.store(*dst, constant);
                }
                JirInst::ConstBool { dst, value } => {
                    let dest = lowering.func.new_vreg();
                    lowering.emit(MirInst::ConstBool { dest, value: *value });
                    lowering.store(*dst, dest);
                }
                JirInst::Copy { dst, src } => {
                    let value = lowering.load(*src);
                    lowering.store(*dst, value);
                }
                JirInst::Unary { op, dst, src } => lowering.lower_unary(*op, *dst, *src),
                JirInst::Binary { op, dst, a, b } => lowering.lower_binary(*op, *dst, *a, *b),
                JirInst::Compare { op, dst, a, b } => lowering.lower_compare(*op, *dst, *a, *b),
                JirInst::Select {
                    dst,
                    cond,
                    then_reg,
                    else_reg,
                } => lowering.lower_select(*dst, *cond, *then_reg, *else_reg),
                JirInst::Call { dst, callee, args } => lowering.lower_call(*dst, *callee, args),
                JirInst::HostCall {
                    dst,
                    import_index,
                    args,
                } => lowering.lower_host_call(*dst, *import_index, args),
                JirInst::MemLoad { op, dst, addr, offset } => lowering.lower_mem_load(*op, *dst, *addr, *offset),
                JirInst::MemStore {
                    op,
                    addr,
                    value,
                    offset,
                } => lowering.lower_mem_store(*op, *addr, *value, *offset),
                JirInst::MemSize { dst } => {
                    let pages = lowering.call_memory_helper(jit_sandbox_native::JIR_MEM_SIZE, Vec::new());
                    lowering.store(*dst, pages);
                }
            }
        }
        match &block.term {
            JirTerminator::Ret(Some(reg)) => {
                let value = lowering.load(*reg);
                lowering.terminate(Terminator::Return(Some(value)));
            }
            JirTerminator::Ret(None) => {
                let zero = lowering.const_int(0);
                lowering.terminate(Terminator::Return(Some(zero)));
            }
            JirTerminator::Jump(target) => lowering.terminate(Terminator::Jump(block_ids[*target as usize])),
            JirTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let cond = lowering.load(*cond);
                lowering.terminate(Terminator::Branch {
                    cond,
                    then_block: block_ids[*then_block as usize],
                    else_block: block_ids[*else_block as usize],
                });
            }
            JirTerminator::Switch { reg, cases, default } => {
                let mir_cases: Vec<(i64, BlockId)> = cases
                    .iter()
                    .map(|(value, target)| (*value, block_ids[*target as usize]))
                    .collect();
                let default = block_ids[*default as usize];
                if switch_needs_chain(cases) {
                    lowering.lower_switch_chain(*reg, &mir_cases, default);
                } else {
                    let discriminant = lowering.load(*reg);
                    lowering.terminate(Terminator::Switch {
                        discriminant,
                        cases: mir_cases,
                        default,
                    });
                }
            }
            JirTerminator::Trap(code) => {
                let trap = lowering.trap_block(i64::from(*code));
                lowering.terminate(Terminator::Jump(trap));
            }
        }
    }
    lowering.func
}

/// What the call boundary needs to know about one compiled function.
#[derive(Debug, Clone)]
pub struct CompiledFunction {
    pub symbol: String,
    pub params: Vec<u8>,
    pub result: u8,
    /// Generated reader of the entry counter cell; `None` without evidence.
    pub entry_reader: Option<String>,
    pub sandbox_ptr: Option<usize>,
    pub sandbox_reader_ptr: Option<usize>,
    pub apply_symbol: Option<String>,
}

#[derive(Debug, Clone)]
pub struct CompiledModule {
    pub functions: Vec<CompiledFunction>,
    /// Generated function that returns the trap cell and clears it.
    pub trap_take: String,
    pub sandbox_trap_take_ptr: Option<usize>,
    pub stage_symbol: Option<String>,
}

/// Lower a validated module with no imports (test helper & raw no-import path).
pub fn lower_module(module: &JirModule, serial: u64) -> (MirModule, CompiledModule) {
    lower_module_with_imports(module, serial, &[], true)
}

pub(crate) fn lower_module_with_imports(
    module: &JirModule,
    serial: u64,
    resolved_imports: &[JirImportTarget],
    emit_multiarg_adapters: bool,
) -> (MirModule, CompiledModule) {
    let mut mir = MirModule::new();
    mir.name = Some(format!("jir_s{serial}"));
    let trap_global = format!("__jir_s{serial}_trap");
    mir.globals.push((trap_global.clone(), TypeId::I64, true));

    for target in resolved_imports {
        let name = match target {
            JirImportTarget::Native(sym) => sym.clone(),
            JirImportTarget::Host { name, .. } => name.clone(),
        };
        mir.extern_fn_names.insert(name);
    }
    if module.memory_pages.is_some() {
        for (name, _) in jit_sandbox_native::JIR_MEMORY_HELPERS {
            mir.extern_fn_names.insert((*name).to_string());
        }
    }

    let max_raw_params = if emit_multiarg_adapters {
        module
            .functions
            .iter()
            .map(|f| f.param_count)
            .filter(|&n| n > 2 && n <= MAX_JIR_CALL_ARGS)
            .max()
            .unwrap_or(0)
    } else {
        0
    };

    let mut stage_symbol = None;
    let mut arg_globals = Vec::new();
    if max_raw_params > 2 {
        for slot in 0..max_raw_params {
            let g = format!("__jir_s{serial}_arg_{slot}");
            mir.globals.push((g.clone(), TypeId::I64, true));
            arg_globals.push(g);
        }
        let stage_name = format!("__jir_s{serial}_stage");
        let mut stage = MirFunction::new(stage_name.clone(), TypeId::I64, Visibility::Public);
        stage.params.push(MirLocal {
            name: "slot".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        stage.params.push(MirLocal {
            name: "val".to_string(),
            ty: TypeId::I64,
            kind: LocalKind::Parameter,
            is_ghost: false,
        });
        let slot_addr = stage.new_vreg();
        let slot_val = stage.new_vreg();
        let val_addr = stage.new_vreg();
        let arg_val = stage.new_vreg();
        let default_b = stage.new_block();
        let mut cases = Vec::with_capacity(max_raw_params);
        let mut store_blocks = Vec::with_capacity(max_raw_params);
        for _ in 0..max_raw_params {
            let b = stage.new_block();
            cases.push((cases.len() as i64, b));
            store_blocks.push(b);
        }
        {
            let entry = stage.block_mut(BlockId(0)).expect("entry block");
            entry.instructions.push(MirInst::LocalAddr {
                dest: slot_addr,
                local_index: 0,
            });
            entry.instructions.push(MirInst::Load {
                dest: slot_val,
                addr: slot_addr,
                ty: TypeId::I64,
            });
            entry.instructions.push(MirInst::LocalAddr {
                dest: val_addr,
                local_index: 1,
            });
            entry.instructions.push(MirInst::Load {
                dest: arg_val,
                addr: val_addr,
                ty: TypeId::I64,
            });
            entry.terminator = Terminator::Switch {
                discriminant: slot_val,
                cases,
                default: default_b,
            };
        }
        for (slot, b_id) in store_blocks.into_iter().enumerate() {
            let b = stage.block_mut(b_id).expect("store block");
            b.instructions.push(MirInst::GlobalStore {
                global_name: arg_globals[slot].clone(),
                value: arg_val,
                ty: TypeId::I64,
            });
            let z = stage.new_vreg();
            let b = stage.block_mut(b_id).expect("store block");
            b.instructions.push(MirInst::ConstInt { dest: z, value: 0 });
            b.terminator = Terminator::Return(Some(z));
        }
        let z = stage.new_vreg();
        let db = stage.block_mut(default_b).expect("default block");
        db.instructions.push(MirInst::ConstInt { dest: z, value: 0 });
        db.terminator = Terminator::Return(Some(z));
        mir.functions.push(stage);
        stage_symbol = Some(stage_name);
    }

    let mut compiled = Vec::new();
    for (index, function) in module.functions.iter().enumerate() {
        let sig = &module.signatures[function.signature as usize];
        let symbol = function_symbol(serial, index);
        let entry_global = function
            .entry_counter
            .then(|| format!("__jir_s{serial}_entries_f{index}"));
        mir.functions.push(lower_function(
            function,
            symbol.clone(),
            &trap_global,
            entry_global.as_deref(),
            serial,
            resolved_imports,
            &module.imports,
            &module.signatures,
        ));
        let mut entry_reader = None;
        if let Some(global) = entry_global {
            mir.globals.push((global.clone(), TypeId::I64, true));
            let reader_name = format!("__jir_s{serial}_entries_read_f{index}");
            let mut reader = MirFunction::new(reader_name.clone(), TypeId::I64, Visibility::Public);
            let dest = reader.new_vreg();
            let block = reader.block_mut(BlockId(0)).expect("entry block");
            block.instructions.push(MirInst::GlobalLoad {
                dest,
                global_name: global,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Return(Some(dest));
            mir.functions.push(reader);
            entry_reader = Some(reader_name);
        }
        let mut apply_symbol = None;
        if emit_multiarg_adapters && function.param_count > 2 && function.param_count <= MAX_JIR_CALL_ARGS {
            let apply_name = format!("__jir_s{serial}_apply_f{index}");
            let mut apply = MirFunction::new(apply_name.clone(), TypeId::I64, Visibility::Public);
            let mut arg_vregs = Vec::with_capacity(function.param_count);
            for slot in 0..function.param_count {
                let v = apply.new_vreg();
                let b = apply.block_mut(BlockId(0)).expect("entry block");
                b.instructions.push(MirInst::GlobalLoad {
                    dest: v,
                    global_name: arg_globals[slot].clone(),
                    ty: TypeId::I64,
                });
                arg_vregs.push(v);
            }
            let res = apply.new_vreg();
            let b = apply.block_mut(BlockId(0)).expect("entry block");
            b.instructions.push(MirInst::Call {
                dest: Some(res),
                target: CallTarget::from_name(&symbol),
                args: arg_vregs,
            });
            b.terminator = Terminator::Return(Some(res));
            mir.functions.push(apply);
            apply_symbol = Some(apply_name);
        }
        compiled.push(CompiledFunction {
            symbol,
            params: sig.params.clone(),
            result: sig.result,
            entry_reader,
            sandbox_ptr: None,
            sandbox_reader_ptr: None,
            apply_symbol,
        });
    }

    let trap_take = format!("__jir_s{serial}_trap_take");
    let mut take = MirFunction::new(trap_take.clone(), TypeId::I64, Visibility::Public);
    let pending = take.new_vreg();
    let zero = take.new_vreg();
    let block = take.block_mut(BlockId(0)).expect("entry block");
    block.instructions.push(MirInst::GlobalLoad {
        dest: pending,
        global_name: trap_global.clone(),
        ty: TypeId::I64,
    });
    block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
    block.instructions.push(MirInst::GlobalStore {
        global_name: trap_global,
        value: zero,
        ty: TypeId::I64,
    });
    block.terminator = Terminator::Return(Some(pending));
    mir.functions.push(take);

    (
        mir,
        CompiledModule {
            functions: compiled,
            trap_take,
            sandbox_trap_take_ptr: None,
            stage_symbol,
        },
    )
}

// ---------------------------------------------------------------------------
// Per-handle state and the extern surface
// ---------------------------------------------------------------------------

#[derive(Default)]
struct HandleState {
    next_serial: u64,
    modules: HashMap<i64, CompiledModule>,
}

static JIR_STATE: LazyLock<Mutex<HashMap<i64, HandleState>>> = LazyLock::new(|| Mutex::new(HashMap::new()));

/// Drop the JIR bookkeeping of a JIT handle that is being cleaned up.
pub(crate) fn forget_handle(handle: i64) {
    JIR_STATE.lock().unwrap().remove(&handle);
}

fn sffi_param_compatible(jir_ty: u8, cl_ty: cranelift_codegen::ir::Type) -> bool {
    use cranelift_codegen::ir::types;
    match jir_ty {
        TYPE_I32 => cl_ty == types::I32 || cl_ty == types::I64,
        TYPE_I64 => cl_ty == types::I64,
        TYPE_F64 => cl_ty == types::F64,
        TYPE_BOOL => cl_ty == types::I8 || cl_ty == types::I64,
        _ => false,
    }
}

fn sffi_return_compatible(jir_ty: u8, returns: &[cranelift_codegen::ir::Type]) -> bool {
    use cranelift_codegen::ir::types;
    match jir_ty {
        TYPE_UNIT => returns.is_empty() || returns == [types::I64],
        TYPE_I32 => returns == [types::I32] || returns == [types::I64],
        TYPE_I64 => returns == [types::I64],
        TYPE_F64 => returns == [types::F64],
        TYPE_BOOL => returns == [types::I8] || returns == [types::I64],
        _ => false,
    }
}

fn marshal_arg(ty: u8, raw: i64) -> i64 {
    match ty {
        TYPE_I32 => (raw as i32) as i64,
        TYPE_BOOL => (raw != 0) as i64,
        _ => raw,
    }
}

fn marshal_result(ty: u8, raw: i64) -> i64 {
    match ty {
        TYPE_I32 => (raw as i32) as i64,
        TYPE_BOOL => ((raw & 0xff) != 0) as i64,
        TYPE_UNIT => 0,
        _ => raw,
    }
}

/// Decode, validate, lower and compile one module on `handle` (either a
/// fuelled `rt_jit_sandbox_create` handle or a raw `rt_jit_create` handle).
/// `Ok(Err(_))` is a refused module: nothing was compiled or recorded.
pub fn compile_ir(handle: i64, module_id: i64, bytes: &[u8], limits_blob: &[u8]) -> Result<JirResult<()>, String> {
    let is_sandbox = jit_sandbox_native::is_sandbox_handle(handle);
    if !is_sandbox && get_jit_instance(handle).is_none() {
        return Err(format!("rt_jit_compile_ir: invalid JIT handle {handle}"));
    }

    let limits = match JirLimits::decode(limits_blob) {
        Ok(limits) => limits,
        Err(error) => return Ok(Err(error)),
    };
    let (module, serial) = {
        let mut state = JIR_STATE.lock().unwrap();
        let handle_state = state.entry(handle).or_default();
        if handle_state.modules.contains_key(&module_id) {
            return Ok(Err(JirError::new(
                E_MODULE_ID_IN_USE,
                format!("module id {module_id} is already compiled on this handle"),
            )));
        }
        let module = match decode_and_validate_with_imports(bytes, &limits, is_sandbox) {
            Ok(module) => module,
            Err(error) => return Ok(Err(error)),
        };
        let serial = handle_state.next_serial;
        handle_state.next_serial += 1;
        (module, serial)
    };

    let mut resolved_imports = Vec::with_capacity(module.imports.len());
    let mut host_bindings = Vec::new();
    if is_sandbox {
        for imp in &module.imports {
            let Some(target) = jit_sandbox_native::sandbox_lookup_jir_import(handle, imp.op_id)? else {
                return Ok(Err(JirError::new(
                    E_IMPORT_NOT_ALLOWED,
                    format!("import op_id {} is not in the sandbox allow-list", imp.op_id),
                )));
            };
            let sig = &module.signatures[imp.signature as usize];
            match &target {
                JirImportTarget::Native(sym) => {
                    if let Some(spec) = crate::codegen::runtime_sffi::spec_for(sym) {
                        if spec.params.len() != sig.params.len()
                            || !sig
                                .params
                                .iter()
                                .zip(spec.params.iter())
                                .all(|(&j, &c)| sffi_param_compatible(j, c))
                            || !sffi_return_compatible(sig.result, spec.returns)
                        {
                            return Ok(Err(JirError::new(
                                E_IMPORT_NOT_ALLOWED,
                                format!("import '{sym}' signature does not match runtime declaration"),
                            )));
                        }
                    }
                }
                JirImportTarget::Host { slot, .. } => {
                    host_bindings.push((*slot, sig.params.clone(), sig.result));
                }
            }
            resolved_imports.push(target);
        }
    }

    let (mir, mut compiled) = lower_module_with_imports(&module, serial, &resolved_imports, !is_sandbox);

    if is_sandbox {
        let exports: Vec<(usize, String, Vec<u8>, u8)> = compiled
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (i, f.symbol.clone(), f.params.clone(), f.result))
            .collect();
        let reader_syms: Vec<Option<String>> = compiled
            .functions
            .iter()
            .map(|f| f.entry_reader.clone())
            .collect();
        if let Some(pages) = module.memory_pages {
            if let Err(message) = jit_sandbox_native::sandbox_add_jir_memory(handle, serial as i64, pages)? {
                return Ok(Err(JirError::new(E_LIMIT, message)));
            }
        }
        let outcome = jit_sandbox_native::sandbox_compile_jir(
            handle,
            module_id,
            &mir,
            &host_bindings,
            &exports,
            &compiled.trap_take,
            &reader_syms,
        );
        if module.memory_pages.is_some() && !matches!(outcome, Ok(Ok(_))) {
            jit_sandbox_native::sandbox_drop_jir_memory(handle, serial as i64);
        }
        match outcome? {
            Ok(sb_compiled) => {
                compiled.sandbox_trap_take_ptr = Some(sb_compiled.trap_take_ptr);
                for (i, func) in compiled.functions.iter_mut().enumerate() {
                    func.sandbox_ptr = Some(sb_compiled.fn_ptrs[i]);
                    func.sandbox_reader_ptr = sb_compiled.reader_ptrs[i];
                }
            }
            Err((code, msg)) => return Ok(Err(JirError::new(code, msg))),
        }
    } else {
        let instance = lock_jit_instance(handle, "rt_jit_compile_ir")?;
        let mut em = instance.lock().unwrap();
        if let Err(error) = em.compile_module(&mir) {
            return Ok(Err(JirError::new(E_CODEGEN, error)));
        }
    }

    let mut state = JIR_STATE.lock().unwrap();
    let handle_state = state.entry(handle).or_default();
    if handle_state.modules.contains_key(&module_id) {
        return Ok(Err(JirError::new(
            E_MODULE_ID_IN_USE,
            format!("module id {module_id} is already compiled on this handle"),
        )));
    }
    handle_state.modules.insert(module_id, compiled);
    Ok(Ok(()))
}

pub fn ir_function_count(handle: i64, module_id: i64) -> i64 {
    let state = JIR_STATE.lock().unwrap();
    state
        .get(&handle)
        .and_then(|handle_state| handle_state.modules.get(&module_id))
        .map_or(-1, |module| module.functions.len() as i64)
}

/// Typed call. `desc` is the parameter kinds followed by the result kind.
/// Returns `(status, value)`: status 0 with the result, a positive trap code,
/// or a negative `CALL_*` refusal that entered no code.
pub fn call_desc(
    handle: i64,
    module_id: i64,
    function_index: i64,
    desc: &[u8],
    args: &[i64],
) -> Result<(i64, i64), String> {
    let is_sandbox = jit_sandbox_native::is_sandbox_handle(handle);
    if !is_sandbox && get_jit_instance(handle).is_none() {
        return Err(format!("rt_jit_call_desc: invalid JIT handle {handle}"));
    }

    let (
        fn_symbol,
        fn_params,
        fn_result,
        sandbox_ptr,
        sandbox_trap_take_ptr,
        trap_take_sym,
        stage_symbol,
        apply_symbol,
    ) = {
        let state = JIR_STATE.lock().unwrap();
        let Some(module) = state
            .get(&handle)
            .and_then(|handle_state| handle_state.modules.get(&module_id))
        else {
            return Ok((CALL_UNKNOWN_FUNCTION, 0));
        };
        let Some(function) = usize::try_from(function_index)
            .ok()
            .and_then(|index| module.functions.get(index))
        else {
            return Ok((CALL_UNKNOWN_FUNCTION, 0));
        };
        (
            function.symbol.clone(),
            function.params.clone(),
            function.result,
            function.sandbox_ptr,
            module.sandbox_trap_take_ptr,
            module.trap_take.clone(),
            module.stage_symbol.clone(),
            function.apply_symbol.clone(),
        )
    };

    let mut expected = fn_params.clone();
    expected.push(fn_result);
    if desc != expected.as_slice() {
        return Ok((CALL_DESCRIPTOR_MISMATCH, 0));
    }
    if args.len() != fn_params.len() {
        return Ok((CALL_ARGUMENT_COUNT, 0));
    }
    if args.len() > MAX_JIR_CALL_ARGS {
        return Ok((CALL_ARITY_NOT_SUPPORTED, 0));
    }

    let marshalled: Vec<i64> = args
        .iter()
        .zip(fn_params.iter())
        .map(|(&raw, &ty)| marshal_arg(ty, raw))
        .collect();

    if let (Some(fn_ptr), Some(trap_take_ptr)) = (sandbox_ptr, sandbox_trap_take_ptr) {
        let (status, raw) = jit_sandbox_native::sandbox_call_jir(handle, fn_ptr, &marshalled, trap_take_ptr)?;
        if status != 0 {
            return Ok((status, 0));
        }
        return Ok((0, marshal_result(fn_result, raw)));
    }

    let instance = lock_jit_instance(handle, "rt_jit_call_desc")?;
    let em = instance.lock().unwrap();
    em.execute(&trap_take_sym, &[])
        .map_err(|error| format!("rt_jit_call_desc: trap cell reset failed: {error}"))?;
    let raw_value = if marshalled.len() <= 2 {
        em.execute(&fn_symbol, &marshalled)
            .map_err(|error| format!("rt_jit_call_desc: execution failed: {error}"))?
    } else {
        let stage = stage_symbol
            .as_deref()
            .ok_or_else(|| "rt_jit_call_desc: missing multi-arg stage helper".to_string())?;
        let apply = apply_symbol
            .as_deref()
            .ok_or_else(|| "rt_jit_call_desc: missing multi-arg apply helper".to_string())?;
        for (slot, &arg_val) in marshalled.iter().enumerate() {
            em.execute(stage, &[slot as i64, arg_val])
                .map_err(|error| format!("rt_jit_call_desc: argument stage failed: {error}"))?;
        }
        em.execute(apply, &[])
            .map_err(|error| format!("rt_jit_call_desc: execution failed: {error}"))?
    };
    let trap = em
        .execute(&trap_take_sym, &[])
        .map_err(|error| format!("rt_jit_call_desc: trap cell read failed: {error}"))?;
    if trap != 0 {
        return Ok((trap, 0));
    }
    Ok((0, marshal_result(fn_result, raw_value)))
}

/// E3 evidence: the entry counter that the function's own prologue
/// increments. The host never writes this cell; it is read by calling a
/// generated reader. 0 for a function compiled without the evidence flag.
pub fn entry_count(handle: i64, module_id: i64, function_index: i64) -> Result<i64, String> {
    let is_sandbox = jit_sandbox_native::is_sandbox_handle(handle);
    if !is_sandbox && get_jit_instance(handle).is_none() {
        return Err(format!("rt_jit_entry_count: invalid JIT handle {handle}"));
    }

    let (entry_reader, sandbox_reader_ptr) = {
        let state = JIR_STATE.lock().unwrap();
        let Some(function) = state
            .get(&handle)
            .and_then(|handle_state| handle_state.modules.get(&module_id))
            .and_then(|module| {
                usize::try_from(function_index)
                    .ok()
                    .and_then(|index| module.functions.get(index))
            })
        else {
            return Ok(-1);
        };
        (function.entry_reader.clone(), function.sandbox_reader_ptr)
    };

    if is_sandbox {
        return match sandbox_reader_ptr {
            Some(ptr) => jit_sandbox_native::sandbox_call_entry_reader(handle, ptr),
            None => Ok(0),
        };
    }

    let instance = lock_jit_instance(handle, "rt_jit_entry_count")?;
    let em = instance.lock().unwrap();
    match &entry_reader {
        Some(reader) => em
            .execute(reader, &[])
            .map_err(|error| format!("rt_jit_entry_count: read failed: {error}")),
        None => Ok(0),
    }
}

fn int_arg(args: &[Value], index: usize, symbol: &str) -> Result<i64, CompileError> {
    match args.get(index) {
        Some(Value::Int(value)) => Ok(*value),
        _ => Err(CompileError::runtime(format!(
            "{symbol}: argument {index} must be an integer"
        ))),
    }
}

fn bytes_arg(args: &[Value], index: usize, symbol: &str) -> Result<Vec<u8>, CompileError> {
    args.get(index)
        .and_then(Value::try_array_bytes)
        .ok_or_else(|| CompileError::runtime(format!("{symbol}: argument {index} must be a byte array")))
}

fn int_array_arg(args: &[Value], index: usize, symbol: &str) -> Result<Vec<i64>, CompileError> {
    let error = || CompileError::runtime(format!("{symbol}: argument {index} must be an i64 array"));
    let values = match args.get(index) {
        Some(Value::Array(values)) | Some(Value::FrozenArray(values)) => values.as_slice(),
        _ => return Err(error()),
    };
    values
        .iter()
        .map(|value| match value {
            Value::Int(value) => Ok(*value),
            _ => Err(error()),
        })
        .collect()
}

/// rt_jit_compile_ir(handle: i64, module_id: i64, module: [u8], limits: [u8]) -> text
/// "" on success; otherwise "E-JIR-<code>: <detail>" and nothing is compiled.
///
/// Fuelled/allow-listed `rt_jit_sandbox_create` handles may compile and run
/// JIR without `SIMPLE_JIT_IR_UNFUELLED=1`. Raw unfuelled `rt_jit_create()`
/// handles remain fail-closed with `E-JIR-060` unless `SIMPLE_JIT_IR_UNFUELLED=1`.
pub fn rt_jit_compile_ir(args: &[Value]) -> Result<Value, CompileError> {
    let enabled = std::env::var_os("SIMPLE_JIT_IR_UNFUELLED").is_some_and(|value| value == "1");
    compile_ir_extern(enabled, args)
}

pub(crate) fn compile_ir_extern(unfuelled_enabled: bool, args: &[Value]) -> Result<Value, CompileError> {
    let handle = int_arg(args, 0, "rt_jit_compile_ir")?;
    let module_id = int_arg(args, 1, "rt_jit_compile_ir")?;
    let bytes = bytes_arg(args, 2, "rt_jit_compile_ir")?;
    let limits = bytes_arg(args, 3, "rt_jit_compile_ir")?;
    let is_sandbox = jit_sandbox_native::is_sandbox_handle(handle);
    if !is_sandbox && !unfuelled_enabled {
        let refusal = JirError::new(
            E_UNFUELLED,
            "the IR entry has no fuel; set SIMPLE_JIT_IR_UNFUELLED=1 to enable it",
        );
        return Ok(Value::text(refusal.text()));
    }
    match compile_ir(handle, module_id, &bytes, &limits).map_err(CompileError::runtime)? {
        Ok(()) => Ok(Value::text(String::new())),
        Err(error) => Ok(Value::text(error.text())),
    }
}

/// rt_jit_ir_function_count(handle: i64, module_id: i64) -> i64
/// Function count of a compiled module, or -1 when it is not compiled.
pub fn rt_jit_ir_function_count(args: &[Value]) -> Result<Value, CompileError> {
    let handle = int_arg(args, 0, "rt_jit_ir_function_count")?;
    let module_id = int_arg(args, 1, "rt_jit_ir_function_count")?;
    Ok(Value::Int(ir_function_count(handle, module_id)))
}

/// rt_jit_call_desc(handle: i64, module_id: i64, function_index: i64, desc: [u8], args: [i64]) -> [i64]
/// Returns `[status, value]`.
pub fn rt_jit_call_desc(args: &[Value]) -> Result<Value, CompileError> {
    let handle = int_arg(args, 0, "rt_jit_call_desc")?;
    let module_id = int_arg(args, 1, "rt_jit_call_desc")?;
    let function_index = int_arg(args, 2, "rt_jit_call_desc")?;
    let desc = bytes_arg(args, 3, "rt_jit_call_desc")?;
    let call_args = int_array_arg(args, 4, "rt_jit_call_desc")?;
    let (status, value) =
        call_desc(handle, module_id, function_index, &desc, &call_args).map_err(CompileError::runtime)?;
    Ok(Value::array(vec![Value::Int(status), Value::Int(value)]))
}

/// rt_jit_entry_count(handle: i64, module_id: i64, function_index: i64) -> i64
pub fn rt_jit_entry_count(args: &[Value]) -> Result<Value, CompileError> {
    let handle = int_arg(args, 0, "rt_jit_entry_count")?;
    let module_id = int_arg(args, 1, "rt_jit_entry_count")?;
    let function_index = int_arg(args, 2, "rt_jit_entry_count")?;
    entry_count(handle, module_id, function_index)
        .map(Value::Int)
        .map_err(CompileError::runtime)
}

#[cfg(test)]
#[path = "jit_jir_tests.rs"]
mod tests;
