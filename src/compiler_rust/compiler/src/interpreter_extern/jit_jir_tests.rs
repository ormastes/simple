//! Tests of the JIR v1 seed entry. Three groups:
//! - one rejecting fixture per validation rule, plus truncation and byte
//!   corruption sweeps (nothing may panic, a refused module compiles nothing);
//! - native results against an independent Rust oracle over boundary inputs;
//! - E3 evidence: the prologue counter of generated code equals the number of
//!   calls made, and reads 0 when the evidence flag is off.

use super::*;
use super::super::jit_native;
use super::super::jit_sandbox_native;

// --- container builder (test-only; the producer twin is jir_v1.spl) --------

fn put_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put_i64(out: &mut Vec<u8>, value: i64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn const_i32(dst: u32, value: i32) -> Vec<u8> {
    let mut out = vec![OP_CONST_I32];
    put_u32(&mut out, dst);
    out.extend_from_slice(&value.to_le_bytes());
    out
}

fn const_i64(dst: u32, value: i64) -> Vec<u8> {
    let mut out = vec![OP_CONST_I64];
    put_u32(&mut out, dst);
    put_i64(&mut out, value);
    out
}

fn const_f64(dst: u32, value: f64) -> Vec<u8> {
    let mut out = vec![OP_CONST_F64];
    put_u32(&mut out, dst);
    out.extend_from_slice(&value.to_bits().to_le_bytes());
    out
}

fn const_f32(dst: u32, value: f32) -> Vec<u8> {
    let mut out = vec![OP_CONST_F32];
    put_u32(&mut out, dst);
    out.extend_from_slice(&value.to_bits().to_le_bytes());
    out
}

fn const_bool(dst: u32, value: u8) -> Vec<u8> {
    let mut out = vec![OP_CONST_BOOL];
    put_u32(&mut out, dst);
    out.push(value);
    out
}

fn copy(dst: u32, src: u32) -> Vec<u8> {
    let mut out = vec![OP_COPY];
    put_u32(&mut out, dst);
    put_u32(&mut out, src);
    out
}

fn op2(op: u8, dst: u32, src: u32) -> Vec<u8> {
    let mut out = vec![op];
    put_u32(&mut out, dst);
    put_u32(&mut out, src);
    out
}

fn op3(op: u8, dst: u32, a: u32, b: u32) -> Vec<u8> {
    let mut out = vec![op];
    put_u32(&mut out, dst);
    put_u32(&mut out, a);
    put_u32(&mut out, b);
    out
}

fn select_inst(dst: u32, cond: u32, then_reg: u32, else_reg: u32) -> Vec<u8> {
    let mut out = vec![OP_SELECT];
    put_u32(&mut out, dst);
    put_u32(&mut out, cond);
    put_u32(&mut out, then_reg);
    put_u32(&mut out, else_reg);
    out
}

fn call_inst(op: u8, dst: Option<u32>, target: u32, args: &[u32]) -> Vec<u8> {
    let mut out = vec![op];
    match dst {
        Some(d) => {
            out.push(1);
            put_u32(&mut out, d);
        }
        None => out.push(0),
    }
    put_u32(&mut out, target);
    put_u32(&mut out, args.len() as u32);
    for a in args {
        put_u32(&mut out, *a);
    }
    out
}

fn ret(reg: u32) -> Vec<u8> {
    let mut out = vec![TERM_RET, 1];
    put_u32(&mut out, reg);
    out
}

fn ret_unit() -> Vec<u8> {
    vec![TERM_RET, 0]
}

fn jump(block: u32) -> Vec<u8> {
    let mut out = vec![TERM_JUMP];
    put_u32(&mut out, block);
    out
}

fn branch(cond: u32, then_block: u32, else_block: u32) -> Vec<u8> {
    let mut out = vec![TERM_BRANCH];
    put_u32(&mut out, cond);
    put_u32(&mut out, then_block);
    put_u32(&mut out, else_block);
    out
}

fn switch(reg: u32, cases: &[(i64, u32)], default: u32) -> Vec<u8> {
    let mut out = vec![TERM_SWITCH];
    put_u32(&mut out, reg);
    put_u32(&mut out, cases.len() as u32);
    for (value, block) in cases {
        put_i64(&mut out, *value);
        put_u32(&mut out, *block);
    }
    put_u32(&mut out, default);
    out
}

fn trap(code: u32) -> Vec<u8> {
    let mut out = vec![TERM_TRAP];
    put_u32(&mut out, code);
    out
}

struct Block {
    insts: Vec<Vec<u8>>,
    term: Vec<u8>,
}

fn block(insts: Vec<Vec<u8>>, term: Vec<u8>) -> Block {
    Block { insts, term }
}

struct Func {
    signature: u32,
    locals: Vec<u8>,
    blocks: Vec<Block>,
}

fn types_section(signatures: &[(&[u8], u8)]) -> Vec<u8> {
    let mut out = Vec::new();
    put_u32(&mut out, signatures.len() as u32);
    for (params, result) in signatures {
        put_u32(&mut out, params.len() as u32);
        out.extend_from_slice(params);
        out.push(*result);
    }
    out
}

fn functions_section(functions: &[Func]) -> Vec<u8> {
    let mut out = Vec::new();
    put_u32(&mut out, functions.len() as u32);
    for function in functions {
        put_u32(&mut out, function.signature);
        put_u32(&mut out, function.locals.len() as u32);
        out.extend_from_slice(&function.locals);
        put_u32(&mut out, function.blocks.len() as u32);
        for block in &function.blocks {
            put_u32(&mut out, block.insts.len() as u32);
            for inst in &block.insts {
                out.extend_from_slice(inst);
            }
            out.extend_from_slice(&block.term);
        }
    }
    out
}

fn evidence_section(flags: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    put_u32(&mut out, flags.len() as u32);
    out.extend_from_slice(flags);
    out
}

/// Language 4 (Wasm), semantic version 1, target 5, host ABI 6.
fn container(sections: &[(u32, Vec<u8>)]) -> Vec<u8> {
    let mut body = Vec::new();
    for (id, payload) in sections {
        put_u32(&mut body, *id);
        put_u32(&mut body, payload.len() as u32);
        body.extend_from_slice(payload);
    }
    let mut out = Vec::new();
    out.extend_from_slice(&JIR_MAGIC);
    put_u32(&mut out, JIR_VERSION);
    put_u32(&mut out, 4);
    put_u32(&mut out, 1);
    out.extend_from_slice(&5u64.to_le_bytes());
    out.extend_from_slice(&6u64.to_le_bytes());
    put_u32(&mut out, sections.len() as u32);
    put_u32(&mut out, (JIR_HEADER_LEN + body.len()) as u32);
    out.extend_from_slice(&body);
    out
}

fn module_with_imports(
    signatures: &[(&[u8], u8)],
    imports: &[(u32, u32, u32)],
    functions: &[Func],
    evidence: Option<&[u8]>,
) -> Vec<u8> {
    let mut imports_payload = Vec::new();
    put_u32(&mut imports_payload, imports.len() as u32);
    for (op_id, sig, effects) in imports {
        put_u32(&mut imports_payload, *op_id);
        put_u32(&mut imports_payload, *sig);
        put_u32(&mut imports_payload, *effects);
    }
    let mut sections = vec![(SECTION_TYPES, types_section(signatures))];
    if !imports.is_empty() {
        sections.push((SECTION_IMPORTS, imports_payload));
    }
    sections.push((SECTION_FUNCTIONS, functions_section(functions)));
    if let Some(flags) = evidence {
        sections.push((SECTION_EVIDENCE, evidence_section(flags)));
    }
    container(&sections)
}

fn new_sandbox_handle(imports: &str) -> i64 {
    let Value::Int(handle) = jit_sandbox_native::rt_jit_sandbox_create(&[Value::text(imports)]).expect("sandbox")
    else {
        panic!("expected sandbox handle");
    };
    assert!(handle > 0);
    handle
}

fn close_sandbox(handle: i64) {
    jit_sandbox_native::rt_jit_sandbox_cleanup(&[Value::Int(handle)]).expect("cleanup");
}

fn module(signatures: &[(&[u8], u8)], functions: &[Func], evidence: Option<&[u8]>) -> Vec<u8> {
    let mut sections = vec![
        (SECTION_TYPES, types_section(signatures)),
        (SECTION_FUNCTIONS, functions_section(functions)),
    ];
    if let Some(flags) = evidence {
        sections.push((SECTION_EVIDENCE, evidence_section(flags)));
    }
    container(&sections)
}

const I64_TO_I64: (&[u8], u8) = (&[TYPE_I64], TYPE_I64);
const I64_I64_TO_I64: (&[u8], u8) = (&[TYPE_I64, TYPE_I64], TYPE_I64);

/// sum_to(n) = 1 + 2 + ... + n as a counted loop.
/// r0 = n, r1 = acc, r2 = i, r3 = cond, r4 = one.
fn sum_to_function() -> Func {
    Func {
        signature: 0,
        locals: vec![TYPE_I64, TYPE_I64, TYPE_BOOL, TYPE_I64],
        blocks: vec![
            block(vec![const_i64(1, 0), const_i64(2, 0), const_i64(4, 1)], jump(1)),
            block(vec![op3(OP_LT_S, 3, 2, 0)], branch(3, 2, 3)),
            block(vec![op3(OP_ADD, 2, 2, 4), op3(OP_ADD, 1, 1, 2)], jump(1)),
            block(vec![], ret(1)),
        ],
    }
}

fn sum_to_module(evidence: Option<&[u8]>) -> Vec<u8> {
    module(&[I64_TO_I64], &[sum_to_function()], evidence)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn new_handle() -> i64 {
    let Value::Int(handle) = jit_native::rt_jit_create(&[]).expect("create JIT") else {
        panic!("expected a JIT handle");
    };
    assert!(handle > 0);
    handle
}

fn compile(handle: i64, module_id: i64, bytes: &[u8]) -> JirResult<()> {
    compile_ir(handle, module_id, bytes, &[]).expect("valid handle")
}

fn code_of(bytes: &[u8]) -> u16 {
    decode_and_validate(bytes, &JirLimits::HARD)
        .expect_err("fixture must be refused")
        .code
}

fn call(handle: i64, module_id: i64, function: i64, desc: &[u8], args: &[i64]) -> (i64, i64) {
    call_desc(handle, module_id, function, desc, args).expect("valid handle")
}

// --- format pin -------------------------------------------------------------

/// The same bytes are asserted by
/// `test/01_unit/lib/common/exec_contract/jir_v1_spec.spl`, which ties the
/// pure-Simple producer to this decoder without a redeployed seed.
const SUM_TO_GOLDEN_HEX: &str = "534a49520100000004000000010000000500000000000000060000000000000003000000de000000010000000a00000001000000010000000202040000008f000000010000000000000004000000020205020400000003000000020100000000000000000000000202000000000000000000000002040000000100000000000000020100000001000000320300000002000000000000000303000000020000000300000002000000100200000002000000040000001001000000010000000200000002010000000000000001010100000005000000050000000100000001";

#[test]
fn sum_to_container_matches_the_producer_golden_bytes() {
    assert_eq!(hex(&sum_to_module(Some(&[EVIDENCE_ENTRY_COUNTER]))), SUM_TO_GOLDEN_HEX);
}

// --- E3 evidence ------------------------------------------------------------

#[test]
fn entry_counter_in_generated_code_equals_the_number_of_calls() {
    let handle = new_handle();
    assert_eq!(
        compile(handle, 1, &sum_to_module(Some(&[EVIDENCE_ENTRY_COUNTER]))),
        Ok(())
    );
    assert_eq!(ir_function_count(handle, 1), 1);
    assert_eq!(entry_count(handle, 1, 0), Ok(0), "no call made yet");

    let desc = [TYPE_I64, TYPE_I64];
    let inputs = [0i64, 1, 2, 10, 100, 1000, -5];
    for (made, n) in inputs.iter().enumerate() {
        let expected = if *n > 0 { n * (n + 1) / 2 } else { 0 };
        assert_eq!(call(handle, 1, 0, &desc, &[*n]), (0, expected), "sum_to({n})");
        assert_eq!(entry_count(handle, 1, 0), Ok(made as i64 + 1));
    }
    for _ in 0..3 {
        call(handle, 1, 0, &desc, &[4]);
    }
    assert_eq!(entry_count(handle, 1, 0), Ok(inputs.len() as i64 + 3));
    jit_native::cleanup_handle(handle);
}

#[test]
fn entry_counter_reads_zero_when_the_evidence_flag_is_off() {
    let handle = new_handle();
    assert_eq!(compile(handle, 1, &sum_to_module(None)), Ok(()));
    assert_eq!(compile(handle, 2, &sum_to_module(Some(&[0]))), Ok(()));
    let desc = [TYPE_I64, TYPE_I64];
    for _ in 0..5 {
        assert_eq!(call(handle, 1, 0, &desc, &[10]), (0, 55));
        assert_eq!(call(handle, 2, 0, &desc, &[10]), (0, 55));
    }
    assert_eq!(entry_count(handle, 1, 0), Ok(0));
    assert_eq!(entry_count(handle, 2, 0), Ok(0));
    jit_native::cleanup_handle(handle);
}

#[test]
fn entry_counters_are_per_function_and_per_module() {
    let handle = new_handle();
    let two = module(
        &[I64_TO_I64],
        &[sum_to_function(), sum_to_function()],
        Some(&[EVIDENCE_ENTRY_COUNTER, EVIDENCE_ENTRY_COUNTER]),
    );
    assert_eq!(compile(handle, 10, &two), Ok(()));
    assert_eq!(compile(handle, 11, &two), Ok(()));
    let desc = [TYPE_I64, TYPE_I64];
    for _ in 0..2 {
        call(handle, 10, 0, &desc, &[3]);
    }
    for _ in 0..5 {
        call(handle, 10, 1, &desc, &[3]);
    }
    call(handle, 11, 1, &desc, &[3]);
    assert_eq!(entry_count(handle, 10, 0), Ok(2));
    assert_eq!(entry_count(handle, 10, 1), Ok(5));
    assert_eq!(entry_count(handle, 11, 0), Ok(0));
    assert_eq!(entry_count(handle, 11, 1), Ok(1));
    assert_eq!(entry_count(handle, 12, 0), Ok(-1), "unknown module");
    assert_eq!(entry_count(handle, 10, 2), Ok(-1), "unknown function");
    jit_native::cleanup_handle(handle);
}

// --- native results against an independent oracle ---------------------------

const BINARY_OPS: [u8; 15] = [
    OP_ADD, OP_SUB, OP_MUL, OP_DIV_S, OP_DIV_U, OP_REM_S, OP_REM_U, OP_AND, OP_OR, OP_XOR, OP_SHL, OP_SHR_S, OP_SHR_U,
    OP_ROTL, OP_ROTR,
];
const COMPARE_OPS: [u8; 10] = [
    OP_EQ, OP_NE, OP_LT_S, OP_LT_U, OP_LE_S, OP_LE_U, OP_GT_S, OP_GT_U, OP_GE_S, OP_GE_U,
];
const BOUNDARY: [i64; 15] = [
    0,
    1,
    -1,
    2,
    7,
    -7,
    63,
    64,
    65,
    i64::MAX,
    i64::MIN,
    i64::MIN + 1,
    0x8000_0000,
    0x1_0000_0001,
    -0x1234_5678_9ABC,
];

/// Reference semantics written from the design text, independent of the
/// lowering: `Err(code)` is a trap.
fn oracle_binary(op: u8, a: i64, b: i64) -> Result<i64, i64> {
    Ok(match op {
        OP_ADD => a.wrapping_add(b),
        OP_SUB => a.wrapping_sub(b),
        OP_MUL => a.wrapping_mul(b),
        OP_DIV_S => {
            if b == 0 {
                return Err(TRAP_DIV_BY_ZERO);
            }
            if a == i64::MIN && b == -1 {
                return Err(TRAP_INT_OVERFLOW);
            }
            a / b
        }
        OP_DIV_U => {
            if b == 0 {
                return Err(TRAP_DIV_BY_ZERO);
            }
            ((a as u64) / (b as u64)) as i64
        }
        OP_REM_S => {
            if b == 0 {
                return Err(TRAP_DIV_BY_ZERO);
            }
            a.wrapping_rem(b)
        }
        OP_REM_U => {
            if b == 0 {
                return Err(TRAP_DIV_BY_ZERO);
            }
            ((a as u64) % (b as u64)) as i64
        }
        OP_AND => a & b,
        OP_OR => a | b,
        OP_XOR => a ^ b,
        OP_SHL => ((a as u64) << (b as u64 & 63)) as i64,
        OP_SHR_S => a >> (b as u64 & 63),
        OP_SHR_U => ((a as u64) >> (b as u64 & 63)) as i64,
        OP_ROTL => (a as u64).rotate_left((b as u64 & 63) as u32) as i64,
        OP_ROTR => (a as u64).rotate_right((b as u64 & 63) as u32) as i64,
        _ => unreachable!("not a binary opcode"),
    })
}

fn oracle_compare(op: u8, a: i64, b: i64) -> bool {
    let (ua, ub) = (a as u64, b as u64);
    match op {
        OP_EQ => a == b,
        OP_NE => a != b,
        OP_LT_S => a < b,
        OP_LT_U => ua < ub,
        OP_LE_S => a <= b,
        OP_LE_U => ua <= ub,
        OP_GT_S => a > b,
        OP_GT_U => ua > ub,
        OP_GE_S => a >= b,
        OP_GE_U => ua >= ub,
        _ => unreachable!("not a compare opcode"),
    }
}

fn binary_function(op: u8) -> Func {
    Func {
        signature: 0,
        locals: vec![TYPE_I64],
        blocks: vec![block(vec![op3(op, 2, 0, 1)], ret(2))],
    }
}

fn compare_function(op: u8) -> Func {
    Func {
        signature: 0,
        locals: vec![TYPE_BOOL, TYPE_I64],
        blocks: vec![
            block(vec![op3(op, 2, 0, 1)], branch(2, 1, 2)),
            block(vec![const_i64(3, 1)], ret(3)),
            block(vec![const_i64(3, 0)], ret(3)),
        ],
    }
}

#[test]
fn binary_operations_match_the_oracle_on_boundary_inputs() {
    let handle = new_handle();
    let functions: Vec<Func> = BINARY_OPS.iter().map(|op| binary_function(*op)).collect();
    assert_eq!(compile(handle, 1, &module(&[I64_I64_TO_I64], &functions, None)), Ok(()));
    let desc = [TYPE_I64, TYPE_I64, TYPE_I64];
    let mut checked = 0;
    for (index, op) in BINARY_OPS.iter().enumerate() {
        for a in BOUNDARY {
            for b in BOUNDARY {
                let got = call(handle, 1, index as i64, &desc, &[a, b]);
                let want = match oracle_binary(*op, a, b) {
                    Ok(value) => (0, value),
                    Err(code) => (code, 0),
                };
                assert_eq!(got, want, "opcode 0x{op:02X} on ({a}, {b})");
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 15 * 15 * 15);
    jit_native::cleanup_handle(handle);
}

#[test]
fn comparisons_match_the_oracle_on_boundary_inputs() {
    let handle = new_handle();
    let functions: Vec<Func> = COMPARE_OPS.iter().map(|op| compare_function(*op)).collect();
    assert_eq!(compile(handle, 1, &module(&[I64_I64_TO_I64], &functions, None)), Ok(()));
    let desc = [TYPE_I64, TYPE_I64, TYPE_I64];
    for (index, op) in COMPARE_OPS.iter().enumerate() {
        for a in BOUNDARY {
            for b in BOUNDARY {
                let want = (0, i64::from(oracle_compare(*op, a, b)));
                assert_eq!(
                    call(handle, 1, index as i64, &desc, &[a, b]),
                    want,
                    "opcode 0x{op:02X} on ({a}, {b})"
                );
            }
        }
    }
    jit_native::cleanup_handle(handle);
}

#[test]
fn a_trap_reports_its_code_and_does_not_poison_the_next_call() {
    let handle = new_handle();
    // f(x): switch x { 0 -> 10, 1 -> trap 77 } default 99; copy and bool
    // constants ride along so every lowered instruction kind is executed.
    let function = Func {
        signature: 0,
        locals: vec![TYPE_I64, TYPE_BOOL, TYPE_BOOL],
        blocks: vec![
            block(vec![const_bool(2, 1), copy(3, 2)], switch(0, &[(0, 1), (1, 2)], 3)),
            block(vec![const_i64(1, 10)], ret(1)),
            block(vec![], trap(77)),
            block(vec![const_i64(1, 99)], branch(3, 4, 2)),
            block(vec![], ret(1)),
        ],
    };
    assert_eq!(compile(handle, 1, &module(&[I64_TO_I64], &[function], None)), Ok(()));
    let desc = [TYPE_I64, TYPE_I64];
    assert_eq!(call(handle, 1, 0, &desc, &[0]), (0, 10));
    assert_eq!(call(handle, 1, 0, &desc, &[1]), (77, 0));
    assert_eq!(call(handle, 1, 0, &desc, &[0]), (0, 10), "trap cell was cleared");
    assert_eq!(call(handle, 1, 0, &desc, &[5]), (0, 99));
    assert_eq!(call(handle, 1, 0, &desc, &[-1]), (0, 99));
    jit_native::cleanup_handle(handle);
}

#[test]
fn a_unit_function_and_a_zero_argument_function_are_callable() {
    let handle = new_handle();
    let unit = Func {
        signature: 0,
        locals: vec![],
        blocks: vec![block(vec![], ret_unit())],
    };
    let constant = Func {
        signature: 1,
        locals: vec![TYPE_I64],
        blocks: vec![block(vec![const_i64(0, -42)], ret(0))],
    };
    let bytes = module(&[(&[], TYPE_UNIT), (&[], TYPE_I64)], &[unit, constant], None);
    assert_eq!(compile(handle, 1, &bytes), Ok(()));
    assert_eq!(call(handle, 1, 0, &[TYPE_UNIT], &[]), (0, 0));
    assert_eq!(call(handle, 1, 1, &[TYPE_I64], &[]), (0, -42));
    jit_native::cleanup_handle(handle);
}

// --- call boundary ----------------------------------------------------------

#[test]
fn a_mismatched_descriptor_is_refused_before_any_code_is_entered() {
    let handle = new_handle();
    assert_eq!(
        compile(handle, 1, &sum_to_module(Some(&[EVIDENCE_ENTRY_COUNTER]))),
        Ok(())
    );
    assert_eq!(
        call(handle, 1, 0, &[TYPE_I64, TYPE_BOOL], &[3]),
        (CALL_DESCRIPTOR_MISMATCH, 0)
    );
    assert_eq!(call(handle, 1, 0, &[TYPE_I64], &[3]), (CALL_DESCRIPTOR_MISMATCH, 0));
    assert_eq!(
        call(handle, 1, 0, &[TYPE_I64, TYPE_I64, TYPE_I64], &[3, 4]),
        (CALL_DESCRIPTOR_MISMATCH, 0)
    );
    assert_eq!(call(handle, 1, 0, &[TYPE_I64, TYPE_I64], &[]), (CALL_ARGUMENT_COUNT, 0));
    assert_eq!(
        call(handle, 1, 1, &[TYPE_I64, TYPE_I64], &[3]),
        (CALL_UNKNOWN_FUNCTION, 0)
    );
    assert_eq!(
        call(handle, 1, -1, &[TYPE_I64, TYPE_I64], &[3]),
        (CALL_UNKNOWN_FUNCTION, 0)
    );
    assert_eq!(
        call(handle, 9, 0, &[TYPE_I64, TYPE_I64], &[3]),
        (CALL_UNKNOWN_FUNCTION, 0)
    );
    assert_eq!(entry_count(handle, 1, 0), Ok(0), "no refused call entered the function");
    jit_native::cleanup_handle(handle);
}

#[test]
fn multi_arg_functions_execute_up_to_six_args_and_refuse_seven() {
    let handle = new_handle();
    let f3 = Func {
        signature: 0,
        locals: vec![TYPE_I64],
        blocks: vec![block(
            vec![op3(OP_ADD, 3, 0, 1), op3(OP_ADD, 3, 3, 2)],
            ret(3),
        )],
    };
    let f6 = Func {
        signature: 1,
        locals: vec![TYPE_I64],
        blocks: vec![block(
            vec![
                op3(OP_ADD, 6, 0, 1),
                op3(OP_ADD, 6, 6, 2),
                op3(OP_ADD, 6, 6, 3),
                op3(OP_ADD, 6, 6, 4),
                op3(OP_ADD, 6, 6, 5),
            ],
            ret(6),
        )],
    };
    let f7 = Func {
        signature: 2,
        locals: vec![],
        blocks: vec![block(vec![], ret(6))],
    };
    let bytes = module(
        &[
            (&[TYPE_I64, TYPE_I64, TYPE_I64], TYPE_I64),
            (&[TYPE_I64; 6], TYPE_I64),
            (&[TYPE_I64; 7], TYPE_I64),
        ],
        &[f3, f6, f7],
        None,
    );
    assert_eq!(compile(handle, 1, &bytes), Ok(()));
    assert_eq!(
        call(handle, 1, 0, &[TYPE_I64, TYPE_I64, TYPE_I64, TYPE_I64], &[10, 20, 12]),
        (0, 42)
    );
    assert_eq!(
        call(handle, 1, 1, &[TYPE_I64; 7], &[1, 2, 3, 4, 5, 6]),
        (0, 21)
    );
    assert_eq!(
        call(handle, 1, 2, &[TYPE_I64; 8], &[1, 2, 3, 4, 5, 6, 7]),
        (CALL_ARITY_NOT_SUPPORTED, 0)
    );
    jit_native::cleanup_handle(handle);
}

#[test]
fn an_unknown_handle_is_an_error_not_a_status() {
    assert!(compile_ir(i64::MAX, 1, &sum_to_module(None), &[]).is_err());
    assert!(call_desc(i64::MAX, 1, 0, &[TYPE_I64, TYPE_I64], &[1]).is_err());
    assert!(entry_count(i64::MAX, 1, 0).is_err());
    assert_eq!(ir_function_count(i64::MAX, 1), -1);
}

// --- a refused module compiles nothing --------------------------------------

#[test]
fn a_refused_module_leaves_nothing_behind_and_its_id_stays_free() {
    let handle = new_handle();
    let mut bad = sum_to_module(None);
    bad[0] = b'X';
    let refused = compile(handle, 1, &bad).expect_err("bad magic");
    assert_eq!(refused.code, E_MAGIC);
    assert_eq!(refused.text(), "E-JIR-002: missing SJIR magic");
    assert_eq!(ir_function_count(handle, 1), -1);
    assert_eq!(
        call(handle, 1, 0, &[TYPE_I64, TYPE_I64], &[3]),
        (CALL_UNKNOWN_FUNCTION, 0)
    );

    assert_eq!(compile(handle, 1, &sum_to_module(None)), Ok(()));
    assert_eq!(call(handle, 1, 0, &[TYPE_I64, TYPE_I64], &[3]), (0, 6));
    assert_eq!(
        compile(handle, 1, &sum_to_module(None)).expect_err("id in use").code,
        E_MODULE_ID_IN_USE
    );
    jit_native::cleanup_handle(handle);
    assert_eq!(ir_function_count(handle, 1), -1, "cleanup drops the JIR bookkeeping");
}

#[test]
fn every_truncation_of_a_valid_module_is_refused_without_panicking() {
    let full = sum_to_module(Some(&[EVIDENCE_ENTRY_COUNTER]));
    assert!(decode_and_validate(&full, &JirLimits::HARD).is_ok());
    for length in 0..full.len() {
        assert!(
            decode_and_validate(&full[..length], &JirLimits::HARD).is_err(),
            "prefix of {length} byte(s)"
        );
        // Same prefix with a header that claims exactly this length, so the
        // total-length check cannot be what refuses it.
        if length >= JIR_HEADER_LEN {
            let mut patched = full[..length].to_vec();
            patched[36..40].copy_from_slice(&(length as u32).to_le_bytes());
            assert!(
                decode_and_validate(&patched, &JirLimits::HARD).is_err(),
                "patched prefix of {length} byte(s)"
            );
        }
    }
}

#[test]
fn corrupting_any_single_byte_never_panics() {
    let full = sum_to_module(Some(&[EVIDENCE_ENTRY_COUNTER]));
    let mut refused = 0;
    for index in 0..full.len() {
        for replacement in [0x00u8, 0x7F, 0xFF] {
            if full[index] == replacement {
                continue;
            }
            let mut corrupted = full.clone();
            corrupted[index] = replacement;
            if decode_and_validate(&corrupted, &JirLimits::HARD).is_err() {
                refused += 1;
            }
        }
    }
    assert!(refused * 2 > full.len(), "most corruptions are refused: {refused}");
}

// --- one rejecting fixture per validation rule ------------------------------

fn one_block(signature: (&[u8], u8), locals: Vec<u8>, insts: Vec<Vec<u8>>, term: Vec<u8>) -> Vec<u8> {
    module(
        &[signature],
        &[Func {
            signature: 0,
            locals,
            blocks: vec![block(insts, term)],
        }],
        None,
    )
}

#[test]
fn header_rules_each_have_a_rejecting_fixture() {
    let good = sum_to_module(None);
    assert_eq!(code_of(&good[..10]), E_TRUNCATED);

    let mut magic = good.clone();
    magic[3] = b'X';
    assert_eq!(code_of(&magic), E_MAGIC);

    let mut version = good.clone();
    version[4] = 2;
    assert_eq!(code_of(&version), E_VERSION);

    let mut language = good.clone();
    language[8] = 0;
    assert_eq!(code_of(&language), E_HEADER_FIELD);
    language[8] = 5;
    assert_eq!(code_of(&language), E_HEADER_FIELD);

    let mut total = good.clone();
    total[36] = total[36].wrapping_add(1);
    assert_eq!(code_of(&total), E_TOTAL_LENGTH);

    let mut trailing = good.clone();
    trailing.push(0);
    let length = trailing.len() as u32;
    trailing[36..40].copy_from_slice(&length.to_le_bytes());
    assert_eq!(code_of(&trailing), E_SECTION_LENGTH);
}

#[test]
fn section_rules_each_have_a_rejecting_fixture() {
    let types = types_section(&[I64_TO_I64]);
    let functions = functions_section(&[sum_to_function()]);
    let order = container(&[(SECTION_FUNCTIONS, functions.clone()), (SECTION_TYPES, types.clone())]);
    assert_eq!(code_of(&order), E_SECTION_ORDER);
    let repeated = container(&[(SECTION_TYPES, types.clone()), (SECTION_TYPES, types.clone())]);
    assert_eq!(code_of(&repeated), E_SECTION_ORDER);
    let unknown = container(&[(SECTION_TYPES, types.clone()), (6, vec![])]);
    assert_eq!(code_of(&unknown), E_SECTION_ORDER);
    assert_eq!(
        code_of(&container(&[(SECTION_FUNCTIONS, functions.clone())])),
        E_SECTION_MISSING
    );
    assert_eq!(
        code_of(&container(&[(SECTION_TYPES, types.clone())])),
        E_SECTION_MISSING
    );

    let mut padded_types = types.clone();
    padded_types.push(0);
    let padded = container(&[(SECTION_TYPES, padded_types), (SECTION_FUNCTIONS, functions.clone())]);
    assert_eq!(code_of(&padded), E_SECTION_LENGTH);

    let mut padded_functions = functions.clone();
    padded_functions.push(0);
    let padded = container(&[(SECTION_TYPES, types.clone()), (SECTION_FUNCTIONS, padded_functions)]);
    assert_eq!(code_of(&padded), E_SECTION_LENGTH);

    let mut long_section = container(&[(SECTION_TYPES, types), (SECTION_FUNCTIONS, functions)]);
    // First section length field sits right after the header and the id.
    long_section[JIR_HEADER_LEN + 4..JIR_HEADER_LEN + 8].copy_from_slice(&0xFFFF_FFF0u32.to_le_bytes());
    assert_eq!(code_of(&long_section), E_TRUNCATED);
}

#[test]
fn type_and_signature_rules_each_have_a_rejecting_fixture() {
    let ret0 = || ret(0);
    assert_eq!(
        code_of(&one_block((&[0], TYPE_I64), vec![], vec![], ret0())),
        E_TYPE_CODE
    );
    assert_eq!(
        code_of(&one_block((&[6], TYPE_I64), vec![], vec![], ret0())),
        E_TYPE_CODE
    );
    assert_eq!(
        code_of(&one_block((&[TYPE_I64], 0), vec![], vec![], ret0())),
        E_TYPE_CODE
    );
    assert_eq!(
        code_of(&one_block((&[TYPE_I64], 8), vec![], vec![], ret0())),
        E_TYPE_CODE
    );
    assert_eq!(code_of(&one_block(I64_TO_I64, vec![7], vec![], ret0())), E_TYPE_CODE);

    let bad_signature = module(
        &[I64_TO_I64],
        &[Func {
            signature: 1,
            locals: vec![],
            blocks: vec![block(vec![], ret(0))],
        }],
        None,
    );
    assert_eq!(code_of(&bad_signature), E_SIGNATURE_INDEX);
}

#[test]
fn imports_and_memories_are_checked_then_refused() {
    let types = types_section(&[I64_TO_I64]);
    let functions = functions_section(&[sum_to_function()]);
    let with = |id: u32, payload: Vec<u8>| {
        container(&[
            (SECTION_TYPES, types.clone()),
            (id, payload),
            (SECTION_FUNCTIONS, functions.clone()),
        ])
    };
    let import = |signature: u32| {
        let mut out = Vec::new();
        put_u32(&mut out, 1);
        put_u32(&mut out, 11);
        put_u32(&mut out, signature);
        put_u32(&mut out, 0);
        out
    };
    // The handle has no allow-list, so a well-formed import is not allowed.
    assert_eq!(code_of(&with(SECTION_IMPORTS, import(0))), E_IMPORT_NOT_ALLOWED);
    assert_eq!(code_of(&with(SECTION_IMPORTS, import(3))), E_SIGNATURE_INDEX);
    let mut no_imports = Vec::new();
    put_u32(&mut no_imports, 0);
    assert!(decode_and_validate(&with(SECTION_IMPORTS, no_imports), &JirLimits::HARD).is_ok());

    let memory = |count: u32, pages: &[(u32, u32)]| {
        let mut out = Vec::new();
        put_u32(&mut out, count);
        for (min_pages, max_pages) in pages {
            put_u32(&mut out, *min_pages);
            put_u32(&mut out, *max_pages);
        }
        out
    };
    assert_eq!(code_of(&with(SECTION_MEMORIES, memory(2, &[(1, 2), (1, 2)]))), E_MEMORY);
    assert_eq!(code_of(&with(SECTION_MEMORIES, memory(1, &[(3, 2)]))), E_MEMORY);
    assert_eq!(code_of(&with(SECTION_MEMORIES, memory(1, &[(1, 2)]))), E_NOT_LOWERED);
    // A sandbox handle accepts the same module, up to the page cap.
    let sandboxed = |pages: &[(u32, u32)]| {
        let bytes = with(SECTION_MEMORIES, memory(1, pages));
        decode_and_validate_with_imports(&bytes, &JirLimits::HARD, true)
            .map(|module| module.memory_pages)
            .map_err(|error| error.code)
    };
    assert_eq!(sandboxed(&[(1, 2)]), Ok(Some(1)));
    assert_eq!(sandboxed(&[(MAX_MEMORY_PAGES, MAX_MEMORY_PAGES)]), Ok(Some(MAX_MEMORY_PAGES)));
    assert_eq!(sandboxed(&[(MAX_MEMORY_PAGES + 1, u32::MAX)]), Err(E_LIMIT));
    assert!(decode_and_validate(&with(SECTION_MEMORIES, memory(0, &[])), &JirLimits::HARD).is_ok());
}

#[test]
fn instruction_rules_each_have_a_rejecting_fixture() {
    let i64_local = || vec![TYPE_I64];
    // Unknown opcode versus a phase-A opcode this seed does not lower.
    assert_eq!(
        code_of(&one_block(I64_TO_I64, i64_local(), vec![vec![0xFF]], ret(0))),
        E_OPCODE
    );
    assert_eq!(
        code_of(&one_block(I64_TO_I64, i64_local(), vec![vec![0x00]], ret(0))),
        E_OPCODE
    );
    // OP_CONST_F32 is no longer frozen at E_NOT_LOWERED: it decodes like the
    // other constants. Its reject fixtures (truncated immediate, wrong
    // register type) live in const_f32_reject_paths_keep_stable_codes.
    // Bit-count and rotate ops require matching i32 or i64 registers.
    for bit_unary in [OP_CLZ, OP_CTZ, OP_POPCNT] {
        assert_eq!(
            code_of(&one_block(
                (&[TYPE_BOOL], TYPE_BOOL),
                vec![TYPE_BOOL],
                vec![op2(bit_unary, 1, 0)],
                ret(1),
            )),
            E_OPERAND_TYPE,
            "unary op 0x{bit_unary:02X} rejects bool"
        );
        assert_eq!(
            code_of(&one_block(I64_TO_I64, vec![TYPE_I64], vec![op2(bit_unary, 0, 1)], ret(0))),
            E_UNDEFINED_REGISTER
        );
        assert_eq!(
            code_of(&one_block(
                I64_TO_I64,
                vec![TYPE_I32],
                vec![const_i32(1, 7), op2(bit_unary, 0, 1)],
                ret(0),
            )),
            E_OPERAND_TYPE,
            "unary op 0x{bit_unary:02X} rejects i32 -> i64 mismatch"
        );
    }
    for rot_op in [OP_ROTL, OP_ROTR] {
        assert_eq!(
            code_of(&one_block(
                I64_TO_I64,
                vec![TYPE_I32],
                vec![const_i32(1, 3), op3(rot_op, 0, 0, 1)],
                ret(0),
            )),
            E_OPERAND_TYPE,
            "rotate op 0x{rot_op:02X} rejects mixed i64/i32"
        );
    }
    // Register index out of range: destination, operand, terminator.
    assert_eq!(
        code_of(&one_block(I64_TO_I64, i64_local(), vec![const_i64(2, 1)], ret(0))),
        E_REGISTER_INDEX
    );
    assert_eq!(
        code_of(&one_block(I64_TO_I64, i64_local(), vec![op3(OP_ADD, 1, 0, 9)], ret(0))),
        E_REGISTER_INDEX
    );
    assert_eq!(
        code_of(&one_block(I64_TO_I64, i64_local(), vec![], ret(2))),
        E_REGISTER_INDEX
    );
    // Operand and result types are exact.
    let bool_local = || vec![TYPE_BOOL];
    assert_eq!(
        code_of(&one_block(I64_TO_I64, bool_local(), vec![const_i64(1, 1)], ret(0))),
        E_OPERAND_TYPE
    );
    assert_eq!(
        code_of(&one_block(I64_TO_I64, i64_local(), vec![const_bool(1, 1)], ret(0))),
        E_OPERAND_TYPE
    );
    assert_eq!(
        code_of(&one_block(I64_TO_I64, bool_local(), vec![copy(1, 0)], ret(0))),
        E_OPERAND_TYPE
    );
    assert_eq!(
        code_of(&one_block(I64_TO_I64, bool_local(), vec![op3(OP_ADD, 1, 0, 0)], ret(0))),
        E_OPERAND_TYPE
    );
    assert_eq!(
        code_of(&one_block(I64_TO_I64, i64_local(), vec![op3(OP_LT_S, 1, 0, 0)], ret(0))),
        E_OPERAND_TYPE
    );
    assert_eq!(
        code_of(&one_block(
            I64_TO_I64,
            vec![TYPE_BOOL, TYPE_BOOL],
            vec![const_bool(1, 1), op3(OP_EQ, 2, 1, 1)],
            ret(0)
        )),
        E_OPERAND_TYPE
    );
    // Immediates.
    assert_eq!(
        code_of(&one_block(I64_TO_I64, bool_local(), vec![const_bool(1, 2)], ret(0))),
        E_IMMEDIATE
    );
    assert_eq!(
        code_of(&one_block(I64_TO_I64, vec![], vec![], vec![TERM_RET, 2])),
        E_IMMEDIATE
    );
}

#[test]
fn control_flow_rules_each_have_a_rejecting_fixture() {
    let function = |locals: Vec<u8>, blocks: Vec<Block>| {
        module(
            &[I64_TO_I64],
            &[Func {
                signature: 0,
                locals,
                blocks,
            }],
            None,
        )
    };
    // No blocks, unknown terminator tag, block index out of range.
    assert_eq!(code_of(&function(vec![], vec![])), E_NO_BLOCKS);
    assert_eq!(
        code_of(&function(vec![], vec![block(vec![], vec![0x09])])),
        E_TERMINATOR
    );
    assert_eq!(
        code_of(&function(vec![], vec![block(vec![], vec![0x00])])),
        E_TERMINATOR
    );
    assert_eq!(code_of(&function(vec![], vec![block(vec![], jump(1))])), E_BLOCK_INDEX);
    assert_eq!(
        code_of(&function(
            vec![TYPE_BOOL],
            vec![block(vec![const_bool(1, 1)], branch(1, 0, 4))]
        )),
        E_BLOCK_INDEX
    );
    assert_eq!(
        code_of(&function(vec![], vec![block(vec![], switch(0, &[(1, 0)], 2))])),
        E_BLOCK_INDEX
    );
    assert_eq!(
        code_of(&function(vec![], vec![block(vec![], switch(0, &[(1, 3)], 0))])),
        E_BLOCK_INDEX
    );
    // Branch condition must be bool, switch discriminant must be i64.
    assert_eq!(
        code_of(&function(vec![], vec![block(vec![], branch(0, 0, 0))])),
        E_OPERAND_TYPE
    );
    assert_eq!(
        code_of(&function(
            vec![TYPE_BOOL],
            vec![block(vec![const_bool(1, 0)], switch(1, &[], 0))]
        )),
        E_OPERAND_TYPE
    );
    assert_eq!(
        code_of(&function(vec![], vec![block(vec![], switch(0, &[(4, 0), (4, 0)], 0))])),
        E_SWITCH_DUPLICATE
    );
    assert_eq!(code_of(&function(vec![], vec![block(vec![], trap(0))])), E_TRAP_CODE);
    // Return type.
    assert_eq!(
        code_of(&function(vec![], vec![block(vec![], ret_unit())])),
        E_RETURN_TYPE
    );
    assert_eq!(
        code_of(&function(vec![TYPE_BOOL], vec![block(vec![const_bool(1, 1)], ret(1))])),
        E_RETURN_TYPE
    );
    assert_eq!(
        code_of(&one_block((&[TYPE_I64], TYPE_UNIT), vec![], vec![], ret(0))),
        E_RETURN_TYPE
    );
}

#[test]
fn a_register_must_be_defined_on_every_path_before_it_is_read() {
    let function = |locals: Vec<u8>, blocks: Vec<Block>| {
        module(
            &[I64_TO_I64],
            &[Func {
                signature: 0,
                locals,
                blocks,
            }],
            None,
        )
    };
    // Straight-line read of a local that was never written.
    assert_eq!(
        code_of(&function(vec![TYPE_I64], vec![block(vec![], ret(1))])),
        E_UNDEFINED_REGISTER
    );
    assert_eq!(
        code_of(&function(
            vec![TYPE_I64, TYPE_I64],
            vec![block(vec![op3(OP_ADD, 1, 0, 2)], ret(1))]
        )),
        E_UNDEFINED_REGISTER
    );
    // r2 is written on the then-path only and read at the join.
    let one_path = |define_on_else: bool| {
        let else_insts = if define_on_else { vec![const_i64(2, 8)] } else { vec![] };
        function(
            vec![TYPE_BOOL, TYPE_I64, TYPE_I64],
            vec![
                block(vec![const_i64(3, 0), op3(OP_LT_S, 1, 0, 3)], branch(1, 1, 2)),
                block(vec![const_i64(2, 7)], jump(3)),
                block(else_insts, jump(3)),
                block(vec![], ret(2)),
            ],
        )
    };
    assert_eq!(code_of(&one_path(false)), E_UNDEFINED_REGISTER);
    assert!(decode_and_validate(&one_path(true), &JirLimits::HARD).is_ok());
    // A loop whose back edge defines the register does not make the first
    // iteration's read defined.
    let loop_read = function(
        vec![TYPE_I64, TYPE_BOOL],
        vec![
            block(vec![], jump(1)),
            block(vec![op3(OP_LT_S, 2, 1, 0)], branch(2, 2, 3)),
            block(vec![const_i64(1, 1)], jump(1)),
            block(vec![], ret(0)),
        ],
    );
    assert_eq!(code_of(&loop_read), E_UNDEFINED_REGISTER);
    // The branch condition itself.
    assert_eq!(
        code_of(&function(vec![TYPE_BOOL], vec![block(vec![], branch(1, 0, 0))])),
        E_UNDEFINED_REGISTER
    );
}

#[test]
fn evidence_rules_each_have_a_rejecting_fixture() {
    assert_eq!(code_of(&sum_to_module(Some(&[]))), E_EVIDENCE);
    assert_eq!(code_of(&sum_to_module(Some(&[1, 1]))), E_EVIDENCE);
    let mut padded = sum_to_module(Some(&[1, 1]));
    let position = padded.len() - 6;
    padded[position] = 1;
    assert_eq!(code_of(&padded), E_SECTION_LENGTH);
    assert_eq!(code_of(&sum_to_module(Some(&[2]))), E_EVIDENCE);
    let mut count_two = sum_to_module(Some(&[1]));
    let position = count_two.len() - 5;
    count_two[position] = 2;
    assert_eq!(code_of(&count_two), E_EVIDENCE);
}

#[test]
fn types_this_seed_does_not_lower_are_reported_as_not_lowered() {
    let ret0 = || ret(0);
    // f32 signature parameters/results stay frozen: the uniform-i64 call
    // boundary does not carry f32 yet. f32 registers themselves are lowered
    // (see const_f32_decodes_validates_and_lowers_to_f32_mir).
    assert_eq!(
        code_of(&one_block((&[TYPE_F32], TYPE_F32), vec![], vec![], ret0())),
        E_NOT_LOWERED
    );
    assert_eq!(
        code_of(&one_block((&[TYPE_I64], TYPE_F32), vec![TYPE_F32], vec![const_f32(1, 1.0)], ret(1))),
        E_NOT_LOWERED
    );
}

#[test]
fn const_f32_decodes_validates_and_lowers_to_f32_mir() {
    // r0 = n (i64), r1 = 0.1f32 constant, r2 = copy of r1; the i64 -> i64
    // signature keeps the frozen f32 call boundary out of this fixture.
    let bytes = one_block(
        I64_TO_I64,
        vec![TYPE_F32, TYPE_F32],
        vec![const_f32(1, 0.1), copy(2, 1)],
        ret(0),
    );
    let module = decode_and_validate(&bytes, &JirLimits::HARD).expect("f32 const module must validate");
    let (mir, _) = lower_module(&module, 700);
    let func = &mir.functions[0];
    for name in ["r1", "r2"] {
        let local = func
            .locals
            .iter()
            .find(|l| l.name == name)
            .unwrap_or_else(|| panic!("missing local {name}"));
        assert_eq!(local.ty, TypeId::F32, "local {name}");
    }
    let insts: Vec<&MirInst> = func.blocks.iter().flat_map(|b| &b.instructions).collect();
    // The constant is the exact f64 widening of the f32 bits...
    let widened = f32::from_bits(0.1f32.to_bits()) as f64;
    assert!(
        insts.iter().any(|inst| matches!(inst, MirInst::ConstFloat { value, .. } if *value == widened)),
        "expected ConstFloat of the exact f32 widening"
    );
    // ...narrowed back to F32 by one cast before the register store.
    assert!(
        insts.iter().any(|inst| matches!(
            inst,
            MirInst::Cast { from_ty: TypeId::F64, to_ty: TypeId::F32, .. }
        )),
        "expected one F64 -> F32 cast"
    );
}

#[test]
fn const_f32_reject_paths_keep_stable_codes() {
    // Truncated operand: one immediate byte short decodes as E_TRUNCATED,
    // exactly like a cut inside an OP_CONST_F64 immediate.
    let mut truncated = const_f32(1, 1.0);
    truncated.pop();
    let mut reader = Reader::new(&truncated);
    assert_eq!(
        decode_instruction(&mut reader, JirLimits::HARD.max_registers)
            .expect_err("truncated f32 immediate must be refused")
            .code,
        E_TRUNCATED
    );
    // Invalid operand: an f32 constant into a non-f32 register.
    assert_eq!(
        code_of(&one_block(I64_TO_I64, vec![TYPE_I64], vec![const_f32(1, 1.0)], ret(0))),
        E_OPERAND_TYPE
    );
}

#[test]
fn declared_limits_are_enforced_and_can_only_be_lowered() {
    let limits = |functions: u32, blocks: u32, instructions: u32, registers: u32| {
        let mut blob = Vec::new();
        for value in [functions, blocks, instructions, registers] {
            put_u32(&mut blob, value);
        }
        blob
    };
    let bytes = sum_to_module(None);
    let refused = |blob: Vec<u8>| {
        let limits = JirLimits::decode(&blob).expect("well-formed limits");
        decode_and_validate(&bytes, &limits).expect_err("over the cap").code
    };
    // sum_to charges: 1 function, 5 lowered blocks (4 + the prologue), 10
    // instruction units (6 instructions + 4 locals), 5 registers.
    assert!(decode_and_validate(&bytes, &JirLimits::decode(&limits(1, 5, 10, 5)).unwrap()).is_ok());
    assert_eq!(refused(limits(0, 5, 10, 5)), E_LIMIT);
    assert_eq!(refused(limits(1, 4, 10, 5)), E_LIMIT);
    assert_eq!(refused(limits(1, 5, 9, 5)), E_LIMIT);
    assert_eq!(refused(limits(1, 5, 10, 4)), E_LIMIT);

    assert_eq!(JirLimits::decode(&[]), Ok(JirLimits::HARD));
    assert_eq!(JirLimits::decode(&[0; 15]).expect_err("length").code, E_LIMITS_BLOB);
    assert_eq!(
        JirLimits::decode(&limits(JirLimits::HARD.max_functions + 1, 1, 1, 1))
            .expect_err("hard cap")
            .code,
        E_LIMITS_BLOB
    );

    let handle = new_handle();
    let through_entry = compile_ir(handle, 1, &bytes, &limits(1, 4, 10, 5)).expect("valid handle");
    assert_eq!(through_entry.expect_err("over the cap").code, E_LIMIT);
    assert_eq!(ir_function_count(handle, 1), -1);
    jit_native::cleanup_handle(handle);
}

// --- extern surface ---------------------------------------------------------

fn byte_values(bytes: &[u8]) -> Value {
    Value::array(
        bytes
            .iter()
            .map(|byte| Value::Int(i64::from(*byte)))
            .collect::<Vec<Value>>(),
    )
}

fn int_values(values: &[i64]) -> Value {
    Value::array(values.iter().map(|value| Value::Int(*value)).collect::<Vec<Value>>())
}

fn as_int(value: Value) -> i64 {
    match value {
        Value::Int(value) => value,
        other => panic!("expected an integer, got {other:?}"),
    }
}

fn as_text(value: Value) -> String {
    match value {
        Value::Str(text) => text.as_str().to_string(),
        other => panic!("expected text, got {other:?}"),
    }
}

fn as_ints(value: Value) -> Vec<i64> {
    let Value::Array(items) = value else {
        panic!("expected an array");
    };
    items
        .as_slice()
        .iter()
        .map(|item| match item {
            Value::Int(value) => *value,
            other => panic!("expected an integer, got {other:?}"),
        })
        .collect()
}

#[test]
fn the_externs_compile_call_and_report_evidence() {
    let handle = new_handle();
    let module_bytes = byte_values(&sum_to_module(Some(&[EVIDENCE_ENTRY_COUNTER])));
    let compiled = compile_ir_extern(
        true,
        &[
            Value::Int(handle),
            Value::Int(7),
            module_bytes.clone(),
            byte_values(&[]),
        ],
    )
    .expect("compile extern");
    assert_eq!(as_text(compiled), "");
    assert_eq!(
        as_int(rt_jit_ir_function_count(&[Value::Int(handle), Value::Int(7)]).expect("count extern")),
        1
    );
    let desc = byte_values(&[TYPE_I64, TYPE_I64]);
    for _ in 0..4 {
        let result = rt_jit_call_desc(&[
            Value::Int(handle),
            Value::Int(7),
            Value::Int(0),
            desc.clone(),
            int_values(&[100]),
        ])
        .expect("call extern");
        assert_eq!(as_ints(result), vec![0, 5050]);
    }
    assert_eq!(
        as_int(rt_jit_entry_count(&[Value::Int(handle), Value::Int(7), Value::Int(0)]).expect("evidence extern")),
        4
    );

    let again = compile_ir_extern(
        true,
        &[Value::Int(handle), Value::Int(7), module_bytes, byte_values(&[])],
    )
    .expect("compile extern");
    assert_eq!(
        as_text(again),
        "E-JIR-040: module id 7 is already compiled on this handle"
    );
    jit_native::cleanup_handle(handle);
}

#[test]
fn the_externs_reject_malformed_arguments_and_unknown_handles() {
    assert!(rt_jit_compile_ir(&[]).is_err());
    assert!(rt_jit_compile_ir(&[Value::Int(1), Value::Int(1), Value::Int(0), byte_values(&[])]).is_err());
    assert!(compile_ir_extern(
        true,
        &[
            Value::Int(i64::MAX),
            Value::Int(1),
            byte_values(&sum_to_module(None)),
            byte_values(&[])
        ]
    )
    .is_err());
    assert!(rt_jit_call_desc(&[
        Value::Int(1),
        Value::Int(1),
        Value::Int(0),
        byte_values(&[]),
        Value::Int(0)
    ])
    .is_err());
    assert!(rt_jit_entry_count(&[Value::Int(i64::MAX), Value::Int(1), Value::Int(0)]).is_err());
    assert!(rt_jit_ir_function_count(&[Value::Int(1)]).is_err());
}

// --- review round: switch values, lowered-size caps, unfuelled gate ---------

#[test]
fn a_switch_dispatches_on_negative_and_extreme_case_values() {
    let handle = new_handle();
    let arm = |value: i64| block(vec![const_i64(1, value)], ret(1));
    // Negative cases cannot use the backend's jump-table path.
    let mixed = Func {
        signature: 0,
        locals: vec![TYPE_I64],
        blocks: vec![
            block(vec![], switch(0, &[(-1, 1), (i64::MIN, 2), (i64::MAX, 3), (0, 4)], 5)),
            arm(11),
            arm(22),
            arm(33),
            arm(44),
            arm(99),
        ],
    };
    let non_negative = Func {
        signature: 0,
        locals: vec![TYPE_I64],
        blocks: vec![
            block(vec![], switch(0, &[(i64::MAX, 1), (0, 2), (1, 3)], 4)),
            arm(33),
            arm(44),
            arm(55),
            arm(99),
        ],
    };
    assert_eq!(
        compile(handle, 1, &module(&[I64_TO_I64], &[mixed, non_negative], None)),
        Ok(())
    );
    let desc = [TYPE_I64, TYPE_I64];
    for (input, want) in [
        (-1, 11),
        (i64::MIN, 22),
        (i64::MAX, 33),
        (0, 44),
        (1, 99),
        (-2, 99),
        (i64::MIN + 1, 99),
    ] {
        assert_eq!(
            call(handle, 1, 0, &desc, &[input]),
            (0, want),
            "mixed switch on {input}"
        );
    }
    for (input, want) in [(i64::MAX, 33), (0, 44), (1, 55), (-1, 99), (i64::MIN, 99), (2, 99)] {
        assert_eq!(
            call(handle, 1, 1, &desc, &[input]),
            (0, want),
            "non-negative switch on {input}"
        );
    }
    jit_native::cleanup_handle(handle);
}

fn repeated(op: u8, count: usize) -> Func {
    Func {
        signature: 0,
        locals: vec![TYPE_I64],
        blocks: vec![block((0..count).map(|_| op3(op, 1, 0, 0)).collect(), ret(1))],
    }
}

#[test]
fn the_block_cap_charges_what_lowering_produces() {
    // One JIR block, but every div_s lowers to three more MIR blocks.
    let bytes = module(&[I64_TO_I64], &[repeated(OP_DIV_S, 4000)], None);
    assert_eq!(code_of(&bytes), E_LIMIT);
    // 1 prologue + 1 block + 3 * 1364 + 2 trap blocks = 4096: exactly at the cap.
    let at_cap = module(&[I64_TO_I64], &[repeated(OP_DIV_S, 1364)], None);
    assert!(decode_and_validate(&at_cap, &JirLimits::HARD).is_ok());
    let over = module(&[I64_TO_I64], &[repeated(OP_DIV_S, 1365)], None);
    assert_eq!(code_of(&over), E_LIMIT);
}

#[test]
fn the_predicted_lowered_block_count_is_what_lowering_produces() {
    let negative_switch = Func {
        signature: 0,
        locals: vec![TYPE_I64],
        blocks: vec![
            block(vec![], switch(0, &[(-1, 1), (-2, 1), (7, 1)], 1)),
            block(vec![op3(OP_REM_U, 1, 0, 0), op3(OP_DIV_S, 1, 0, 0)], ret(1)),
            block(vec![], trap(77)),
            block(vec![], trap(77)),
            block(vec![], trap(1)),
        ],
    };
    let functions = vec![
        sum_to_function(),
        repeated(OP_DIV_S, 3),
        repeated(OP_DIV_U, 2),
        negative_switch,
    ];
    let decoded =
        decode_and_validate(&module(&[I64_TO_I64], &functions, None), &JirLimits::HARD).expect("valid module");
    let (mir, _) = lower_module(&decoded, 0);
    for (index, function) in decoded.functions.iter().enumerate() {
        assert_eq!(
            lowered_block_count(function) as usize,
            mir.functions[index].blocks.len(),
            "function {index}"
        );
    }
}

#[test]
fn block_and_instruction_caps_are_module_totals() {
    let limits = |functions: u32, blocks: u32, instructions: u32, registers: u32| {
        let mut blob = Vec::new();
        for value in [functions, blocks, instructions, registers] {
            put_u32(&mut blob, value);
        }
        JirLimits::decode(&blob).expect("well-formed limits")
    };
    // Two sum_to functions charge 10 lowered blocks and 20 instruction units.
    let two = module(&[I64_TO_I64], &[sum_to_function(), sum_to_function()], None);
    assert!(decode_and_validate(&two, &limits(2, 10, 20, 5)).is_ok());
    assert_eq!(
        decode_and_validate(&two, &limits(2, 9, 20, 5))
            .expect_err("blocks")
            .code,
        E_LIMIT
    );
    assert_eq!(
        decode_and_validate(&two, &limits(2, 10, 19, 5))
            .expect_err("instructions")
            .code,
        E_LIMIT
    );
}

/// Worst cases the hard caps admit. The bound is loose because this also runs
/// in unoptimised test builds; the measured release figures are in the PR.
#[test]
fn modules_at_the_hard_caps_compile_in_bounded_time() {
    let cases: Vec<(&str, Vec<Func>)> = vec![
        ("1364 div_s (4096 lowered blocks)", vec![repeated(OP_DIV_S, 1364)]),
        ("65535 add", vec![repeated(OP_ADD, 65535)]),
        (
            "1024 functions sharing the caps",
            (0..1024).map(|_| repeated(OP_ADD, 62)).collect(),
        ),
    ];
    for (name, functions) in cases {
        let bytes = module(&[I64_TO_I64], &functions, None);
        let handle = new_handle();
        let started = std::time::Instant::now();
        assert_eq!(compile(handle, 1, &bytes), Ok(()), "{name}");
        let elapsed = started.elapsed();
        eprintln!("jir-cap-timing: {name}: {} bytes, {:?}", bytes.len(), elapsed);
        assert!(elapsed.as_secs() < 20, "{name} took {elapsed:?}");
        assert_eq!(call(handle, 1, 0, &[TYPE_I64, TYPE_I64], &[3]).0, 0, "{name}");
        jit_native::cleanup_handle(handle);
    }
}

#[test]
fn the_extern_refuses_to_compile_while_the_entry_has_no_fuel() {
    let handle = new_handle();
    let args = [
        Value::Int(handle),
        Value::Int(1),
        byte_values(&sum_to_module(None)),
        byte_values(&[]),
    ];
    let refused = compile_ir_extern(false, &args).expect("extern");
    assert_eq!(
        as_text(refused),
        "E-JIR-060: the IR entry has no fuel; set SIMPLE_JIT_IR_UNFUELLED=1 to enable it"
    );
    assert_eq!(ir_function_count(handle, 1), -1, "nothing was compiled");
    assert_eq!(as_text(compile_ir_extern(true, &args).expect("extern")), "");
    assert_eq!(ir_function_count(handle, 1), 1);
    jit_native::cleanup_handle(handle);
}

/// Scaling beyond the caps, to show where compile time goes. Not a pass/fail
/// test: `cargo test --release ... measure_ -- --ignored --nocapture`.
#[test]
#[ignore = "measurement only"]
fn measure_compile_time_beyond_the_caps() {
    use crate::codegen::local_execution::{JitBackend, LocalExecutionManager};
    let unlimited = JirLimits {
        max_functions: 1024,
        max_blocks: u32::MAX,
        max_instructions: u32::MAX,
        max_registers: 1024,
    };
    for (op, name) in [(OP_ADD, "add"), (OP_DIV_S, "div_s")] {
        for count in [1_000usize, 4_000, 16_000, 65_535] {
            let bytes = module(&[I64_TO_I64], &[repeated(op, count)], None);
            let started = std::time::Instant::now();
            let decoded = decode_and_validate(&bytes, &unlimited).expect("valid module");
            let validated = started.elapsed();
            let (mir, _) = lower_module(&decoded, 0);
            let lowered = started.elapsed();
            let mut em = LocalExecutionManager::new(JitBackend::Cranelift).expect("JIT");
            em.compile_module(&mir).expect("compile");
            let compiled = started.elapsed();
            eprintln!(
                "jir-scaling: {count} x {name}: {} MIR blocks, validate {:?}, lower {:?}, codegen {:?}",
                mir.functions[0].blocks.len(),
                validated,
                lowered - validated,
                compiled - lowered
            );
        }
    }
}

// --- rem_s guard ------------------------------------------------------------

/// `INT64_MIN % -1` faults a raw x86_64 `idiv`. The lowering answers `x % -1`
/// with 0 itself instead of relying on the backend's `Mod` select, so the
/// guard holds for any backend this MIR reaches. The oracle test cannot tell
/// the two apart on an aarch64 host, where `srem` never faults; this checks
/// the shape of the lowered code instead.
#[test]
fn rem_s_by_minus_one_is_answered_by_the_lowering() {
    let decoded = decode_and_validate(
        &module(&[I64_I64_TO_I64], &[binary_function(OP_REM_S)], None),
        &JirLimits::HARD,
    )
    .expect("valid module");
    let (mir, _) = lower_module(&decoded, 0);
    let function = &mir.functions[0];
    let minus_one = function
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|inst| matches!(inst, MirInst::ConstInt { value: -1, .. }))
        .count();
    assert_eq!(minus_one, 1, "one compare against -1 before the remainder");
    // The block that stores 0 for a -1 divisor never reaches a Mod.
    let guarded = function.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| matches!(i, MirInst::ConstInt { value: 0, .. }))
            && b.instructions.iter().any(|i| matches!(i, MirInst::Store { .. }))
            && !b
                .instructions
                .iter()
                .any(|i| matches!(i, MirInst::BinOp { op: BinOp::Mod, .. }))
            && matches!(b.terminator, Terminator::Jump(_))
    });
    assert!(guarded, "a -1 divisor takes a branch that stores 0");
    assert_eq!(
        lowered_block_count(&decoded.functions[0]) as usize,
        function.blocks.len()
    );
    let handle = new_handle();
    assert_eq!(
        compile(
            handle,
            1,
            &module(&[I64_I64_TO_I64], &[binary_function(OP_REM_S)], None)
        ),
        Ok(())
    );
    let desc = [TYPE_I64, TYPE_I64, TYPE_I64];
    for (a, b, want) in [(i64::MIN, -1, 0), (7, -1, 0), (-7, 2, -1), (7, 3, 1), (i64::MIN, 3, -2)] {
        assert_eq!(call(handle, 1, 0, &desc, &[a, b]), (0, want), "{a} % {b}");
    }
    jit_native::cleanup_handle(handle);
}

// --- fuzz: malformed containers through the whole entry ---------------------

/// Mutations of a valid module, each fed through `compile_ir` (decode,
/// validate, lower, codegen). A malformed container must be refused by a
/// validation code; one that still validates must compile. `E-JIR-050` is a
/// caught codegen panic, which a `panic = "abort"` seed would turn into a
/// host abort, so it fails this test either way.
#[test]
fn malformed_containers_are_refused_by_validation_never_by_a_codegen_panic() {
    let good = sum_to_module(Some(&[EVIDENCE_ENTRY_COUNTER]));
    let mut cases: Vec<(String, Vec<u8>)> = Vec::new();
    // Truncations.
    for length in [
        0usize,
        1,
        4,
        8,
        16,
        JIR_HEADER_LEN - 1,
        JIR_HEADER_LEN,
        JIR_HEADER_LEN + 3,
        good.len() / 2,
        good.len() - 1,
    ] {
        cases.push((format!("truncated to {length}"), good[..length].to_vec()));
    }
    // Header fields: total length, section count, version, magic.
    let mut patched = |name: &str, at: usize, bytes: &[u8]| {
        let mut out = good.clone();
        out[at..at + bytes.len()].copy_from_slice(bytes);
        cases.push((name.to_string(), out));
    };
    patched("total length u32::MAX", 36, &u32::MAX.to_le_bytes());
    patched("total length 0", 36, &0u32.to_le_bytes());
    patched("section count u32::MAX", 32, &u32::MAX.to_le_bytes());
    patched("version 2", 4, &2u32.to_le_bytes());
    patched("bad magic", 0, b"XJIR");
    // Huge counts inside sections.
    let huge_types = container(&[(SECTION_TYPES, u32::MAX.to_le_bytes().to_vec())]);
    cases.push(("type count u32::MAX".into(), huge_types));
    let mut huge_params = Vec::new();
    put_u32(&mut huge_params, 1);
    put_u32(&mut huge_params, u32::MAX);
    cases.push((
        "param count u32::MAX".into(),
        container(&[(SECTION_TYPES, huge_params)]),
    ));
    let mut huge_functions = types_section(&[I64_TO_I64]);
    cases.push((
        "function count u32::MAX".into(),
        container(&[
            (SECTION_TYPES, huge_functions),
            (SECTION_FUNCTIONS, u32::MAX.to_le_bytes().to_vec()),
        ]),
    ));
    let huge_locals = Func {
        signature: 0,
        locals: vec![],
        blocks: vec![],
    };
    let mut section = functions_section(&[huge_locals]);
    section[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
    cases.push((
        "local count u32::MAX".into(),
        container(&[
            (SECTION_TYPES, types_section(&[I64_TO_I64])),
            (SECTION_FUNCTIONS, section),
        ]),
    ));
    cases.push((
        "switch case count u32::MAX".into(),
        one_block(I64_TO_I64, vec![], vec![], {
            let mut term = switch(0, &[], 0);
            let len = term.len();
            term[len - 8..len - 4].copy_from_slice(&u32::MAX.to_le_bytes());
            term
        }),
    ));
    // Bad indices.
    cases.push((
        "signature index 9".into(),
        module(
            &[I64_TO_I64],
            &[Func {
                signature: 9,
                locals: vec![],
                blocks: vec![block(vec![], ret(0))],
            }],
            None,
        ),
    ));
    cases.push((
        "register 99 read".into(),
        one_block(I64_TO_I64, vec![TYPE_I64], vec![op3(OP_ADD, 1, 0, 99)], ret(1)),
    ));
    cases.push((
        "register 99 written".into(),
        one_block(I64_TO_I64, vec![], vec![const_i64(99, 1)], ret(0)),
    ));
    cases.push((
        "return register 99".into(),
        one_block(I64_TO_I64, vec![], vec![], ret(99)),
    ));
    cases.push(("jump to block 7".into(), one_block(I64_TO_I64, vec![], vec![], jump(7))));
    cases.push((
        "branch to block 7".into(),
        one_block(I64_TO_I64, vec![TYPE_BOOL], vec![const_bool(1, 1)], branch(1, 7, 0)),
    ));
    cases.push((
        "switch target 7".into(),
        one_block(I64_TO_I64, vec![], vec![], switch(0, &[(-1, 7)], 0)),
    ));
    cases.push((
        "switch default 7".into(),
        one_block(I64_TO_I64, vec![], vec![], switch(0, &[(1, 0)], 7)),
    ));
    cases.push((
        "unknown opcode".into(),
        one_block(I64_TO_I64, vec![TYPE_I64], vec![op3(0xEE, 1, 0, 0)], ret(1)),
    ));
    cases.push((
        "unknown terminator".into(),
        one_block(I64_TO_I64, vec![], vec![], vec![0xEE]),
    ));
    cases.push((
        "unknown type code".into(),
        one_block((&[0xEE], TYPE_I64), vec![], vec![], ret(0)),
    ));
    cases.push(("unknown section id".into(), container(&[(0xEE, vec![0; 4])])));
    // Type mismatches.
    cases.push((
        "branch on an i64".into(),
        one_block(I64_TO_I64, vec![], vec![], branch(0, 0, 0)),
    ));
    cases.push((
        "add of a bool".into(),
        one_block(
            I64_TO_I64,
            vec![TYPE_BOOL, TYPE_I64],
            vec![const_bool(1, 1), op3(OP_ADD, 2, 0, 1)],
            ret(2),
        ),
    ));
    cases.push((
        "return a bool from an i64 function".into(),
        one_block(I64_TO_I64, vec![TYPE_BOOL], vec![const_bool(1, 0)], ret(1)),
    ));
    cases.push((
        "unit return from an i64 function".into(),
        one_block(I64_TO_I64, vec![], vec![], ret_unit()),
    ));
    cases.push((
        "switch on a bool".into(),
        one_block(
            I64_TO_I64,
            vec![TYPE_BOOL],
            vec![const_bool(1, 0)],
            switch(1, &[(0, 0)], 0),
        ),
    ));
    cases.push((
        "compare into an i64".into(),
        one_block(I64_TO_I64, vec![TYPE_I64], vec![op3(OP_LT_S, 1, 0, 0)], ret(1)),
    ));
    cases.push((
        "read before write".into(),
        one_block(I64_TO_I64, vec![TYPE_I64], vec![], ret(1)),
    ));
    cases.push((
        "duplicate switch case".into(),
        one_block(I64_TO_I64, vec![], vec![], switch(0, &[(-1, 0), (-1, 0)], 0)),
    ));
    // Trailing garbage after a valid module.
    let mut trailing = good.clone();
    trailing.extend_from_slice(&[0xAB; 7]);
    cases.push(("trailing bytes".into(), trailing));

    assert!(cases.len() >= 36, "{} cases", cases.len());
    for (name, bytes) in &cases {
        let handle = new_handle();
        let outcome = compile(handle, 1, bytes);
        jit_native::cleanup_handle(handle);
        let error = outcome.expect_err(name);
        assert!(
            error.code != E_CODEGEN && error.code != E_NOT_LOWERED,
            "{name}: refused by {} ({}), not by validation",
            error.code,
            error.detail
        );
    }

    // Single-byte corruptions: refused by validation, or compiled.
    let mut compiled = 0;
    for index in 0..good.len() {
        for replacement in [0x00u8, 0x01, 0x7F, 0x80, 0xFF] {
            if good[index] == replacement {
                continue;
            }
            let mut corrupted = good.clone();
            corrupted[index] = replacement;
            let handle = new_handle();
            let outcome = compile(handle, 1, &corrupted);
            jit_native::cleanup_handle(handle);
            match outcome {
                Ok(()) => compiled += 1,
                Err(error) => assert!(
                    error.code != E_CODEGEN,
                    "byte {index} = {replacement:#04x}: codegen refused it: {}",
                    error.detail
                ),
            }
        }
    }
    eprintln!(
        "jir-fuzz: {} malformed containers refused; {compiled} single-byte corruptions still valid and compiled",
        cases.len()
    );
}

/// Past the caps, 16,000 `div_s` lower to 48,004 MIR blocks. The shared
/// Past the caps, 16,000 `div_s` lower to 48,004 MIR blocks (and 80,004
/// Cranelift blocks once hosted zero-divisor checks are emitted). The shared
/// cold-outline pass skips its DFS before O(1) filters, and
/// `BlockVisitOrder::maybe_anchor_var` bounds the RPO distance of never-reassigned
/// parameter/local SSA definitions to `<= 128` blocks so Cranelift's verifier
/// (`DominatorTree::block_dominates`) runs in linear time instead of O(B^2).
#[test]
#[cfg_attr(debug_assertions, ignore = "wall-clock bound measured in release builds")]
fn a_long_chain_of_checked_divisions_skips_the_quadratic_outline_walk() {
    use crate::codegen::execution_manager::ExecutionManager;
    use crate::codegen::local_execution::{JitBackend, LocalExecutionManager};
    let unlimited = JirLimits {
        max_functions: 1,
        max_blocks: u32::MAX,
        max_instructions: u32::MAX,
        max_registers: 2,
    };
    let bytes = module(&[I64_TO_I64], &[repeated(OP_DIV_S, 16_000)], None);
    let decoded = decode_and_validate(&bytes, &unlimited).expect("valid module");
    let started = std::time::Instant::now();
    let (mir, compiled) = lower_module(&decoded, 0);
    let mut em = LocalExecutionManager::new(JitBackend::Cranelift).expect("JIT");
    em.compile_module(&mir).expect("compile");
    let elapsed = started.elapsed();
    eprintln!("jir-chain: 16000 x div_s: {elapsed:?}");
    assert!(elapsed.as_secs() < 25, "16,000 div_s took {elapsed:?}");
    let sym = &compiled.functions[0].symbol;
    assert_eq!(em.execute(sym, &[42]).expect("exec 42"), 1);
    assert_eq!(em.execute(&compiled.trap_take, &[]).expect("trap_take"), 0);
    assert_eq!(em.execute(sym, &[0]).expect("exec 0"), 0);
    assert_eq!(
        em.execute(&compiled.trap_take, &[]).expect("trap_take div0"),
        i64::from(TRAP_DIV_BY_ZERO)
    );
}

#[test]
fn periodic_ssa_anchoring_preserves_i32_and_f64_values_past_128_blocks() {
    use crate::codegen::execution_manager::ExecutionManager;
    use crate::codegen::local_execution::{JitBackend, LocalExecutionManager};
    let unlimited = JirLimits {
        max_functions: 2,
        max_blocks: u32::MAX,
        max_instructions: u32::MAX,
        max_registers: 4,
    };
    let i32_chain = Func {
        signature: 0,
        locals: vec![TYPE_I32],
        blocks: vec![block((0..300).map(|_| op3(OP_DIV_S, 1, 0, 0)).collect(), ret(1))],
    };
    // f64 chain across > 200 explicit branch blocks so F64 bitcast anchoring fires too.
    let mut f64_blocks = Vec::with_capacity(210);
    f64_blocks.push(block(vec![copy(1, 0), const_bool(2, 1)], jump(1)));
    for idx in 1..205u32 {
        f64_blocks.push(block(
            vec![op3(OP_FDIV, 1, 0, 0)],
            branch(2, idx + 1, idx + 1),
        ));
    }
    f64_blocks.push(block(vec![op3(OP_FADD, 1, 1, 0)], ret(1)));
    let f64_chain = Func {
        signature: 1,
        locals: vec![TYPE_F64, TYPE_BOOL],
        blocks: f64_blocks,
    };
    let bytes = module(
        &[(&[TYPE_I32], TYPE_I32), (&[TYPE_F64], TYPE_F64)],
        &[i32_chain, f64_chain],
        None,
    );
    let decoded = decode_and_validate(&bytes, &unlimited).expect("valid module");
    let (mir, compiled) = lower_module(&decoded, 1);
    let mut em = LocalExecutionManager::new(JitBackend::Cranelift).expect("JIT");
    em.compile_module(&mir).expect("compile");
    assert_eq!(em.execute(&compiled.functions[0].symbol, &[-17]).expect("i32 exec"), 1);
    let arg_bits = 2.5f64.to_bits() as i64;
    let out_bits = em.execute(&compiled.functions[1].symbol, &[arg_bits]).expect("f64 exec") as u64;
    assert_eq!(f64::from_bits(out_bits), 3.5);
}

// --- Phase A numeric/control/call + fuelled sandbox tests -------------------

struct TestHost {
    env: crate::value::Env,
    functions: std::collections::HashMap<String, std::sync::Arc<simple_parser::ast::FunctionDef>>,
    classes: std::collections::HashMap<String, std::sync::Arc<simple_parser::ast::ClassDef>>,
    enums: std::collections::HashMap<String, std::sync::Arc<simple_parser::ast::EnumDef>>,
    impl_methods: std::collections::HashMap<String, Vec<std::sync::Arc<simple_parser::ast::FunctionDef>>>,
}

impl TestHost {
    fn new(source: &str) -> Self {
        let mut functions = std::collections::HashMap::new();
        if !source.is_empty() {
            let module = simple_parser::Parser::new(source).parse().expect("host source parses");
            for item in module.items {
                if let simple_parser::ast::Node::Function(f) = item {
                    functions.insert(f.name.clone(), std::sync::Arc::new(f));
                }
            }
        }
        Self {
            env: crate::value::Env::new(),
            functions,
            classes: std::collections::HashMap::new(),
            enums: std::collections::HashMap::new(),
            impl_methods: std::collections::HashMap::new(),
        }
    }

    fn invoke(&mut self, handle: i64, name: &str) -> i64 {
        let Value::Int(status) = jit_sandbox_native::rt_jit_sandbox_invoke(
            &[Value::Int(handle), Value::text(name)],
            &mut self.env,
            &mut self.functions,
            &mut self.classes,
            &self.enums,
            &self.impl_methods,
        )
        .expect("invoke")
        else {
            panic!("status must be int");
        };
        status
    }
}

fn sandbox_error_text(handle: i64) -> String {
    match jit_sandbox_native::rt_jit_sandbox_error(&[Value::Int(handle)]).expect("error") {
        Value::Str(s) => s.as_str().to_string(),
        other => panic!("{other:?}"),
    }
}

fn sandbox_steps_used(handle: i64) -> i64 {
    match jit_sandbox_native::rt_jit_sandbox_steps_used(&[Value::Int(handle)]).expect("steps_used") {
        Value::Int(v) => v,
        other => panic!("{other:?}"),
    }
}

fn sandbox_set_budget(handle: i64, steps: i64, micros: i64) {
    jit_sandbox_native::rt_jit_sandbox_set_budget(&[
        Value::Int(handle),
        Value::Int(steps),
        Value::Int(micros),
        Value::Int(0),
    ])
    .expect("set_budget");
}

#[test]
fn fuelled_sandbox_runs_jir_without_env_override_while_raw_remains_refused() {
    let raw = new_handle();
    let sandbox = new_sandbox_handle("");
    assert_ne!(raw, sandbox, "raw and sandbox handles must never collide");

    let ir = sum_to_module(Some(&[EVIDENCE_ENTRY_COUNTER]));
    let raw_args = [
        Value::Int(raw),
        Value::Int(1),
        byte_values(&ir),
        byte_values(&[]),
    ];
    let Value::Str(raw_err) = compile_ir_extern(false, &raw_args).expect("raw extern") else {
        panic!("expected text refusal");
    };
    assert_eq!(
        raw_err.as_str(),
        "E-JIR-060: the IR entry has no fuel; set SIMPLE_JIT_IR_UNFUELLED=1 to enable it"
    );

    let sb_args = [
        Value::Int(sandbox),
        Value::Int(1),
        byte_values(&ir),
        byte_values(&[]),
    ];
    let Value::Str(sb_res) = compile_ir_extern(false, &sb_args).expect("sandbox extern") else {
        panic!("expected empty text");
    };
    assert_eq!(sb_res.as_str(), "");
    assert_eq!(ir_function_count(sandbox, 1), 1);
    assert_eq!(call(sandbox, 1, 0, &[TYPE_I64, TYPE_I64], &[10]), (0, 55));
    assert_eq!(entry_count(sandbox, 1, 0), Ok(1));
    assert!(sandbox_steps_used(sandbox) > 0);

    jit_native::cleanup_handle(raw);
    close_sandbox(sandbox);
    assert_eq!(ir_function_count(sandbox, 1), -1);
}

#[test]
fn fuelled_sandbox_infinite_jir_loop_traps_at_step_limit() {
    let sandbox = new_sandbox_handle("");
    sandbox_set_budget(sandbox, 500, 0);
    // fn spin(x: i64) -> i64 { loop {} }
    let spin = Func {
        signature: 0,
        locals: vec![],
        blocks: vec![block(vec![], jump(0))],
    };
    let bytes = module(&[I64_TO_I64], &[spin], None);
    let sb_args = [
        Value::Int(sandbox),
        Value::Int(1),
        byte_values(&bytes),
        byte_values(&[]),
    ];
    let Value::Str(res) = compile_ir_extern(false, &sb_args).expect("compile") else {
        panic!("expected text");
    };
    assert_eq!(res.as_str(), "");
    let (status, _) = call(sandbox, 1, 0, &[TYPE_I64, TYPE_I64], &[0]);
    assert_eq!(status, crate::codegen::jit_sandbox::TRAP_STEPS);
    assert_eq!(sandbox_error_text(sandbox), "script execution step limit reached");
    assert_eq!(sandbox_steps_used(sandbox), 500);
    close_sandbox(sandbox);
}

#[test]
fn i32_arithmetic_shifts_div_traps_and_width_conversions() {
    let sandbox = new_sandbox_handle("");
    // f0(a: i32, b: i32) -> i32:
    // wrapping add/sub/mul, masked shift (b & 31), shr_s vs shr_u, i32_wrap + extend_s/u
    let wrapping_add = Func {
        signature: 0,
        locals: vec![TYPE_I32],
        blocks: vec![block(vec![op3(OP_ADD, 2, 0, 1)], ret(2))],
    };
    let shift_right_signed = Func {
        signature: 0,
        locals: vec![TYPE_I32],
        blocks: vec![block(vec![op3(OP_SHR_S, 2, 0, 1)], ret(2))],
    };
    let shift_right_unsigned = Func {
        signature: 0,
        locals: vec![TYPE_I32],
        blocks: vec![block(vec![op3(OP_SHR_U, 2, 0, 1)], ret(2))],
    };
    let div_signed = Func {
        signature: 0,
        locals: vec![TYPE_I32],
        blocks: vec![block(vec![op3(OP_DIV_S, 2, 0, 1)], ret(2))],
    };
    let conversions = Func {
        signature: 1, // (i64) -> i64
        locals: vec![TYPE_I32, TYPE_I64, TYPE_I64],
        blocks: vec![block(
            vec![
                op2(OP_I32_WRAP_I64, 1, 0),
                op2(OP_I64_EXTEND_I32_S, 2, 1),
                op2(OP_I64_EXTEND_I32_U, 3, 1),
                op3(OP_ADD, 2, 2, 3),
            ],
            ret(2),
        )],
    };
    let bytes = module(
        &[(&[TYPE_I32, TYPE_I32], TYPE_I32), I64_TO_I64],
        &[wrapping_add, shift_right_signed, shift_right_unsigned, div_signed, conversions],
        None,
    );
    assert_eq!(compile(sandbox, 1, &bytes), Ok(()));
    assert_eq!(call(sandbox, 1, 0, &[TYPE_I32, TYPE_I32, TYPE_I32], &[i32::MAX as i64, 1]), (0, i32::MIN as i64));
    // Shift count 33 wraps to & 31 == 1!
    assert_eq!(call(sandbox, 1, 1, &[TYPE_I32, TYPE_I32, TYPE_I32], &[-8, 33]), (0, -4));
    assert_eq!(
        call(sandbox, 1, 2, &[TYPE_I32, TYPE_I32, TYPE_I32], &[-1, 1]),
        (0, 0x7FFF_FFFF)
    );
    assert_eq!(call(sandbox, 1, 3, &[TYPE_I32, TYPE_I32, TYPE_I32], &[10, 0]), (TRAP_DIV_BY_ZERO, 0));
    assert_eq!(
        call(sandbox, 1, 3, &[TYPE_I32, TYPE_I32, TYPE_I32], &[i32::MIN as i64, -1]),
        (TRAP_INT_OVERFLOW, 0)
    );
    // 0x1_FFFF_FFFF wraps to -1i32; extend_s = -1, extend_u = 4294967295; sum = 4294967294
    assert_eq!(
        call(sandbox, 1, 4, &[TYPE_I64, TYPE_I64], &[0x1_FFFF_FFFF]),
        (0, 4294967294)
    );
    close_sandbox(sandbox);
}

#[test]
fn f64_arithmetic_comparisons_and_conversions_match_ieee754() {
    let sandbox = new_sandbox_handle("");
    // f0(a: f64, b: f64) -> f64: (a + b) * (a - b) / b
    let f64_expr = Func {
        signature: 0,
        locals: vec![TYPE_F64, TYPE_F64],
        blocks: vec![block(
            vec![
                op3(OP_FADD, 2, 0, 1),
                op3(OP_FSUB, 3, 0, 1),
                op3(OP_FMUL, 2, 2, 3),
                op3(OP_FDIV, 2, 2, 1),
            ],
            ret(2),
        )],
    };
    // f1(a: f64, b: f64) -> bool: a < b
    let f64_lt = Func {
        signature: 1,
        locals: vec![TYPE_BOOL],
        blocks: vec![block(vec![op3(OP_FLT, 2, 0, 1)], ret(2))],
    };
    // f2(a: f64, b: f64) -> bool: a != b (true for NaN)
    let f64_ne = Func {
        signature: 1,
        locals: vec![TYPE_BOOL],
        blocks: vec![block(vec![op3(OP_FNE, 2, 0, 1)], ret(2))],
    };
    // f3(n: i32) -> f64: convert unsigned i32 + 1.5 -> f64 -> trunc i32 -> f64
    let conv_roundtrip = Func {
        signature: 2, // (i32) -> i64
        locals: vec![TYPE_F64, TYPE_F64, TYPE_I64],
        blocks: vec![block(
            vec![
                op2(OP_F64_CONVERT_I32_U, 1, 0),
                const_f64(2, 0.5),
                op3(OP_FADD, 1, 1, 2),
                op2(OP_I64_TRUNC_F64_S, 3, 1),
            ],
            ret(3),
        )],
    };
    let bytes = module(
        &[
            (&[TYPE_F64, TYPE_F64], TYPE_F64),
            (&[TYPE_F64, TYPE_F64], TYPE_BOOL),
            (&[TYPE_I32], TYPE_I64),
        ],
        &[f64_expr, f64_lt, f64_ne, conv_roundtrip],
        None,
    );
    assert_eq!(compile(sandbox, 1, &bytes), Ok(()));
    let (st, bits) = call(
        sandbox,
        1,
        0,
        &[TYPE_F64, TYPE_F64, TYPE_F64],
        &[(5.0f64).to_bits() as i64, (3.0f64).to_bits() as i64],
    );
    assert_eq!(st, 0);
    // (5 + 3) * (5 - 3) / 3 = 16 / 3
    assert!((f64::from_bits(bits as u64) - (16.0 / 3.0)).abs() < 1e-12);
    assert_eq!(
        call(
            sandbox,
            1,
            1,
            &[TYPE_F64, TYPE_F64, TYPE_BOOL],
            &[(2.5f64).to_bits() as i64, (3.0f64).to_bits() as i64]
        ),
        (0, 1)
    );
    assert_eq!(
        call(
            sandbox,
            1,
            2,
            &[TYPE_F64, TYPE_F64, TYPE_BOOL],
            &[f64::NAN.to_bits() as i64, f64::NAN.to_bits() as i64]
        ),
        (0, 1)
    );
    assert_eq!(
        call(sandbox, 1, 3, &[TYPE_I32, TYPE_I64], &[-1i32 as i64]),
        (0, 4294967295) // 4294967295.0 + 0.5 truncated to i64
    );
    close_sandbox(sandbox);
}

#[test]
fn select_direct_call_and_trap_unwind_work_end_to_end() {
    let sandbox = new_sandbox_handle("");
    // f0(n: i64) -> i64: recursive factorial via OP_SELECT / OP_CALL
    // r0 = n, r1 = cond, r2 = one, r3 = dec, r4 = sub_res, r5 = res
    let fact = Func {
        signature: 0,
        locals: vec![TYPE_BOOL, TYPE_I64, TYPE_I64, TYPE_I64, TYPE_I64],
        blocks: vec![
            block(
                vec![const_i64(2, 1), op3(OP_LE_S, 1, 0, 2)],
                branch(1, 1, 2),
            ),
            block(vec![], ret(2)),
            block(
                vec![
                    op3(OP_SUB, 3, 0, 2),
                    call_inst(OP_CALL, Some(4), 0, &[3]),
                    op3(OP_MUL, 5, 0, 4),
                ],
                ret(5),
            ),
        ],
    };
    // f1(c: bool, a: f64, b: f64) -> f64: OP_SELECT on f64
    let sel_f64 = Func {
        signature: 1,
        locals: vec![TYPE_F64],
        blocks: vec![block(vec![select_inst(3, 0, 1, 2)], ret(3))],
    };
    // f2(x: i64) -> Unit: traps if x == 0
    let unit_may_trap = Func {
        signature: 2,
        locals: vec![TYPE_I64, TYPE_BOOL],
        blocks: vec![
            block(vec![const_i64(1, 0), op3(OP_EQ, 2, 0, 1)], branch(2, 1, 2)),
            block(vec![], trap(42)),
            block(vec![], ret_unit()),
        ],
    };
    // f3(x: i64) -> i64: calls f2(x), returns 99 if it did not trap
    let call_unit_and_unwind = Func {
        signature: 0,
        locals: vec![TYPE_I64],
        blocks: vec![block(
            vec![call_inst(OP_CALL, None, 2, &[0]), const_i64(1, 99)],
            ret(1),
        )],
    };
    let bytes = module(
        &[I64_TO_I64, (&[TYPE_BOOL, TYPE_F64, TYPE_F64], TYPE_F64), (&[TYPE_I64], TYPE_UNIT)],
        &[fact, sel_f64, unit_may_trap, call_unit_and_unwind],
        None,
    );
    assert_eq!(compile(sandbox, 1, &bytes), Ok(()));
    assert_eq!(call(sandbox, 1, 0, &[TYPE_I64, TYPE_I64], &[6]), (0, 720));
    let (st, sbits) = call(
        sandbox,
        1,
        1,
        &[TYPE_BOOL, TYPE_F64, TYPE_F64, TYPE_F64],
        &[1, (1.25f64).to_bits() as i64, (9.5f64).to_bits() as i64],
    );
    assert_eq!(st, 0);
    assert_eq!(f64::from_bits(sbits as u64), 1.25);
    assert_eq!(call(sandbox, 1, 3, &[TYPE_I64, TYPE_I64], &[5]), (0, 99));
    assert_eq!(call(sandbox, 1, 3, &[TYPE_I64, TYPE_I64], &[0]), (42, 0));
    close_sandbox(sandbox);
}

#[test]
fn sandbox_import_allow_list_admits_native_and_host_calls_and_refuses_unlisted() {
    // Module declaring two imports: op_id 1 -> (i64, i64) -> i64, op_id 2 -> (f64) -> f64
    let f_native = Func {
        signature: 0, // (i64, i64) -> i64
        locals: vec![TYPE_I64],
        blocks: vec![block(vec![call_inst(OP_HOST_CALL, Some(2), 0, &[0, 1])], ret(2))],
    };
    let f_abs = Func {
        signature: 1, // (f64) -> f64
        locals: vec![TYPE_F64],
        blocks: vec![block(vec![call_inst(OP_HOST_CALL, Some(1), 1, &[0])], ret(1))],
    };
    let bytes = module_with_imports(
        &[I64_I64_TO_I64, (&[TYPE_F64], TYPE_F64)],
        &[(1, 0, 0), (2, 1, 0)],
        &[f_native, f_abs],
        None,
    );

    // Unlisted import fails with E_IMPORT_NOT_ALLOWED.
    let empty_sb = new_sandbox_handle("");
    assert_eq!(
        compile(empty_sb, 1, &bytes).expect_err("unlisted import").code,
        E_IMPORT_NOT_ALLOWED
    );
    close_sandbox(empty_sb);

    // Allow-listed native imports run cleanly under call_desc.
    let native_sb = new_sandbox_handle("jir:1=rt_math_gcd jir:2=rt_math_abs");
    assert_eq!(compile(native_sb, 1, &bytes), Ok(()));
    assert_eq!(call(native_sb, 1, 0, &[TYPE_I64, TYPE_I64, TYPE_I64], &[48, 18]), (0, 6));
    let (st, abits) = call(
        native_sb,
        1,
        1,
        &[TYPE_F64, TYPE_F64],
        &[(-42.5f64).to_bits() as i64],
    );
    assert_eq!(st, 0);
    assert_eq!(f64::from_bits(abits as u64), 42.5);
    close_sandbox(native_sb);

    // Allow-listed interpreter host import runs via rt_jit_sandbox_invoke.
    let host_only = module_with_imports(
        &[I64_I64_TO_I64],
        &[(7, 0, 0)],
        &[Func {
            signature: 0,
            locals: vec![TYPE_I64],
            blocks: vec![block(vec![call_inst(OP_HOST_CALL, Some(2), 0, &[0, 1])], ret(2))],
        }],
        None,
    );
    let host_sb = new_sandbox_handle("jir:7=host:host_mul_plus");
    assert_eq!(compile(host_sb, 5, &host_only), Ok(()));
    jit_sandbox_native::rt_jit_sandbox_arg_i64(&[Value::Int(host_sb), Value::Int(6)]).unwrap();
    jit_sandbox_native::rt_jit_sandbox_arg_i64(&[Value::Int(host_sb), Value::Int(7)]).unwrap();
    let mut host = TestHost::new("fn host_mul_plus(a: i64, b: i64) -> i64:\n    a * b + 1\n");
    assert_eq!(host.invoke(host_sb, "__jir_m5_f0"), 0);
    let Value::Int(v) = jit_sandbox_native::rt_jit_sandbox_result_i64(&[Value::Int(host_sb)]).unwrap() else {
        panic!("expected int result");
    };
    assert_eq!(v, 43);
    close_sandbox(host_sb);
}

#[test]
fn i32_div_and_rem_signed_and_unsigned_operands_and_traps() {
    let i32_bin = |op: u8| Func {
        signature: 0,
        locals: vec![TYPE_I32],
        blocks: vec![block(vec![op3(op, 2, 0, 1)], ret(2))],
    };
    // Exercise operands produced inside the function (const + wrap + arithmetic + select)
    // rather than only entry parameters.
    let i32_local_div_rem = Func {
        signature: 1, // () -> i32
        locals: vec![TYPE_I32, TYPE_I32, TYPE_I32, TYPE_I32, TYPE_I64, TYPE_BOOL],
        blocks: vec![block(
            vec![
                const_i64(4, 0xFFFF_FFFF_FFFF_FFFAu64 as i64), // -6
                op2(OP_I32_WRAP_I64, 0, 4),
                const_i32(1, 2),
                op3(OP_DIV_S, 2, 0, 1), // -6 / 2 = -3
                const_i32(0, -7),
                const_bool(5, 0),
                select_inst(1, 5, 1, 1),
                op3(OP_REM_S, 3, 0, 1), // -7 % 2 = -1
                op3(OP_ADD, 2, 2, 3),   // -4
            ],
            ret(2),
        )],
    };
    let bytes = module(
        &[(&[TYPE_I32, TYPE_I32], TYPE_I32), (&[], TYPE_I32)],
        &[
            i32_bin(OP_DIV_S),
            i32_bin(OP_REM_S),
            i32_bin(OP_DIV_U),
            i32_bin(OP_REM_U),
            i32_local_div_rem,
        ],
        None,
    );

    // Lowering explicitly sign-extends i32 div/rem operands (I32 -> I64) and
    // zero-extends u32 div/rem operands (U32 -> U64) without altering block caps.
    let decoded = decode_and_validate(&bytes, &JirLimits::HARD).expect("valid module");
    let (mir, _) = lower_module(&decoded, 0);
    for (index, function) in decoded.functions.iter().enumerate() {
        assert_eq!(
            lowered_block_count(function) as usize,
            mir.functions[index].blocks.len(),
            "function {index}"
        );
    }
    for (idx, from_ty, to_ty, expected_op) in [
        (0usize, TypeId::I32, TypeId::I64, BinOp::Div),
        (1usize, TypeId::I32, TypeId::I64, BinOp::Mod),
        (2usize, TypeId::U32, TypeId::U64, BinOp::Div),
        (3usize, TypeId::U32, TypeId::U64, BinOp::Mod),
    ] {
        let mir_fn = &mir.functions[idx];
        let widened_binop = mir_fn.blocks.iter().any(|b| {
            let casts = b
                .instructions
                .iter()
                .filter(|i| matches!(i, MirInst::Cast { from_ty: f, to_ty: t, .. } if *f == from_ty && *t == to_ty))
                .count();
            let has_op = b
                .instructions
                .iter()
                .any(|i| matches!(i, MirInst::BinOp { op, .. } if *op == expected_op));
            casts >= 2 && has_op
        });
        assert!(
            widened_binop,
            "function {idx} must widen ({from_ty:?} -> {to_ty:?}) before {expected_op:?}"
        );
    }

    let desc = [TYPE_I32, TYPE_I32, TYPE_I32];
    let check_handle = |handle: i64| {
        assert_eq!(compile(handle, 1, &bytes), Ok(()));

        // Signed division: all four sign quadrants + boundaries + traps
        let div_s_cases: &[(i32, i32, (i64, i64))] = &[
            (6, 2, (0, 3)),
            (-6, 2, (0, -3)),
            (6, -2, (0, -3)),
            (-6, -2, (0, 3)),
            (7, 2, (0, 3)),
            (-7, 2, (0, -3)),
            (7, -2, (0, -3)),
            (-7, -2, (0, 3)),
            (1, -2, (0, 0)),
            (-1, 2, (0, 0)),
            (0, -1, (0, 0)),
            (i32::MAX, -1, (0, -i32::MAX as i64)),
            (i32::MIN, 2, (0, (i32::MIN / 2) as i64)),
            (i32::MIN, -2, (0, (i32::MIN / -2) as i64)),
            (i32::MIN, 3, (0, (i32::MIN / 3) as i64)),
            (i32::MIN, -3, (0, (i32::MIN / -3) as i64)),
            (i32::MIN, -1, (TRAP_INT_OVERFLOW, 0)),
            (0, 0, (TRAP_DIV_BY_ZERO, 0)),
            (6, 0, (TRAP_DIV_BY_ZERO, 0)),
            (-6, 0, (TRAP_DIV_BY_ZERO, 0)),
            (i32::MIN, 0, (TRAP_DIV_BY_ZERO, 0)),
        ];
        for &(a, b, want) in div_s_cases {
            assert_eq!(
                call(handle, 1, 0, &desc, &[a as i64, b as i64]),
                want,
                "OP_DIV_S({a}i32, {b}i32)"
            );
            // Also verify raw 32-bit zero-extended i64 caller values marshal properly.
            assert_eq!(
                call(handle, 1, 0, &desc, &[i64::from(a as u32), i64::from(b as u32)]),
                want,
                "OP_DIV_S(raw u32 bits {a}i32, {b}i32)"
            );
        }

        // Signed remainder: all four sign quadrants + -1 guard + traps
        let rem_s_cases: &[(i32, i32, (i64, i64))] = &[
            (7, 2, (0, 1)),
            (-7, 2, (0, -1)),
            (7, -2, (0, 1)),
            (-7, -2, (0, -1)),
            (6, 2, (0, 0)),
            (-6, 2, (0, 0)),
            (6, -2, (0, 0)),
            (-6, -2, (0, 0)),
            (1, -2, (0, 1)),
            (-1, 2, (0, -1)),
            (i32::MIN, -1, (0, 0)),
            (7, -1, (0, 0)),
            (-7, -1, (0, 0)),
            (i32::MIN, 2, (0, 0)),
            (i32::MIN, -2, (0, 0)),
            (i32::MIN, 3, (0, (i32::MIN % 3) as i64)),
            (i32::MIN, -3, (0, (i32::MIN % -3) as i64)),
            (0, 0, (TRAP_DIV_BY_ZERO, 0)),
            (7, 0, (TRAP_DIV_BY_ZERO, 0)),
            (-7, 0, (TRAP_DIV_BY_ZERO, 0)),
            (i32::MIN, 0, (TRAP_DIV_BY_ZERO, 0)),
        ];
        for &(a, b, want) in rem_s_cases {
            assert_eq!(
                call(handle, 1, 1, &desc, &[a as i64, b as i64]),
                want,
                "OP_REM_S({a}i32, {b}i32)"
            );
            assert_eq!(
                call(handle, 1, 1, &desc, &[i64::from(a as u32), i64::from(b as u32)]),
                want,
                "OP_REM_S(raw u32 bits {a}i32, {b}i32)"
            );
        }

        // Unsigned i32 division/remainder must still treat high-bit-set values as u32
        for &(a, b) in &[(-6i32, 2i32), (-7, 2), (-1, -1), (i32::MIN, 2), (-7, -2)] {
            let ua = a as u32;
            let ub = b as u32;
            assert_eq!(
                call(handle, 1, 2, &desc, &[a as i64, b as i64]),
                (0, ((ua / ub) as i32) as i64),
                "OP_DIV_U({ua}u32, {ub}u32)"
            );
            assert_eq!(
                call(handle, 1, 3, &desc, &[a as i64, b as i64]),
                (0, ((ua % ub) as i32) as i64),
                "OP_REM_U({ua}u32, {ub}u32)"
            );
        }
        assert_eq!(call(handle, 1, 2, &desc, &[-6, 0]), (TRAP_DIV_BY_ZERO, 0));
        assert_eq!(call(handle, 1, 3, &desc, &[-7, 0]), (TRAP_DIV_BY_ZERO, 0));

        // Local ConstI32 / I32WrapI64 / Select operands
        assert_eq!(call(handle, 1, 4, &[TYPE_I32], &[]), (0, -4));
    };

    let sandbox = new_sandbox_handle("");
    check_handle(sandbox);
    close_sandbox(sandbox);

    let raw = new_handle();
    check_handle(raw);
    jit_native::cleanup_handle(raw);
}

#[test]
fn bitwise_rotates_and_bit_counts_match_oracle_for_i64_and_i32() {
    let i32_fn = |inst: Vec<u8>| Func {
        signature: 0,
        locals: vec![TYPE_I32],
        blocks: vec![block(vec![inst], ret(1))],
    };
    let i32_bin_fn = |op: u8| Func {
        signature: 1,
        locals: vec![TYPE_I32],
        blocks: vec![block(vec![op3(op, 2, 0, 1)], ret(2))],
    };
    let i64_fn = |op: u8| Func {
        signature: 2,
        locals: vec![TYPE_I64],
        blocks: vec![block(vec![op2(op, 1, 0)], ret(1))],
    };

    let sigs = [
        (&[TYPE_I32][..], TYPE_I32),
        (&[TYPE_I32, TYPE_I32][..], TYPE_I32),
        I64_TO_I64,
    ];
    let functions = vec![
        i32_fn(op2(OP_CLZ, 1, 0)),     // 0
        i32_fn(op2(OP_CTZ, 1, 0)),     // 1
        i32_fn(op2(OP_POPCNT, 1, 0)),  // 2
        i32_bin_fn(OP_ROTL),                 // 3
        i32_bin_fn(OP_ROTR),                 // 4
        i64_fn(OP_CLZ),                      // 5
        i64_fn(OP_CTZ),                      // 6
        i64_fn(OP_POPCNT),                   // 7
    ];
    let bytes = module(&sigs, &functions, None);

    let i32_samples: &[i32] = &[
        0,
        1,
        -1,
        2,
        -2,
        0x1234_5678,
        -0x1234_5678,
        i32::MIN,
        i32::MAX,
        0x5555_5555,
        0x00FF_0000,
        0x0000_0080,
    ];
    let i32_shifts: &[i32] = &[0, 1, 4, 13, 31, 32, 33, -1, -7, i32::MIN];

    let check_handle = |handle: i64| {
        assert_eq!(compile(handle, 1, &bytes), Ok(()));
        let d_i32_1 = [TYPE_I32, TYPE_I32];
        let d_i32_2 = [TYPE_I32, TYPE_I32, TYPE_I32];
        let d_i64_1 = [TYPE_I64, TYPE_I64];

        for &x in i32_samples {
            let ux = x as u32;
            let raw_u32_bits = i64::from(ux);
            for arg in [x as i64, raw_u32_bits] {
                assert_eq!(
                    call(handle, 1, 0, &d_i32_1, &[arg]),
                    (0, i64::from(ux.leading_zeros())),
                    "i32 clz({x:#x}, raw={arg:#x})"
                );
                assert_eq!(
                    call(handle, 1, 1, &d_i32_1, &[arg]),
                    (0, i64::from(ux.trailing_zeros())),
                    "i32 ctz({x:#x}, raw={arg:#x})"
                );
                assert_eq!(
                    call(handle, 1, 2, &d_i32_1, &[arg]),
                    (0, i64::from(ux.count_ones())),
                    "i32 popcnt({x:#x}, raw={arg:#x})"
                );
            }
            for &s in i32_shifts {
                let k = (s as u32) & 31;
                assert_eq!(
                    call(handle, 1, 3, &d_i32_2, &[x as i64, s as i64]),
                    (0, (ux.rotate_left(k) as i32) as i64),
                    "i32 rotl({x:#x}, {s})"
                );
                assert_eq!(
                    call(handle, 1, 4, &d_i32_2, &[x as i64, s as i64]),
                    (0, (ux.rotate_right(k) as i32) as i64),
                    "i32 rotr({x:#x}, {s})"
                );
            }
        }

        for &x in &BOUNDARY {
            let ux = x as u64;
            assert_eq!(
                call(handle, 1, 5, &d_i64_1, &[x]),
                (0, i64::from(ux.leading_zeros())),
                "i64 clz({x:#x})"
            );
            assert_eq!(
                call(handle, 1, 6, &d_i64_1, &[x]),
                (0, i64::from(ux.trailing_zeros())),
                "i64 ctz({x:#x})"
            );
            assert_eq!(
                call(handle, 1, 7, &d_i64_1, &[x]),
                (0, i64::from(ux.count_ones())),
                "i64 popcnt({x:#x})"
            );
        }
    };

    let sandbox = new_sandbox_handle("");
    check_handle(sandbox);
    close_sandbox(sandbox);

    let raw = new_handle();
    check_handle(raw);
    jit_native::cleanup_handle(raw);
}

// --- linear memory ----------------------------------------------------------

/// The hex literal `jir_v1_spec.spl` pins for the same module.
const MEMORY_GOLDEN_HEX: &str = "534a49520100000004000000010000000500000000000000060000000000000003000000c5000000010000001600000003000000020000000101090100000001020000000001030000000c0000000100000001000000020000000400000063000000030000000000000000000000010000000100000094000000000100000007000000010001000000010000000201000000010000008a0100000000000000ffffffff0101010000000200000001000000010100000001000000a000000000010100000000";

const MEMORY_LOADS: &[u8] = &[
    OP_I32_LOAD, OP_I64_LOAD, OP_F64_LOAD, OP_I32_LOAD8_S, OP_I32_LOAD8_U, OP_I32_LOAD16_S, OP_I32_LOAD16_U,
    OP_I64_LOAD8_S, OP_I64_LOAD8_U, OP_I64_LOAD16_S, OP_I64_LOAD16_U, OP_I64_LOAD32_S, OP_I64_LOAD32_U,
];
const MEMORY_STORES: &[u8] = &[
    OP_I32_STORE, OP_I64_STORE, OP_F64_STORE, OP_I32_STORE8, OP_I32_STORE16, OP_I64_STORE8, OP_I64_STORE16,
    OP_I64_STORE32,
];

/// A container whose memory section declares `pages` (minimum, maximum).
fn module_with_memory(signatures: &[(&[u8], u8)], functions: &[Func], pages: (u32, u32)) -> Vec<u8> {
    let mut memories = Vec::new();
    put_u32(&mut memories, 1);
    put_u32(&mut memories, pages.0);
    put_u32(&mut memories, pages.1);
    container(&[
        (SECTION_TYPES, types_section(signatures)),
        (SECTION_MEMORIES, memories),
        (SECTION_FUNCTIONS, functions_section(functions)),
    ])
}

/// `load(address)` reads register 1; `store(address, value)` returns unit.
fn access_module(op: u8, offset: u32, pages: u32) -> (Vec<u8>, Vec<u8>) {
    let (_, value_type) = memory_access_shape(op).expect("memory opcode");
    if op < OP_I32_STORE {
        let function = Func {
            signature: 0,
            locals: vec![value_type],
            blocks: vec![block(vec![op3(op, 1, 0, offset)], ret(1))],
        };
        let params = [TYPE_I32];
        return (
            module_with_memory(&[(&params, value_type)], &[function], (pages, pages)),
            vec![TYPE_I32, value_type],
        );
    }
    let function = Func {
        signature: 0,
        locals: vec![],
        blocks: vec![block(vec![op3(op, 0, 1, offset)], ret_unit())],
    };
    let params = [TYPE_I32, value_type];
    (
        module_with_memory(&[(&params, TYPE_UNIT)], &[function], (pages, pages)),
        vec![TYPE_I32, value_type, TYPE_UNIT],
    )
}

/// Independent bounds oracle: exact arithmetic in 128 bits.
fn oracle_in_bounds(len: usize, address: i32, offset: u32, width: u64) -> bool {
    u128::from(address as u32) + u128::from(offset) + u128::from(width) <= len as u128
}

#[test]
fn memory_container_matches_the_producer_golden_bytes() {
    let functions = [
        Func {
            signature: 0,
            locals: vec![],
            blocks: vec![block(vec![op3(OP_I32_STORE8, 0, 1, 7)], ret_unit())],
        },
        Func {
            signature: 1,
            locals: vec![TYPE_I64],
            blocks: vec![block(vec![op3(OP_I64_LOAD16_S, 1, 0, u32::MAX)], ret(1))],
        },
        Func {
            signature: 2,
            locals: vec![TYPE_I32],
            blocks: vec![block(vec![[vec![OP_MEMORY_SIZE], vec![0; 4]].concat()], ret(0))],
        },
    ];
    let signatures: [(&[u8], u8); 3] = [
        (&[TYPE_I32, TYPE_I32], TYPE_UNIT),
        (&[TYPE_I32], TYPE_I64),
        (&[], TYPE_I32),
    ];
    assert_eq!(hex(&module_with_memory(&signatures, &functions, (1, 2))), MEMORY_GOLDEN_HEX);
}

#[test]
fn memory_range_rejects_overflow_and_every_end_past_the_length() {
    use jit_sandbox_native::jir_memory_range as range;
    assert_eq!(range(8, 0, 0, 8), Some(0..8));
    assert_eq!(range(8, 1, 0, 8), None);
    assert_eq!(range(8, 0, 1, 8), None);
    assert_eq!(range(8, 7, 0, 1), Some(7..8));
    assert_eq!(range(8, 8, 0, 1), None);
    assert_eq!(range(0, 0, 0, 1), None);
    assert_eq!(range(65536, 0xFFFF_FFFF, 0xFFFF_FFFF, 8), None);
    assert_eq!(range(usize::MAX, u64::MAX, 1, 1), None);
    assert_eq!(range(usize::MAX, u64::MAX - 1, 1, 1), None);
    assert_eq!(range(usize::MAX, 1 << 63, 1 << 63, 1), None);
}

#[test]
fn memory_accesses_match_the_byte_oracle_at_every_boundary() {
    const LEN: usize = JIR_PAGE_BYTES;
    let addresses = [0, 1, 7, 65527, 65528, 65529, 65532, 65534, 65535, 65536, i32::MAX, i32::MIN, -8, -1];
    let offsets = [0u32, 1, 8, 65528, 65535, 65536, 0x8000_0000, u32::MAX];
    let value = 0x8182_F3F4_85F6_87F8u64 as i64;
    for &op in MEMORY_STORES {
        let (width, value_type) = memory_access_shape(op).unwrap();
        for offset in offsets {
            let handle = new_sandbox_handle("");
            let (bytes, desc) = access_module(op, offset, 1);
            assert_eq!(compile(handle, 1, &bytes), Ok(()));
            let mut oracle = vec![0u8; LEN];
            for address in addresses {
                let argument = if value_type == TYPE_I32 { i64::from(value as i32) } else { value };
                let got = call(handle, 1, 0, &desc, &[i64::from(address), argument]);
                if oracle_in_bounds(LEN, address, offset, width) {
                    let start = address as u32 as usize + offset as usize;
                    oracle[start..start + width as usize].copy_from_slice(&value.to_le_bytes()[..width as usize]);
                    assert_eq!(got, (0, 0), "op {op:#x} address {address} offset {offset}");
                } else {
                    assert_eq!(got.0, TRAP_MEMORY_OUT_OF_BOUNDS, "op {op:#x} address {address} offset {offset}");
                }
                assert!(
                    jit_sandbox_native::jir_memory_snapshot(handle) == vec![oracle.clone()],
                    "op {op:#x} address {address} offset {offset}"
                );
            }
            close_sandbox(handle);
        }
    }
    for &op in MEMORY_LOADS {
        let (width, _) = memory_access_shape(op).unwrap();
        for offset in offsets {
            let handle = new_sandbox_handle("");
            let (bytes, desc) = access_module(op, offset, 1);
            assert_eq!(compile(handle, 1, &bytes), Ok(()));
            let data: Vec<u8> = (0..LEN).map(|index| (index * 167 + 91) as u8).collect();
            jit_sandbox_native::jir_memory_fill(handle, &data);
            for address in addresses {
                let (status, got) = call(handle, 1, 0, &desc, &[i64::from(address)]);
                if !oracle_in_bounds(LEN, address, offset, width) {
                    assert_eq!(status, TRAP_MEMORY_OUT_OF_BOUNDS, "op {op:#x} address {address} offset {offset}");
                    continue;
                }
                let start = address as u32 as usize + offset as usize;
                let raw = data[start..start + width as usize]
                    .iter()
                    .rev()
                    .fold(0u64, |word, byte| word << 8 | u64::from(*byte));
                let shift = 64 - 8 * width as u32;
                let signed = matches!(
                    op,
                    OP_I32_LOAD | OP_I32_LOAD8_S | OP_I32_LOAD16_S | OP_I64_LOAD8_S | OP_I64_LOAD16_S | OP_I64_LOAD32_S
                );
                let want = if signed { ((raw << shift) as i64) >> shift } else { raw as i64 };
                assert_eq!((status, got), (0, want), "op {op:#x} address {address} offset {offset}");
            }
            close_sandbox(handle);
        }
    }
}

#[test]
fn an_empty_memory_traps_every_access_and_reports_zero_pages() {
    for &op in MEMORY_LOADS.iter().chain(MEMORY_STORES) {
        let handle = new_sandbox_handle("");
        let (bytes, desc) = access_module(op, 0, 0);
        assert_eq!(compile(handle, 1, &bytes), Ok(()));
        let args = vec![0; desc.len() - 1];
        assert_eq!(call(handle, 1, 0, &desc, &args).0, TRAP_MEMORY_OUT_OF_BOUNDS, "op {op:#x}");
        close_sandbox(handle);
    }
    let size = Func {
        signature: 0,
        locals: vec![TYPE_I32],
        blocks: vec![block(vec![[vec![OP_MEMORY_SIZE], vec![0; 4]].concat()], ret(0))],
    };
    let handle = new_sandbox_handle("");
    for pages in [0u32, 3] {
        let bytes = module_with_memory(&[(&[], TYPE_I32)], std::slice::from_ref(&size), (pages, 9));
        assert_eq!(compile(handle, i64::from(pages) + 1, &bytes), Ok(()));
    }
    // Each module reads its own memory.
    assert_eq!(call(handle, 1, 0, &[TYPE_I32], &[]), (0, 0));
    assert_eq!(call(handle, 4, 0, &[TYPE_I32], &[]), (0, 3));
    close_sandbox(handle);
}

#[test]
fn a_memory_trap_unwinds_through_callers_and_stops_later_stores() {
    // f0(a) stores 7 at a + 65535, then 7 at 0. f1(a) calls f0, then stores 9 at 1.
    let f0 = Func {
        signature: 0,
        locals: vec![TYPE_I32, TYPE_I32],
        blocks: vec![block(
            vec![
                const_i32(1, 7),
                const_i32(2, 0),
                op3(OP_I32_STORE8, 0, 1, 65535),
                op3(OP_I32_STORE8, 2, 1, 0),
            ],
            ret_unit(),
        )],
    };
    let f1 = Func {
        signature: 0,
        locals: vec![TYPE_I32, TYPE_I32],
        blocks: vec![block(
            vec![
                call_inst(OP_CALL, None, 0, &[0]),
                const_i32(1, 9),
                const_i32(2, 1),
                op3(OP_I32_STORE8, 2, 1, 0),
            ],
            ret_unit(),
        )],
    };
    let bytes = module_with_memory(&[(&[TYPE_I32], TYPE_UNIT)], &[f0, f1], (1, 1));
    let decoded = decode_and_validate_with_imports(&bytes, &JirLimits::HARD, true).expect("valid module");
    let (mir, _) = lower_module_with_imports(&decoded, 0, &[], false);
    for (index, function) in decoded.functions.iter().enumerate() {
        assert_eq!(lowered_block_count(function) as usize, mir.functions[index].blocks.len(), "function {index}");
    }
    let handle = new_sandbox_handle("");
    assert_eq!(compile(handle, 1, &bytes), Ok(()));
    let desc = [TYPE_I32, TYPE_UNIT];
    assert_eq!(call(handle, 1, 1, &desc, &[1]).0, TRAP_MEMORY_OUT_OF_BOUNDS);
    assert!(jit_sandbox_native::jir_memory_snapshot(handle)[0].iter().all(|byte| *byte == 0));
    assert_eq!(call(handle, 1, 1, &desc, &[0]), (0, 0));
    let memory = &jit_sandbox_native::jir_memory_snapshot(handle)[0];
    assert_eq!((memory[0], memory[1], memory[65535]), (7, 9, 7));
    close_sandbox(handle);
}

/// `f(n)`: `n` iterations of `accesses` memory instructions.
fn memory_loop(accesses: usize, inst: Vec<u8>) -> Vec<u8> {
    let mut body = vec![inst; accesses];
    body.push(op3(OP_SUB, 0, 0, 3));
    body.push(op3(OP_NE, 4, 0, 5));
    let function = Func {
        signature: 0,
        locals: vec![TYPE_I64, TYPE_I32, TYPE_I64, TYPE_BOOL, TYPE_I64, TYPE_I32],
        blocks: vec![
            block(
                vec![const_i64(1, 0), const_i32(2, 0), const_i64(3, 1), const_i64(5, 0)],
                jump(1),
            ),
            block(body, branch(4, 1, 2)),
            block(vec![], ret(1)),
        ],
    };
    module_with_memory(&[I64_TO_I64], &[function], (1, 1))
}

#[test]
fn memory_instructions_pay_fuel_and_honour_the_deadline() {
    let size = [vec![OP_MEMORY_SIZE], 6u32.to_le_bytes().to_vec()].concat();
    let desc = [TYPE_I64, TYPE_I64];
    for (name, inst) in [
        ("load", op3(OP_I64_LOAD, 1, 2, 0)),
        ("store", op3(OP_I64_STORE, 2, 1, 0)),
        ("size", size),
    ] {
        let used = |accesses: usize| {
            let handle = new_sandbox_handle("");
            sandbox_set_budget(handle, 1_000_000, 0);
            assert_eq!(compile(handle, 1, &memory_loop(accesses, inst.clone())), Ok(()));
            assert_eq!(call(handle, 1, 0, &desc, &[10]), (0, 0), "{name}");
            let Value::Int(steps) = jit_sandbox_native::rt_jit_sandbox_steps_used(&[Value::Int(handle)]).unwrap()
            else {
                panic!("expected steps");
            };
            close_sandbox(handle);
            steps
        };
        assert_eq!(used(101) - used(1), 1000, "{name}: one tick per instruction");

        let handle = new_sandbox_handle("");
        sandbox_set_budget(handle, 500, 0);
        assert_eq!(compile(handle, 1, &memory_loop(1000, inst.clone())), Ok(()));
        assert_eq!(call(handle, 1, 0, &desc, &[1]).0, 1, "{name}: step limit");
        close_sandbox(handle);

        // One iteration holds 2500 accesses, so ticks at the back edge alone
        // read the deadline once per 41 million accesses.
        let handle = new_sandbox_handle("");
        sandbox_set_budget(handle, 1 << 40, 100_000);
        assert_eq!(compile(handle, 1, &memory_loop(2500, inst)), Ok(()));
        let start = std::time::Instant::now();
        assert_eq!(call(handle, 1, 0, &desc, &[1_000_000]).0, 2, "{name}: deadline");
        assert!(start.elapsed().as_millis() < 2000, "{name}: {:?}", start.elapsed());
        close_sandbox(handle);
    }
}

#[test]
fn a_memory_is_not_charged_to_a_handle_cleaned_up_since_the_lookup() {
    assert_eq!(jit_sandbox_native::charge_after_cleanup(1), (true, 0));
}

#[test]
fn a_memory_is_charged_to_the_sandbox_budget_and_f32_accesses_are_refused() {
    let (bytes, _) = access_module(OP_I32_LOAD, 0, 2);
    let budget = |handle: i64, memory_bytes: i64| {
        let args = [Value::Int(handle), Value::Int(0), Value::Int(0), Value::Int(memory_bytes)];
        jit_sandbox_native::rt_jit_sandbox_set_budget(&args).expect("budget");
    };
    let handle = new_sandbox_handle("");
    budget(handle, 2 * JIR_PAGE_BYTES as i64 - 1);
    assert_eq!(compile(handle, 1, &bytes).expect_err("over budget").code, E_LIMIT);
    assert!(jit_sandbox_native::jir_memory_snapshot(handle).is_empty());
    // Exactly the budget would leave every call "memory limit reached".
    budget(handle, 2 * JIR_PAGE_BYTES as i64);
    assert_eq!(compile(handle, 1, &bytes).expect_err("whole budget").code, E_LIMIT);
    budget(handle, 64 << 20);
    assert_eq!(compile(handle, 1, &bytes), Ok(()));
    assert_eq!(jit_sandbox_native::jir_memory_snapshot(handle).len(), 1);
    close_sandbox(handle);

    // An f32 value never leaves the function, so only the access is refused.
    let f32_load = Func {
        signature: 0,
        locals: vec![TYPE_F32],
        blocks: vec![block(vec![op3(OP_F32_LOAD, 1, 0, 0)], ret_unit())],
    };
    let bytes = module_with_memory(&[(&[TYPE_I32], TYPE_UNIT)], &[f32_load], (1, 1));
    let error = decode_and_validate_with_imports(&bytes, &JirLimits::HARD, true);
    assert_eq!(error.expect_err("f32 load").code, E_NOT_LOWERED);
    // Without a memory section every memory instruction is refused.
    assert_eq!(code_of(&one_block((&[TYPE_I32], TYPE_I32), vec![], vec![op3(OP_I32_LOAD, 0, 0, 0)], ret(0))), E_MEMORY);
}
