//! End-to-end verification for `seed_u64_index_costs_four_instructions_per_loop_turn_2026-12-24`.
//!
//! Proves:
//! 1. Inlined array readers and writers use unsigned bounds checks (`UnsignedLessThan`)
//!    for `u64` indices and emit ZERO `position_of_index` bit-twiddling masks or
//!    out-of-line `rt_typed_words_u64_set` calls in `[u64]` / `[u8]` copy loops.
//! 2. Zero correctness regression to `seed_loses_struct_store_at_u64_index_2026-12-23`:
//!    `u64` indices `>= 2^60` (`1 << 60`, `1 << 63`, `u64::MAX - 1`, `u64::MAX`,
//!    `0u64 - 1`, literal `18446744073709551615u64`) STILL trap out-of-bounds
//!    across `[u64]`, `[u8]`, `[u32]`, `[i64]`, `[f64]`, `[text]`, `[Struct]`,
//!    and `[any]`, while valid `u64` indices and negative signed `i64` indices
//!    keep their exact semantics.

use object::{Object, ObjectSection, ObjectSymbol};
use simple_compiler::codegen::{Codegen, JitCompiler};
use simple_compiler::mir::MirInst;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use std::process::Command;

fn compile_mir(source: &str) -> mir::MirModule {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    mir::lower_to_mir(&hir).expect("MIR")
}

fn execute_jit(source: &str) -> i64 {
    let mir = compile_mir(source);
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    simple_runtime::rt_set_jit_runtime(true);
    let rc = unsafe { jit.call_i64_void("main").expect("execute main") };
    simple_runtime::rt_set_jit_runtime(false);
    rc
}

fn object_relocates_to(bytes: &[u8], needle: &str) -> bool {
    let file = object::File::parse(bytes).expect("parse object");
    file.sections().any(|section| {
        section.relocations().any(|(_, reloc)| match reloc.target() {
            object::RelocationTarget::Symbol(idx) => file
                .symbol_by_index(idx)
                .ok()
                .and_then(|sym| sym.name().ok())
                .is_some_and(|name| name == needle || name == format!("_{needle}")),
            _ => false,
        })
    })
}

#[test]
fn valid_u64_and_negative_i64_reads_and_stores_all_lanes() {
    let rc = execute_jit(
        r#"
struct Pair:
    a: i64
    b: i64

fn main() -> i64:
    # [u64] copy loop with i: u64 including wide values >= 2^60 and u64::MAX
    val big1: u64 = 1152921504606846976u64
    val big2: u64 = 9223372036854775808u64
    val big3: u64 = 18446744073709551615u64
    val src_u64: [u64] = [0u64, 42u64, big1, big2, big3]
    var dst_u64: [u64] = [0u64, 0u64, 0u64, 0u64, 0u64]
    val n: u64 = src_u64.len() as u64
    var i: u64 = 0
    while i < n:
        dst_u64[i] = src_u64[i]
        i = i + 1
    if dst_u64[0u64] != 0u64: return 1
    if dst_u64[1u64] != 42u64: return 2
    if dst_u64[2u64] != big1: return 3
    if dst_u64[3u64] != big2: return 4
    if dst_u64[4u64] != big3: return 5
    # Signed negative index still reads/writes from the end
    if dst_u64[-1] != big3: return 6
    dst_u64[-2] = 777u64
    if dst_u64[3u64] != 777u64: return 7

    # [u8] copy loop + signed negative index
    val src_u8: [u8] = [1u8, 2u8, 250u8, 255u8]
    var dst_u8: [u8] = [0u8, 0u8, 0u8, 0u8]
    var j: u64 = 0
    while j < 4u64:
        dst_u8[j] = src_u8[j]
        j = j + 1
    if dst_u8[3u64] != 255u8: return 8
    if dst_u8[-1] != 255u8: return 9
    dst_u8[-1] = 99u8
    if dst_u8[3u64] != 99u8: return 10

    # [u32] read/store with u64 and negative i64
    var xs_u32: [u32] = [10u32, 20u32, 30u32]
    xs_u32[1u64] = 4000000000u32
    if xs_u32[1u64] != 4000000000u32: return 11
    xs_u32[-1] = 55u32
    if xs_u32[2u64] != 55u32: return 12

    # [i64] read/store with u64 and negative i64
    var xs_i64: [i64] = [-10, 20, 30]
    xs_i64[1u64] = -999
    if xs_i64[1u64] != -999: return 13
    xs_i64[-1] = 88
    if xs_i64[2u64] != 88: return 14

    # [f64] read/store with u64 and negative i64
    var xs_f64: [f64] = [1.5, 2.5, 3.5]
    xs_f64[1u64] = 9.25
    if xs_f64[1u64] != 9.25: return 15
    xs_f64[-1] = 4.5
    if xs_f64[2u64] != 4.5: return 16

    # [text] read/store with u64 and negative i64
    var xs_txt: [text] = ["a", "b", "c"]
    xs_txt[1u64] = "mid"
    if xs_txt[1u64] != "mid": return 17
    xs_txt[-1] = "end"
    if xs_txt[2u64] != "end": return 18

    # [Struct] store at u64 index (seed_loses_struct_store_at_u64_index_2026-12-23)
    var xs_st: [Pair] = [Pair(a: 1, b: 2), Pair(a: 3, b: 4)]
    val idx_st: u64 = 1
    xs_st[idx_st] = Pair(a: 77, b: 88)
    if xs_st[1u64].a != 77 or xs_st[1u64].b != 88: return 19
    if xs_st[-1].a != 77: return 20

    # [any] store/read at u64 index
    var xs_any: [any] = [10, 20, 30]
    val idx_any: u64 = 1
    xs_any[idx_any] = 123
    if xs_any[1u64] as i64 != 123: return 21

    # .set(u64_oob, v) returns false and preserves the last element
    val oob_max: u64 = 18446744073709551615u64
    val oob_63: u64 = 9223372036854775808u64
    val oob_60: u64 = 1152921504606846976u64
    if dst_u64.set(oob_max, 999u64): return 22
    if dst_u64.set(oob_63, 999u64): return 23
    if dst_u64.set(oob_60, 999u64): return 24
    if dst_u64[4u64] != big3: return 25
    0
"#,
    );
    assert_eq!(rc, 0);
}

#[test]
fn unpacked_u64_stores_preserve_high_unsigned_bits_without_sign_flip() {
    let rc = execute_jit(
        r#"
fn check_any(a: [any], expected: u64) -> i64:
    if a[0] != expected: return 1
    if a[0] == -1: return 2
    0

fn main() -> i64:
    val n: i64 = 4
    var rep: [u64] = [0u64; n]
    val v60: u64 = 1152921504606846976u64
    val v63: u64 = 9223372036854775808u64
    val vf0: u64 = 17293822569102704640u64
    val umax: u64 = 18446744073709551615u64
    rep[0u64] = umax
    rep[1u64] = vf0
    rep[2u64] = v63
    rep[3u64] = v60
    if rep[0u64] != umax: return 1
    if rep[1u64] != vf0: return 2
    if rep[2u64] != v63: return 3
    if rep[3u64] != v60: return 4
    val rendered = "{rep}"
    val expected = "[18446744073709551615, 17293822569102704640, 9223372036854775808, 1152921504606846976]"
    if rendered != expected: return 5
    if check_any(rep, umax) != 0: return 6
    # Also test push onto an unpacked `[u64]` array (exercises maybe_packed_u64_store_word)
    var pushed: [u64] = [0u64; 1]
    pushed.push(umax)
    pushed.push(vf0)
    if "{pushed}" != "[0, 18446744073709551615, 17293822569102704640]": return 7
    0
"#,
    );
    assert_eq!(rc, 0);
}

#[test]
fn u64_large_indices_trap_oob_and_never_wrap_negative() {
    const CASE_ENV: &str = "SIMPLE_U64_OOB_CASE";
    let cases: &[(&str, &str)] = &[
        // [u64] reads & stores at 2^60, 2^63, u64::MAX - 1, u64::MAX, runtime 0u64 - 1
        ("u64_read_2p60", "fn main() -> i64:\n    val xs: [u64] = [10u64, 20u64, 30u64]\n    val i: u64 = 1152921504606846976u64\n    xs[i] as i64\n"),
        ("u64_read_2p63", "fn main() -> i64:\n    val xs: [u64] = [10u64, 20u64, 30u64]\n    val i: u64 = 9223372036854775808u64\n    xs[i] as i64\n"),
        ("u64_read_max_lit", "fn main() -> i64:\n    val xs: [u64] = [10u64, 20u64, 30u64]\n    xs[18446744073709551615u64] as i64\n"),
        ("u64_read_sub_wrap", "fn f(i: u64) -> i64:\n    val xs: [u64] = [10u64, 20u64, 30u64]\n    xs[i - 1] as i64\nfn main() -> i64:\n    f(0u64)\n"),
        ("u64_store_2p60", "fn main() -> i64:\n    var xs: [u64] = [10u64, 20u64, 30u64]\n    val i: u64 = 1152921504606846976u64\n    xs[i] = 99u64\n    0\n"),
        ("u64_store_2p63", "fn main() -> i64:\n    var xs: [u64] = [10u64, 20u64, 30u64]\n    val i: u64 = 9223372036854775808u64\n    xs[i] = 99u64\n    0\n"),
        ("u64_store_max_minus_1", "fn main() -> i64:\n    var xs: [u64] = [10u64, 20u64, 30u64]\n    val i: u64 = 18446744073709551614u64\n    xs[i] = 99u64\n    0\n"),
        ("u64_store_max_lit", "fn main() -> i64:\n    var xs: [u64] = [10u64, 20u64, 30u64]\n    xs[18446744073709551615u64] = 99u64\n    0\n"),
        ("u64_store_sub_wrap", "fn f(i: u64) -> i64:\n    var xs: [u64] = [10u64, 20u64, 30u64]\n    xs[i - 1] = 99u64\n    0\nfn main() -> i64:\n    f(0u64)\n"),
        // [u8], [u32], [i64], [f64], [text], [Struct], [any] at u64::MAX
        ("u8_store_max", "fn f(i: u64) -> i64:\n    var xs: [u8] = [1u8, 2u8]\n    xs[i - 1] = 9u8\n    0\nfn main() -> i64:\n    f(0u64)\n"),
        ("u8_read_max", "fn main() -> i64:\n    val xs: [u8] = [1u8, 2u8]\n    xs[18446744073709551615u64] as i64\n"),
        ("u32_store_max", "fn f(i: u64) -> i64:\n    var xs: [u32] = [1u32, 2u32]\n    xs[i - 1] = 9u32\n    0\nfn main() -> i64:\n    f(0u64)\n"),
        ("i64_store_max", "fn f(i: u64) -> i64:\n    var xs: [i64] = [1, 2]\n    xs[i - 1] = 9\n    0\nfn main() -> i64:\n    f(0u64)\n"),
        ("i64_read_max", "fn main() -> i64:\n    val xs: [i64] = [1, 2]\n    xs[18446744073709551615u64]\n"),
        ("f64_store_max", "fn f(i: u64) -> i64:\n    var xs: [f64] = [1.0, 2.0]\n    xs[i - 1] = 9.0\n    0\nfn main() -> i64:\n    f(0u64)\n"),
        ("f64_read_max", "fn f(i: u64) -> i64:\n    val xs: [f64] = [1.0, 2.0]\n    if xs[i - 1] == 2.0: return 9\n    0\nfn main() -> i64:\n    f(0u64)\n"),
        ("text_store_max", "fn f(i: u64) -> i64:\n    var xs: [text] = [\"a\", \"b\"]\n    xs[i - 1] = \"z\"\n    0\nfn main() -> i64:\n    f(0u64)\n"),
        ("struct_store_max", "struct One:\n    n: i64\nfn f(i: u64) -> i64:\n    var xs: [One] = [One(n: 1), One(n: 2)]\n    xs[i - 1] = One(n: 9)\n    0\nfn main() -> i64:\n    f(0u64)\n"),
        ("any_store_max", "fn f(i: u64) -> i64:\n    var xs: [any] = [1, 2]\n    xs[i - 1] = 9\n    0\nfn main() -> i64:\n    f(0u64)\n"),
    ];

    if let Ok(selected) = std::env::var(CASE_ENV) {
        let (_, src) = cases
            .iter()
            .find(|(name, _)| *name == selected)
            .unwrap_or_else(|| panic!("unknown case {selected}"));
        let rc = execute_jit(src);
        panic!("case {selected} did not trap; returned {rc}");
    }

    let exe = std::env::current_exe().unwrap();
    for (name, _) in cases {
        let out = Command::new(&exe)
            .args([
                "--exact",
                "u64_large_indices_trap_oob_and_never_wrap_negative",
                "--nocapture",
            ])
            .env(CASE_ENV, name)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "case {name} expected exit 1, stderr: {stderr}");
        assert!(
            stderr.contains("array index out of bounds"),
            "case {name} expected OOB message, stderr: {stderr}"
        );
    }
}

#[test]
fn u64_and_u8_copy_loops_emit_zero_position_masks_and_inline_stores() {
    let source = r#"
fn copy_u64(src: [u64], dst_in: [u64]) -> u64:
    var dst = dst_in
    val n = src.len()
    var i: u64 = 0
    while i < n:
        dst[i] = src[i]
        i = i + 1
    dst[0u64]

fn copy_u8(src: [u8], dst_in: [u8]) -> u8:
    var dst = dst_in
    val n = src.len()
    var i: u64 = 0
    while i < n:
        dst[i] = src[i]
        i = i + 1
    dst[0u64]
"#;
    let mir = compile_mir(source);
    let mask_count = mir
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::ConstInt { value: 0x0F00_0000_0000_0000, .. }))
        .count();
    assert_eq!(mask_count, 0, "copy loops must emit zero position_of_index masks");

    let mut codegen = Codegen::new().expect("aot codegen");
    let object = codegen.compile_module(&mir).expect("compile aot object");
    for sym in [
        "rt_typed_words_u64_set",
        "rt_typed_words_u64_at",
        "rt_typed_bytes_u8_set",
        "rt_typed_bytes_u8_at",
    ] {
        assert!(
            !object_relocates_to(&object, sym),
            "copy loop object must inline {sym}, not call runtime"
        );
    }
}
