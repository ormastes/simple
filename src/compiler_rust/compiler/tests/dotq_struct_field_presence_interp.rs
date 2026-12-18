//! `.?` stored into a `bool`-typed struct/class field coerces presence
//! (`nil -> false`, `Some/present -> true`) across paren construction,
//! brace-form `Expr::StructInit`, field defaults, and field assignment,
//! while leaving non-`bool` and `Option<...>` fields untouched.
//!
//! Bug: doc/08_tracking/bug/db/stage2_dotq_presence_value_is_nil_sentinel_2026-11-03.sdn

use simple_compiler::interpreter;
use simple_parser::Parser;

fn run_main(source: &str) -> i32 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let wrapped = format!("{source}\nmain = main()\n");
    let module = Parser::new(&wrapped).parse().expect("source must parse");
    interpreter::evaluate_module(&module.items).expect("source must evaluate")
}

#[test]
fn struct_paren_init_coerces_dotq_to_bool_presence() {
    let src = r#"
struct FlagHolder:
    flag: bool

fn main() -> i64:
    val mp: text? = nil
    val sp: text? = Some("x")
    val np_none: i64? = nil
    val np_zero: i64? = Some(0)
    val np_one: i64? = Some(42)

    val absent = FlagHolder(flag: mp.?)
    val present = FlagHolder(flag: sp.?)
    val absent_pos = FlagHolder(np_none.?)
    val present_zero = FlagHolder(np_zero.?)
    val present_one = FlagHolder(np_one.?)

    if absent.flag != false: return 1
    if (absent.flag ?? true): return 2
    if present.flag != true: return 3
    if absent_pos.flag != false: return 4
    if (absent_pos.flag ?? true): return 5
    if present_zero.flag != true: return 6
    if present_one.flag != true: return 7
    0
"#;
    assert_eq!(run_main(src), 0);
}

#[test]
fn struct_brace_init_and_spread_coerce_dotq_to_bool_presence() {
    let src = r#"
struct FlagHolder:
    flag: bool
    tag: text

fn main() -> i64:
    val mp: text? = nil
    val sp: text? = Some("x")

    val absent = FlagHolder { flag: mp.?, tag: "a" }
    val present = FlagHolder { flag: sp.?, tag: "b" }
    val updated_brace = FlagHolder { flag: sp.?, ..absent }
    val updated_paren = FlagHolder(..absent, flag: sp.?)

    if absent.flag != false: return 1
    if (absent.flag ?? true): return 2
    if present.flag != true: return 3
    if updated_brace.flag != true: return 4
    if updated_brace.tag != "a": return 5
    if updated_paren.flag != true: return 6
    if updated_paren.tag != "a": return 7
    0
"#;
    assert_eq!(run_main(src), 0);
}

#[test]
fn struct_field_default_and_assignment_coerce_dotq_to_bool_presence() {
    let src = r#"
val DEFAULT_OPT: text? = Some("init")

struct DefaultFlagHolder:
    flag: bool = DEFAULT_OPT.?

struct FlagHolder:
    flag: bool

fn main() -> i64:
    val d = DefaultFlagHolder()
    if d.flag != true: return 1

    val mp: text? = nil
    val sp: text? = Some("x")
    var h = FlagHolder(flag: false)
    h.flag = sp.?
    if h.flag != true: return 2
    h.flag = mp.?
    if h.flag != false: return 3
    if (h.flag ?? true): return 4
    0
"#;
    assert_eq!(run_main(src), 0);
}

#[test]
fn non_bool_and_optional_fields_preserve_values_without_bool_coercion() {
    let src = r#"
struct MixedHolder:
    flag: bool
    count: i64
    label: text
    opt_text: text?
    opt_num: i64?
    opt_bool: bool?

fn main() -> i64:
    val mp: text? = nil
    val sp: text? = Some("x")
    val np_none: i64? = nil
    val np_val: i64? = Some(42)
    val bp_none: bool? = nil
    val bp_false: bool? = Some(false)

    val a = MixedHolder(
        flag: mp.?,
        count: 7,
        label: "ok",
        opt_text: mp.?,
        opt_num: np_val.?,
        opt_bool: bp_none.?
    )
    if a.flag != false or (a.flag ?? true): return 1
    if a.count != 7: return 2
    if a.label != "ok": return 3
    if a.opt_text != nil: return 4
    if (a.opt_text ?? "missing") != "missing": return 5
    if (a.opt_num ?? -1) != 42: return 6
    if a.opt_bool != nil: return 7
    if (a.opt_bool ?? true) != true: return 8

    val b = MixedHolder {
        flag: sp.?,
        count: 9,
        label: "brace",
        opt_text: sp.?,
        opt_num: np_none.?,
        opt_bool: bp_false.?
    }
    if b.flag != true: return 9
    if b.count != 9: return 10
    if b.label != "brace": return 11
    if (b.opt_text ?? "missing") != "x": return 12
    if b.opt_num != nil: return 13
    if (b.opt_bool ?? true) != false: return 14
    0
"#;
    assert_eq!(run_main(src), 0);
}

#[test]
fn class_omitted_bool_field_keeps_nil_while_explicit_dotq_coerces() {
    let src = r#"
class RefHolder:
    flag: bool

fn main() -> i64:
    val mp: text? = nil
    val sp: text? = Some("x")

    val omitted = RefHolder()
    if omitted.flag != nil: return 1

    val absent = RefHolder(flag: mp.?)
    val present = RefHolder(flag: sp.?)
    if absent.flag != false or (absent.flag ?? true): return 2
    if present.flag != true: return 3
    0
"#;
    assert_eq!(run_main(src), 0);
}
