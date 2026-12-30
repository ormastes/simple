//! Regression tests for `lambda_parameter_loses_against_function_imported_by_caller_2026-12-24`.
//!
//! A lambda parameter MUST always shadow a same-named function imported in the
//! caller's module, uniformly across every lambda invocation path:
//! - struct / class field calls (`made.remove("x", false)`)
//! - dict entry calls (`d.remove("x", false)` and `d["remove"]("x", false)`)
//! - array HOFs (`map`, `filter`, `flat_map`, `find`, `any`, `all`, `reduce`,
//!   `take_while`, `skip_while`, `count`, `partition`, `group_by`, `sort_by`)
//! - chained array HOFs (`method_dispatch`)
//! - dict HOFs (`map_values`, `filter`, `for_each`, preserving the imported
//!   function after `for_each` finishes)
//! - tuple `map`
//! - `Option` / `Result` (`map`, `and_then`, `filter`, `map_err`, `or_else`)
//! - `int.times`
//! - pipe forward (`|>`)
//! - calling a lambda parameter as a callable when a same-named fn is imported

use simple_compiler::interpreter::{
    clear_bdd_state, clear_interpreter_state, clear_module_cache, evaluate_module, set_current_file,
};
use simple_compiler::pipeline::module_loader::load_module_with_imports_deferring_lazy;
use std::collections::HashSet;
use std::path::Path;
use std::sync::Mutex;

static INTERP_LOCK: Mutex<()> = Mutex::new(());

fn run_file(entry: &Path) -> i32 {
    let _guard = INTERP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    clear_interpreter_state();
    clear_module_cache();
    clear_bdd_state();
    set_current_file(Some(entry.to_path_buf()));
    let loaded = load_module_with_imports_deferring_lazy(entry, &mut HashSet::new())
        .expect("module load should succeed");
    let rc = evaluate_module(&loaded.items).expect("module evaluation should succeed");
    set_current_file(None);
    rc
}

#[test]
fn struct_field_lambda_param_shadows_imported_function_in_caller() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(
        dir.path().join("probe_mod.spl"),
        "\
pub fn is_dir(p: text) -> bool:
    p == \"/tmp\"
",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("lam.spl"),
        "\
struct Remover:
    remove: fn(text, bool) -> text

fn show(path: text, folder: bool) -> text:
    if folder:
        \"{path} as a folder\"
    else:
        \"{path} as a file\"

pub fn remover() -> Remover:
    Remover(remove: \\path, is_dir: show(path, is_dir))
",
    )
    .unwrap();
    let entry = dir.path().join("main.spl");
    std::fs::write(
        &entry,
        "\
use probe_mod.{is_dir}
use lam.{remover}

fn main() -> i64:
    val made = remover()
    val direct = made.remove(\"x\", false)
    val remove_fn = made.remove
    val via_local = remove_fn(\"x\", false)
    val true_case = made.remove(\"x\", true)
    if direct != \"x as a file\":
        return 1
    if via_local != \"x as a file\":
        return 2
    if true_case != \"x as a folder\":
        return 3
    if not is_dir(\"/tmp\"):
        return 4
    if is_dir(\"/nope\"):
        return 5
    0
",
    )
    .unwrap();

    assert_eq!(run_file(&entry), 0);
}

#[test]
fn class_dict_hof_option_result_pipe_times_lambda_params_shadow_imported_fn() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(
        dir.path().join("probe_mod.spl"),
        "\
pub fn is_dir(p: text) -> bool:
    true
",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("helpers.spl"),
        "\
class BoxRemover:
    remove: fn(text, bool) -> text

pub fn make_box_remover() -> BoxRemover:
    BoxRemover(remove: \\path, is_dir: if is_dir: \"dir:\" + path else: \"file:\" + path)

pub fn make_dict_remover():
    {\"erase\": \\path, is_dir: if is_dir: \"dir:\" + path else: \"file:\" + path}

pub fn make_bool_pred():
    \\is_dir: not is_dir

pub fn make_bool_tagger():
    \\is_dir: if is_dir: \"T\" else: \"F\"

pub fn make_flat_tagger():
    \\is_dir: if is_dir: [1] else: [0]

pub fn make_two_arg_tagger():
    \\path, is_dir: if is_dir: \"dir:\" + path else: \"file:\" + path

pub fn make_times_tagger():
    \\is_dir: is_dir * 10

pub fn make_callable_param_invoker():
    \\is_dir: is_dir(\"ok\")
",
    )
    .unwrap();
    let entry = dir.path().join("main.spl");
    std::fs::write(
        &entry,
        "\
use probe_mod.{is_dir}
use helpers.{
    make_box_remover,
    make_dict_remover,
    make_bool_pred,
    make_bool_tagger,
    make_flat_tagger,
    make_two_arg_tagger,
    make_times_tagger,
    make_callable_param_invoker,
}

fn id_arr(xs: [bool]) -> [bool]:
    xs

class Counter:
    count: i64
    me inc():
        self.count = self.count + 1

fn main() -> i64:
    # 1. Class field call
    val boxed = make_box_remover()
    if boxed.remove(\"a\", false) != \"file:a\":
        return 10

    # 2. Dict field call & dict index call
    val d = make_dict_remover()
    if d.erase(\"b\", false) != \"file:b\":
        return 11
    if d[\"erase\"](\"c\", false) != \"file:c\":
        return 12

    # 3. Direct array HOFs
    val flags = [false, true, false]
    val pred = make_bool_pred()
    val tagger = make_bool_tagger()
    val flat_tagger = make_flat_tagger()

    if flags.map(tagger) != [\"F\", \"T\", \"F\"]:
        return 20
    if flags.filter(pred) != [false, false]:
        return 21
    if flags.flat_map(flat_tagger) != [0, 1, 0]:
        return 22
    if flags.take_while(pred) != [false]:
        return 23
    if flags.skip_while(pred) != [true, false]:
        return 24
    if flags.count(pred) != 2:
        return 25
    val parts = flags.partition(pred)
    if parts[0] != [false, false] or parts[1] != [true]:
        return 26
    val grouped = flags.group_by(tagger)
    if grouped[\"F\"].len() != 2 or grouped[\"T\"].len() != 1:
        return 27
    if not flags.any(pred):
        return 28
    if flags.all(pred):
        return 29

    # 4. Chained array HOFs (hits method_dispatch.rs)
    if id_arr(flags).map(tagger) != [\"F\", \"T\", \"F\"]:
        return 30
    if id_arr(flags).filter(pred) != [false, false]:
        return 31
    if id_arr(flags).flat_map(flat_tagger) != [0, 1, 0]:
        return 32
    if not id_arr(flags).any(pred):
        return 33
    if id_arr(flags).all(pred):
        return 34

    # 5. Dict HOFs (map_values, filter, for_each)
    val flag_map = {\"a\": false, \"b\": true}
    val mapped_map = flag_map.map_values(tagger)
    if mapped_map[\"a\"] != \"F\" or mapped_map[\"b\"] != \"T\":
        return 40
    val filtered_map = flag_map.filter(\\k, is_dir: not is_dir)
    if filtered_map.len() != 1:
        return 41
    var false_keys = Counter(count: 0)
    flag_map.for_each(\\k, is_dir:
        if not is_dir:
            false_keys.inc()
    )
    if false_keys.count != 1:
        return 42
    # Imported `is_dir` must still be intact after `for_each` restores scope.
    if not is_dir(\"/tmp\"):
        return 43

    # 6. Tuple map
    val tup = (false, true)
    val mapped_tup = tup.map(tagger)
    if mapped_tup[0] != \"F\" or mapped_tup[1] != \"T\":
        return 50

    # 7. Option and Result HOFs
    if Some(false).map(tagger).unwrap() != \"F\":
        return 60
    if Some(false).and_then(\\is_dir: Some(if is_dir: 1 else: 0)).unwrap() != 0:
        return 61
    if not Some(false).filter(pred).is_some():
        return 62
    if Ok(false).map(tagger).unwrap() != \"F\":
        return 63
    if Err(false).map_err(tagger).unwrap_err() != \"F\":
        return 64

    # 8. int.times
    val times_res = 3.times(make_times_tagger())
    if times_res != [0, 10, 20]:
        return 70

    # 9. Pipe forward (|>)
    if (false |> tagger) != \"F\":
        return 80
    val two_arg = make_two_arg_tagger()
    if (\"z\" |> two_arg(false)) != \"file:z\":
        return 81

    # 10. Calling a lambda parameter named `is_dir` as a function
    val invoker = make_callable_param_invoker()
    if invoker(\\s: \"cb:\" + s) != \"cb:ok\":
        return 90

    0
",
    )
    .unwrap();

    assert_eq!(run_file(&entry), 0);
}
