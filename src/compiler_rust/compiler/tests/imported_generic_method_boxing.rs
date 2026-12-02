//! Cross-module generic method parameter boxing/unboxing regression tests.
//!
//! When a generic class/struct/enum/impl method (e.g. `AttributeStoreV1<T>.set`)
//! is defined in another module, `ImportLoader` must populate
//! `HirModule::imported_method_param_types` so `MirLowerer::function_param_types`
//! coerces cross-module method arguments (boxing raw scalars into `ANY`/`T`
//! slots and unboxing `ANY` values into raw scalar slots) identically to
//! same-module calls.

use std::path::PathBuf;
use simple_compiler::hir::{Lowerer, TypeId};
use simple_compiler::mir::{self, MirInst};
use simple_compiler::module_resolver::ModuleResolver;
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};

struct BootstrapEnvironment(Vec<(&'static str, Option<std::ffi::OsString>)>);

impl BootstrapEnvironment {
    fn enter() -> Self {
        let previous = ["SIMPLE_BOOTSTRAP", "SIMPLE_NO_STUB_FALLBACK"]
            .into_iter()
            .map(|name| {
                let value = std::env::var_os(name);
                std::env::set_var(name, "1");
                (name, value)
            })
            .collect();
        Self(previous)
    }
}

impl Drop for BootstrapEnvironment {
    fn drop(&mut self) {
        for (name, previous) in &self.0 {
            match previous {
                Some(value) => std::env::set_var(name, value),
                None => std::env::remove_var(name),
            }
        }
    }
}

#[test]
fn imported_impl_and_body_method_param_types_coerce_cross_module_calls() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().to_path_buf();
    let src = root.join("src");
    std::fs::create_dir_all(&src).unwrap();

    let store_path = src.join("store.spl");
    std::fs::write(
        &store_path,
        "\
pub class Store<T>:
    slots: [T?]

impl Store<T>:
    pub me set(node: i64, value: T) -> bool:
        true

pub class BodyBox<T>:
    v: T?

    pub me put(value: T):
        self.v = Some(value)

    pub fn read() -> T?:
        self.v

    pub fn add_one_raw(x: i64) -> i64:
        x + 1
",
    )
    .unwrap();

    let main_path = src.join("main.spl");
    let main_src = "\
use store.{Store, BodyBox}

fn probe(s: Store<i64>, b: BodyBox<i64>) -> i64:
    val _ok = s.set(3, 9000000000)
    b.put(9000000000)
    if val rv = b.read():
        return b.add_one_raw(rv)
    0
";
    std::fs::write(&main_path, main_src).unwrap();

    let ast = simple_parser::Parser::new(main_src).parse().unwrap();
    let resolver = ModuleResolver::new(root, src);
    let mut lowerer = Lowerer::with_module_resolver(resolver, main_path);
    lowerer.set_strict_mode(false);
    let hir = lowerer.lower_module(&ast).expect("HIR lower must succeed");

    assert_eq!(
        hir.imported_method_param_types.get("Store.set").map(Vec::as_slice),
        Some(&[TypeId::I64, TypeId::ANY][..]),
        "Store.set param types must propagate across module imports"
    );
    assert_eq!(
        hir.imported_method_param_types.get("BodyBox.put").map(Vec::as_slice),
        Some(&[TypeId::ANY][..]),
        "BodyBox.put param types must propagate across module imports"
    );
    assert_eq!(
        hir.imported_method_param_types
            .get("BodyBox.add_one_raw")
            .map(Vec::as_slice),
        Some(&[TypeId::I64][..]),
        "BodyBox.add_one_raw param types must propagate across module imports"
    );

    let mir_mod = mir::lower_to_mir(&hir).expect("MIR lower must succeed");
    let probe = mir_mod
        .functions
        .iter()
        .find(|f| f.name == "probe")
        .expect("probe function");
    let insts: Vec<&MirInst> = probe.blocks.iter().flat_map(|b| &b.instructions).collect();
    let boxed: Vec<_> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::BoxInt { dest, .. } => Some(*dest),
            _ => None,
        })
        .collect();
    let unboxed: Vec<_> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::UnboxInt { dest, .. } => Some(*dest),
            _ => None,
        })
        .collect();

    assert!(
        insts.iter().any(|i| matches!(
            i,
            MirInst::MethodCallStatic { func_name, args, .. }
                if func_name == "Store.set" && args.len() == 2 && !boxed.contains(&args[0]) && boxed.contains(&args[1])
        )),
        "Store.set must keep node raw and BoxInt value: {insts:#?}"
    );
    assert!(
        insts.iter().any(|i| matches!(
            i,
            MirInst::MethodCallStatic { func_name, args, .. }
                if func_name == "BodyBox.put" && args.len() == 1 && boxed.contains(&args[0])
        )),
        "BodyBox.put must BoxInt value: {insts:#?}"
    );
    assert!(
        insts.iter().any(|i| matches!(
            i,
            MirInst::MethodCallStatic { func_name, args, .. }
                if func_name == "BodyBox.add_one_raw" && args.len() == 1 && unboxed.contains(&args[0])
        )),
        "BodyBox.add_one_raw must UnboxInt erased argument: {insts:#?}"
    );
}

#[test]
fn imported_method_param_types_collision_drops_entry_instead_of_miscoercing() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().to_path_buf();
    let src = root.join("src");
    std::fs::create_dir_all(&src).unwrap();

    std::fs::write(
        src.join("a.spl"),
        "pub class Clash:\n    x: i64\n\nimpl Clash:\n    pub fn take(v: i64) -> i64:\n        v\n",
    )
    .unwrap();
    std::fs::write(
        src.join("b.spl"),
        "pub class Clash:\n    x: text\n\nimpl Clash:\n    pub fn take(v: text) -> i64:\n        0\n",
    )
    .unwrap();
    let main_path = src.join("main.spl");
    let main_src = "use a.{Clash}\nuse b.{Clash}\n\nfn main() -> i64:\n    0\n";
    std::fs::write(&main_path, main_src).unwrap();

    let ast = simple_parser::Parser::new(main_src).parse().unwrap();
    let resolver = ModuleResolver::new(root, src);
    let mut lowerer = Lowerer::with_module_resolver(resolver, main_path);
    lowerer.set_strict_mode(false);
    let hir = lowerer.lower_module(&ast).expect("HIR lower must succeed");
    assert!(
        !hir.imported_method_param_types.contains_key("Clash.take"),
        "disagreeing imported method signatures must be dropped: {:?}",
        hir.imported_method_param_types.get("Clash.take")
    );
}

#[test]
fn imported_generic_method_boxing_cranelift_native() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let source = repo.join("test/fixtures/native/imported_generic_method_boxing");
    let temporary = tempfile::tempdir().unwrap();
    let executable = temporary.path().join(if cfg!(windows) { "probe.exe" } else { "probe" });
    let _environment = BootstrapEnvironment::enter();
    let result = NativeProjectBuilder::new(repo, executable.clone())
        .config(NativeBuildConfig {
            backend: "cranelift".to_string(),
            runtime_bundle: "core-c-bootstrap".to_string(),
            entry_closure: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(temporary.path().join("native-cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(source.clone())
        .entry_file(source.join("main.spl"))
        .build()
        .expect("cranelift native build must succeed");
    assert_eq!(result.failed, 0);
    let run = std::process::Command::new(executable).output().unwrap();
    assert!(
        run.status.success(),
        "status={} stdout={} stderr={}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "imported-generic-method-boxing PASS"
    );
}
