//! A module variable lies on a word boundary. A collector that scans the data
//! sections word by word (SimpleOS) otherwise misses the pointer it holds.

use object::{Object, ObjectSection, ObjectSymbol, SectionKind};
use simple_common::target::{Target, TargetArch, TargetOS};
use simple_compiler::codegen::Codegen;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
trait Named:
    fn id() -> i64

struct Tag:
    n: i64

impl Named for Tag:
    fn id() -> i64:
        self.n

var FLAG: bool = true
var READY: bool = false
var SMALL: i32 = 7
var COUNT: i64 = 40
var ZERO: i64 = 0
var RATIO: f64 = 1.5
var LABEL: text = "abc"
var LIST: [u8] = []
val LIMIT: i64 = 9
val NAMES: [text] = ["a", "bcd"]

fn total() -> i64:
    val named: Named = Tag(n: 3)
    COUNT + ZERO + LIMIT + LABEL.len() + LIST.len() + NAMES.len() + named.id()
"#;

const VARIABLES: [&str; 10] = [
    "FLAG", "READY", "SMALL", "COUNT", "ZERO", "RATIO", "LABEL", "LIST", "LIMIT", "NAMES",
];

fn module() -> mir::MirModule {
    let ast = Parser::new(SOURCE).parse().expect("fixture parses");
    mir::lower_to_mir(&hir::lower(&ast).expect("fixture HIR")).expect("fixture MIR")
}

/// Every variable and method table is at a multiple of 8, in a section that
/// keeps it there when the linker places it. Returns the number of method tables.
fn assert_word_aligned(bytes: &[u8], what: &str) -> usize {
    let file = object::File::parse(bytes).expect("emitted object");
    let mut found = 0;
    let mut tables = 0;
    for symbol in file.symbols() {
        let Ok(name) = symbol.name() else { continue };
        let is_table = name.contains("vtable");
        if !(is_table || VARIABLES.contains(&name)) {
            continue;
        }
        let Some(index) = symbol.section_index() else { continue };
        let section = file.section_by_index(index).expect("section");
        if section.kind() == SectionKind::Text {
            continue;
        }
        found += usize::from(!is_table);
        tables += usize::from(is_table);
        assert_eq!(
            (symbol.address() - section.address()) % 8,
            0,
            "{what}: offset of {name}"
        );
        assert!(
            section.align() >= 8,
            "{what}: {name} is in {} with alignment {}",
            section.name().unwrap_or("?"),
            section.align()
        );
    }
    assert_eq!(found, VARIABLES.len(), "{what}: variables found");
    tables
}

#[test]
fn cranelift_places_module_variables_on_a_word_boundary() {
    let module = module();
    for (arch, os) in [
        (TargetArch::X86_64, TargetOS::Linux),
        (TargetArch::Aarch64, TargetOS::Linux),
        (TargetArch::Riscv64, TargetOS::Linux),
        (TargetArch::X86_64, TargetOS::Windows),
    ] {
        let bytes = Codegen::for_target(Target::new(arch, os))
            .expect("target backend")
            .compile_module(&module)
            .expect("object");
        let what = format!("cranelift {arch:?} {os:?}");
        assert!(assert_word_aligned(&bytes, &what) > 0, "{what}: no method table found");
    }
}

#[cfg(feature = "llvm")]
#[test]
fn llvm_places_module_variables_on_a_word_boundary() {
    use simple_compiler::codegen::{backend_trait::NativeBackend, llvm::LlvmBackend};
    let mut backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).expect("llvm backend");
    let bytes = backend.compile(&module()).expect("object");
    // LLVM leaves no symbol for a method table that only this module uses.
    assert_word_aligned(&bytes, "llvm");
}

/// A linked program prints where the variables ended up. An odd-sized object
/// comes first, so data that asks for no alignment lands off the boundary.
#[cfg(target_os = "linux")]
#[test]
fn linked_module_variables_have_word_addresses() {
    use std::process::Command;
    let dir = tempfile::tempdir().unwrap();
    let path = |name: &str| dir.path().join(name);
    std::fs::write(path("odd.c"), "char odd_data = 1; char odd_bss;\n").unwrap();
    std::fs::write(
        path("show.c"),
        "#include <stdio.h>\nextern char FLAG[], READY[], COUNT[], LIST[];\n\
         int main(void) { printf(\"%p %p %p %p\\n\", FLAG, READY, COUNT, LIST); return 0; }\n",
    )
    .unwrap();
    let object = Codegen::for_target(Target::host())
        .unwrap()
        .compile_module(&module())
        .unwrap();
    std::fs::write(path("module.o"), object).unwrap();
    // Only addresses are read, so the runtime calls may stay unresolved; in a
    // static program nothing looks them up at start.
    let link = Command::new("clang")
        .current_dir(dir.path())
        .args(["-fuse-ld=lld", "-static", "-Wl,--unresolved-symbols=ignore-all"])
        .args(["odd.c", "module.o", "show.c", "-o", "show"])
        .output()
        .expect("clang runs");
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    let run = Command::new(path("show")).output().expect("program runs");
    assert!(run.status.success(), "{:?}", run.status);
    let printed = String::from_utf8(run.stdout).unwrap();
    println!("FLAG READY COUNT LIST: {printed}");
    let addresses: Vec<u64> = printed
        .split_whitespace()
        .map(|word| u64::from_str_radix(word.trim_start_matches("0x"), 16).unwrap())
        .collect();
    assert_eq!(addresses.len(), 4);
    assert!(addresses.iter().all(|address| address % 8 == 0), "{printed}");
}
