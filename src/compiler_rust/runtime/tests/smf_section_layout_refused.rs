//! `simple run x.smf` uses this loader. A file of the pure-Simple `SmfWriter`
//! has section entries of 64 bytes; read as 56 its relocation section was
//! missed and the unpatched code was run.

use simple_runtime::loader::smf::{
    hash_name, Platform, RelocationType, SectionType, SmfHeader, SmfRelocation, SmfSection, SmfSymbol, SymbolBinding,
    SymbolType, SECTION_FLAG_EXEC, SECTION_FLAG_READ, SMF_FLAG_EXECUTABLE, SMF_MAGIC,
};
use simple_runtime::loader::ModuleLoader;
use std::mem::{size_of, zeroed};

const HOST_ARCH: u8 = if cfg!(target_arch = "x86_64") { 0 } else { 1 };
const CODE_SIZE: usize = 8;

fn load(bytes: &[u8]) -> Result<(), String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("module.smf");
    std::fs::write(&path, bytes).unwrap();
    ModuleLoader::new().load(&path).map(|_| ()).map_err(|e| e.to_string())
}

fn assert_refused(bytes: &[u8], reason: &str) {
    let message = load(bytes).expect_err("module.smf was loaded");
    assert!(message.contains("module.smf") && message.contains(reason), "{message}");
}

/// Made by `smf_group_object_from_bytes_v1`: one Code section with an unpatched
/// `bl`, and its relocation section. Only the layout is judged, so the arch
/// byte is set to the host. Returns the file and the offset of its header.
fn pure_simple_smf() -> (Vec<u8>, usize) {
    let mut bytes = include_bytes!("fixtures/pure_simple_call_aarch64.smf").to_vec();
    let header = bytes.len() - 96;
    assert_eq!(&bytes[header..header + 4], SMF_MAGIC);
    bytes[header + 7] = HOST_ARCH;
    (bytes, header)
}

fn push<T: Copy>(out: &mut Vec<u8>, value: &T) {
    out.extend_from_slice(unsafe { std::slice::from_raw_parts(value as *const T as *const u8, size_of::<T>()) });
}

/// A file as the linker of this toolchain lays it out: header, section table,
/// contents, symbols. `sections` is 1 (code) or 2 (code and one relocation).
fn own_smf(sections: usize) -> Vec<u8> {
    let code = SmfHeader::SIZE + sections * size_of::<SmfSection>();
    let reloc = code + CODE_SIZE;
    let symbols = reloc + (sections - 1) * size_of::<SmfRelocation>();
    let mut header: SmfHeader = unsafe { zeroed() };
    header.magic = *SMF_MAGIC;
    header.version_minor = 1;
    header.platform = Platform::Any as u8;
    header.arch = HOST_ARCH;
    header.flags = SMF_FLAG_EXECUTABLE;
    header.section_count = sections as u32;
    header.section_table_offset = SmfHeader::SIZE as u64;
    header.symbol_table_offset = symbols as u64;
    header.symbol_count = 1;
    header.exported_count = 1;
    let section = |section_type, offset: usize, size: usize| SmfSection {
        section_type,
        flags: SECTION_FLAG_READ | SECTION_FLAG_EXEC,
        offset: offset as u64,
        size: size as u64,
        virtual_size: size as u64,
        alignment: 8,
        name: [0; 16],
    };
    let mut symbol: SmfSymbol = unsafe { zeroed() };
    symbol.name_hash = hash_name("main");
    symbol.sym_type = SymbolType::Function;
    symbol.binding = SymbolBinding::Global;
    symbol.size = CODE_SIZE as u64;

    let mut out = Vec::new();
    push(&mut out, &header);
    push(&mut out, &section(SectionType::Code, code, CODE_SIZE));
    if sections == 2 {
        push(&mut out, &section(SectionType::Reloc, reloc, size_of::<SmfRelocation>()));
    }
    out.extend_from_slice(&[0; CODE_SIZE]);
    if sections == 2 {
        let entry = SmfRelocation {
            offset: 0,
            symbol_index: 0,
            reloc_type: RelocationType::Abs64,
            addend: 0,
        };
        push(&mut out, &entry);
    }
    push(&mut out, &symbol);
    out.extend_from_slice(b"main\0");
    out
}

#[test]
fn refuses_64_byte_section_entries() {
    assert_refused(&pure_simple_smf().0, "section entries of 64 bytes");
}

#[test]
fn refuses_64_byte_section_entries_with_one_section() {
    // The same file with a section table of one entry, its Code section.
    let (mut bytes, header) = pure_simple_smf();
    let table = u64::from_le_bytes(bytes[header + 24..header + 32].try_into().unwrap());
    bytes[header + 16..header + 20].copy_from_slice(&1u32.to_le_bytes());
    bytes[header + 32..header + 40].copy_from_slice(&(table + 64).to_le_bytes());
    assert_refused(&bytes, "section entries of 64 bytes");
}

#[test]
fn loads_own_files() {
    // With one section and eight code bytes the symbols start 64 bytes after
    // the table, as in the other layout. That file must still load.
    load(&own_smf(1)).unwrap();
    load(&own_smf(2)).unwrap();
}

#[test]
fn refuses_a_relocation_section_it_cannot_apply() {
    let entry = SmfHeader::SIZE + size_of::<SmfSection>();
    let reloc = entry + size_of::<SmfSection>() + CODE_SIZE;
    let patched = |at: usize, value: u8| {
        let mut bytes = own_smf(2);
        bytes[at] = value;
        bytes
    };
    assert_refused(&patched(entry, 0), "section 1 has unknown type 0");
    assert_refused(&patched(reloc + 12, 77), "relocation 0 has unknown type 77");
    assert_refused(&patched(entry + 16, 23), "relocation section 1 has 23 bytes");
}

#[test]
fn refuses_files_for_another_machine() {
    let for_machine = |arch: u8| {
        let mut bytes = own_smf(1);
        bytes[7] = arch;
        bytes
    };
    assert_refused(&for_machine(8), "unknown machine 8");
    assert_refused(&for_machine(255), "unknown machine 255");
    let other = 1 - HOST_ARCH;
    assert_eq!(load(&for_machine(other)).unwrap_err(), "incompatible architecture");
}
