#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct SmfSection {
    pub section_type: SectionType,
    pub flags: u32,
    pub offset: u64,
    pub size: u64,
    pub virtual_size: u64,
    pub alignment: u64,
    pub name: [u8; 16],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum SectionType {
    Code = 1,
    Data = 2,
    RoData = 3,
    Bss = 4,
    Reloc = 5,
    SymTab = 6,
    StrTab = 7,
    Debug = 8,
    TypeInfo = 9,
    Version = 10,
    SrcMap = 11,
    TemplateCode = 12,
    TemplateMeta = 13,
    /// FR-DRIVER-0004: `.drv_manifest` section. Payload is a DRVS record
    /// (magic 0x44525653, 64-byte header + 8 * device_count bytes)
    /// produced by the compiler's @driver / @native_lib codegen glue and
    /// decoded by `std.driver.loader::decode_manifest`. Kept in sync with
    /// the spl `SectionType` in `70.backend/linker/smf_writer.spl`.
    DrvManifest = 14,
    /// Startup launch metadata section (SDN text), wire byte 15.
    LaunchMeta = 15,
    /// Aspect-facet dynload design §12.1: `.aspect_pack` carries an
    /// aspect-pack container (SMFAPK1 directory + independently deflated
    /// module chunks). Kept in sync with the spl `SectionType` in
    /// `70.backend/linker/smf_writer.spl`.
    AspectPackDirectory = 16,
    /// `.interp_snapshot`: the interpreter fallback snapshot of a standalone
    /// SMF whose hybrid transform routed one or more functions to
    /// `rt_interp_call`. Payload is a UTF-8 JSON record
    /// (`{"version":1,"path":...,"source":...}`) holding the entry source the
    /// SMF was compiled from; the driver re-seeds the interpreter definitions
    /// from it before running the module, so the routed calls resolve. Kept
    /// in sync with the spl `SectionType` in `70.backend/linker/smf_writer.spl`.
    /// Bug: doc/08_tracking/bug/smf_standalone_interp_fallback_functions_unavailable_2026-06-14.md
    InterpSnapshot = 17,
}

impl SmfSection {
    /// Decodes entry `idx` of the section table of a file that will be run.
    ///
    /// The pure-Simple `SmfWriter` writes entries of 64 bytes, this toolchain
    /// reads 56. It puts every section before the table and the symbols right
    /// behind it; the writers here put the sections behind the table. Reading
    /// such a file as 56 misses its relocation section, so it is refused.
    pub fn decode(
        entry: &[u8; std::mem::size_of::<SmfSection>()],
        idx: u32,
        count: u32,
        table_offset: u64,
        symbol_table_offset: u64,
    ) -> Result<SmfSection, String> {
        // Bytes to a type outside the enum would be undefined behaviour.
        if !(SectionType::Code as u8..=SectionType::InterpSnapshot as u8).contains(&entry[0]) {
            return Err(format!("section {idx} has unknown type {}", entry[0]));
        }
        let section = unsafe { std::ptr::read_unaligned(entry.as_ptr() as *const SmfSection) };
        let behind_wide_table = table_offset.checked_add(64 * count as u64);
        if idx == 0 && section.offset < table_offset && behind_wide_table == Some(symbol_table_offset) {
            return Err(format!(
                "section entries of 64 bytes, this loader reads {}; the file was not written by this toolchain",
                entry.len()
            ));
        }
        Ok(section)
    }

    pub fn name_str(&self) -> &str {
        let end = self.name.iter().position(|&b| b == 0).unwrap_or(self.name.len());
        std::str::from_utf8(&self.name[..end]).unwrap_or("")
    }

    pub fn is_executable(&self) -> bool {
        self.flags & SECTION_FLAG_EXEC != 0
    }

    pub fn is_writable(&self) -> bool {
        self.flags & SECTION_FLAG_WRITE != 0
    }
}

pub const SECTION_FLAG_READ: u32 = 0x01;
pub const SECTION_FLAG_WRITE: u32 = 0x02;
pub const SECTION_FLAG_EXEC: u32 = 0x04;
