//! Object file parsing for SMF generation
//!
//! Parses ELF, Mach-O, and COFF object files produced by Cranelift
//! and extracts sections, symbols, and relocations for SMF generation.

use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind, SymbolKind};
use std::collections::{HashMap, HashSet};
use thiserror::Error;

use super::smf_writer::{
    DataSectionKind, RelocationType, SectionType, SmfRelocation, SmfSection, SmfSymbol, SymbolBinding, SymbolType,
    SECTION_FLAG_EXEC, SECTION_FLAG_READ, SECTION_FLAG_WRITE,
};

#[derive(Error, Debug)]
pub enum ObjectParseError {
    #[error("Failed to parse object file: {0}")]
    ParseError(#[from] object::Error),

    #[error("Unsupported relocation type: {0}")]
    UnsupportedRelocation(u32),

    #[error("Invalid section: {0}")]
    InvalidSection(String),

    #[error("Symbol not found: {0}")]
    SymbolNotFound(String),
}

pub type ParseResult<T> = Result<T, ObjectParseError>;

/// Parsed object file data
#[derive(Debug, Clone)]
pub struct ParsedObject {
    pub sections: Vec<SmfSection>,
    pub symbols: Vec<SmfSymbol>,
    pub relocations: Vec<SmfRelocation>,
    pub section_name_to_index: HashMap<String, usize>,
    pub symbol_name_to_index: HashMap<String, usize>,
}

impl ParsedObject {
    /// Create empty parsed object
    pub fn new() -> Self {
        Self {
            sections: Vec::new(),
            symbols: Vec::new(),
            relocations: Vec::new(),
            section_name_to_index: HashMap::new(),
            symbol_name_to_index: HashMap::new(),
        }
    }

    /// Parse an object file into SMF-compatible structures
    pub fn parse(data: &[u8]) -> ParseResult<Self> {
        let obj_file = object::File::parse(data)?;
        let mut parsed = Self::new();
        let mut object_section_to_parsed = HashMap::new();

        // Phase 0 (Windows COFF only): recognize `.refptr.SYMBOL` pointer
        // stubs. The `object` crate's COFF writer lowers every GotRelative
        // relocation into an 8-byte `.refptr.SYMBOL` slot placed in its own
        // `.rdata$.refptr` section carrying a single DIR64 (Absolute)
        // relocation to the real symbol (vendor object-0.36.7
        // write/coff/object.rs, coff_add_stub_symbol). SMF has no
        // data-section relocations, so parsing those sections as-is fails
        // with "relocation source section .rdata$.refptr is not executable
        // code" — but SMF does have a GOT (RelocationType::GotPcRel; the
        // loader materializes pointer slots). Invert the writer's lowering:
        // drop the stub sections and stub symbols, and turn each code
        // relocation that targets a stub into a GotPcRel relocation against
        // the real symbol — exactly what the ELF object for the same input
        // carries (R_X86_64_GOTPCREL, addend -4; COFF REL32 also reads back
        // as addend -4). ELF/Mach-O objects never contain these sections, so
        // this pass is a structural no-op off Windows. Only sections that
        // match the stub shape EXACTLY (name prefix + exactly one Absolute
        // relocation targeting a symbol) are handled; anything else falls
        // through to the existing fail-closed error below.
        let mut refptr_stub_sections: HashMap<object::SectionIndex, object::SymbolIndex> = HashMap::new();
        for section in obj_file.sections() {
            let name = section.name().unwrap_or("");
            if !name.starts_with(".rdata$.refptr") {
                continue;
            }
            let mut relocs = section.relocations();
            let Some((_, reloc)) = relocs.next() else {
                continue;
            };
            if relocs.next().is_some() {
                continue; // not the single-pointer stub shape; fail closed below
            }
            if reloc.kind() != object::RelocationKind::Absolute {
                continue;
            }
            if let RelocationTarget::Symbol(target) = reloc.target() {
                refptr_stub_sections.insert(section.index(), target);
            }
        }

        // Phase 1: Parse sections
        for section in obj_file.sections() {
            if section.kind() == SectionKind::Metadata {
                continue; // Skip debug/metadata sections
            }
            if refptr_stub_sections.contains_key(&section.index()) {
                continue; // COFF refptr stub — replaced by a GotPcRel reloc below
            }

            let name = section.name().unwrap_or("<unnamed>").to_string();
            let mut section_data = section.data().unwrap_or(&[]).to_vec();

            let (section_type, flags, data_kind) = match section.kind() {
                SectionKind::Text => (SectionType::Code, SECTION_FLAG_READ | SECTION_FLAG_EXEC, None),
                SectionKind::Data => {
                    if (name == ".data.rel.ro" || name.starts_with(".data.rel.ro."))
                        && section.relocations().next().is_some()
                    {
                        // ELF `.data.rel.ro` / `.data.rel.ro.<subsection>` carries
                        // SHF_ALLOC | SHF_WRITE so the dynamic linker can relocate
                        // it before RELRO sealing; `object::read::elf` classifies
                        // it as `SectionKind::Data` instead of
                        // `ReadOnlyDataWithRel`. Promote it into the flattened
                        // code buffer identically to `ReadOnlyDataWithRel`, while
                        // keeping genuinely writable `.data*` relocations
                        // fail-closed.
                        (SectionType::Code, SECTION_FLAG_READ, None)
                    } else {
                        (
                            SectionType::Data,
                            SECTION_FLAG_READ | SECTION_FLAG_WRITE,
                            Some(DataSectionKind::Mutable),
                        )
                    }
                }
                SectionKind::ReadOnlyData | SectionKind::ReadOnlyDataWithRel | SectionKind::ReadOnlyString => {
                    if section.relocations().next().is_some() {
                        // SMF relocations address the flattened code buffer
                        // only. Read-only data that carries relocations (a
                        // COFF `.rdata$<sub>` pointer table) is laid into that
                        // buffer so its relocations stay representable.
                        (SectionType::Code, SECTION_FLAG_READ, None)
                    } else {
                        (SectionType::RoData, SECTION_FLAG_READ, Some(DataSectionKind::ReadOnly))
                    }
                }
                SectionKind::UninitializedData => {
                    section_data.resize(section.size() as usize, 0);
                    (
                        SectionType::Bss,
                        SECTION_FLAG_READ | SECTION_FLAG_WRITE,
                        Some(DataSectionKind::Mutable),
                    )
                }
                _ => continue, // Skip other section types
            };

            let smf_section = SmfSection {
                name: name.clone(),
                section_type,
                flags,
                data: section_data,
                alignment: section.align() as u32,
            };

            let index = parsed.sections.len();
            parsed.section_name_to_index.insert(name, index);
            parsed.sections.push(smf_section);
            object_section_to_parsed.insert(section.index(), index);
        }

        // SMF loads all code sections into one contiguous code buffer. Object
        // symbols and relocation offsets are section-relative, so normalize
        // them to that flattened layout before serializing the SMF.
        let first_code_section = parsed
            .sections
            .iter()
            .position(|section| section.section_type == SectionType::Code)
            .map(|index| (index as u16) + 1);
        let mut code_offset = 0u64;
        let mut code_layout = HashMap::new();
        let mut previous_code: Option<usize> = None;
        for index in 0..parsed.sections.len() {
            if parsed.sections[index].section_type != SectionType::Code {
                continue;
            }
            // Promoted read-only data (no EXEC flag) is aligned inside the
            // flat buffer by padding the previous code section; real code
            // sections keep the existing as-is concatenation.
            let is_promoted_data = parsed.sections[index].flags & SECTION_FLAG_EXEC == 0;
            let align = if is_promoted_data { u64::from(parsed.sections[index].alignment.max(1)) } else { 1 };
            let pad = (align - code_offset % align) % align;
            if pad > 0 {
                if let Some(prev) = previous_code {
                    let fill = if parsed.sections[prev].flags & SECTION_FLAG_EXEC != 0 { 0xcc } else { 0 };
                    let new_len = parsed.sections[prev].data.len() + pad as usize;
                    parsed.sections[prev].data.resize(new_len, fill);
                    code_offset += pad;
                }
            }
            code_layout.insert(index, code_offset);
            code_offset += parsed.sections[index].data.len() as u64;
            previous_code = Some(index);
        }

        // Phase 2: Parse symbols
        let mut object_symbol_indices = HashMap::new();
        let mut undefined_symbols = HashSet::new();
        let mut object_section_symbols = Vec::new();
        // COFF `.refptr.SYMBOL` stub symbol -> real target object symbol.
        let mut refptr_stub_symbols: HashMap<object::SymbolIndex, object::SymbolIndex> = HashMap::new();
        for symbol in obj_file.symbols() {
            let object_symbol_index = symbol.index();
            if symbol.kind() == SymbolKind::Section {
                if let Some(section_index) = symbol.section_index() {
                    object_section_symbols.push((object_symbol_index, section_index));
                }
                continue;
            }
            let name = symbol.name().unwrap_or("<unnamed>").to_string();

            // A `.refptr.SYMBOL` defined inside a recognized stub section is
            // the writer-synthesized pointer slot: don't materialize it as an
            // SMF symbol; redirect references to the real target instead.
            if name.starts_with(".refptr.") {
                if let Some(section_idx) = symbol.section_index() {
                    if let Some(&target) = refptr_stub_sections.get(&section_idx) {
                        refptr_stub_symbols.insert(object_symbol_index, target);
                        continue;
                    }
                }
            }

            // Skip unnamed or invalid symbols
            if name.is_empty() || name == "<unnamed>" {
                continue;
            }

            let binding = if symbol.is_global() {
                SymbolBinding::Global
            } else if symbol.is_local() {
                SymbolBinding::Local
            } else if symbol.is_weak() {
                SymbolBinding::Weak
            } else {
                SymbolBinding::Local
            };

            let sym_type = match symbol.kind() {
                SymbolKind::Text => SymbolType::Function,
                SymbolKind::Data => SymbolType::Data,
                _ => SymbolType::None,
            };

            // Get section index
            let mut value = symbol.address();
            let section_index = if let Some(section_idx) = symbol.section_index() {
                // Find SMF section index from object section index
                let object_section = obj_file.section_by_index(section_idx)?;
                value = value.checked_sub(object_section.address()).ok_or_else(|| {
                    ObjectParseError::InvalidSection(format!("symbol {} address precedes its section base", name))
                })?;
                let parsed_section_index = object_section_to_parsed.get(&section_idx).copied();
                if let Some(offset) = parsed_section_index.and_then(|index| code_layout.get(&index)) {
                    value += offset;
                    first_code_section.unwrap_or(0)
                } else {
                    parsed_section_index.map(|index| (index as u16) + 1).unwrap_or(0)
                }
            } else {
                0 // Undefined symbol
            };

            let smf_symbol = SmfSymbol {
                name: name.clone(),
                binding,
                sym_type,
                section_index,
                value,
                size: symbol.size(),
                layout_phase: 2, // Default to steady phase
                is_event_loop_anchor: false,
                layout_pinned: false,
            };

            let index = parsed.symbols.len();
            if symbol.is_undefined() {
                undefined_symbols.insert(index as u32);
            }
            parsed.symbol_name_to_index.insert(name, index);
            parsed.symbols.push(smf_symbol);
            object_symbol_indices.insert(object_symbol_index, index as u32);
        }

        // Redirect each COFF `.refptr.SYMBOL` stub to the parsed index of its
        // real target so code relocations resolve to the target symbol. A
        // target that was never parsed stays unmapped and phase 3 fails
        // closed with SymbolNotFound.
        for (stub_symbol, target_symbol) in &refptr_stub_symbols {
            if let Some(&parsed_index) = object_symbol_indices.get(target_symbol) {
                object_symbol_indices.insert(*stub_symbol, parsed_index);
            }
        }

        // Some relocatable formats target a section plus an addend instead of
        // a named symbol. Preserve those targets as synthetic local symbols;
        // dropping them leaves Cranelift's placeholder call displacement in
        // place (typically a recursive call to the next instruction).
        let mut section_symbol_indices = HashMap::new();
        for section in obj_file.sections() {
            let Some(&parsed_index) = object_section_to_parsed.get(&section.index()) else {
                continue;
            };
            let (section_index, value) = if let Some(offset) = code_layout.get(&parsed_index) {
                (first_code_section.unwrap_or(0), *offset)
            } else {
                ((parsed_index as u16) + 1, 0)
            };
            let symbol_index = parsed.symbols.len() as u32;
            parsed.symbols.push(SmfSymbol {
                name: format!("__smf_section_{}", section.index().0),
                binding: SymbolBinding::Local,
                sym_type: SymbolType::None,
                section_index,
                value,
                size: section.size(),
                layout_phase: 2,
                is_event_loop_anchor: false,
                layout_pinned: false,
            });
            section_symbol_indices.insert(section.index(), symbol_index);
        }
        for (symbol_index, section_index) in object_section_symbols {
            if let Some(&synthetic_index) = section_symbol_indices.get(&section_index) {
                object_symbol_indices.insert(symbol_index, synthetic_index);
            }
        }

        // Phase 3: Parse relocations
        for section in obj_file.sections() {
            let section_idx = object_section_to_parsed.get(&section.index()).copied();

            if section_idx.is_none() {
                continue; // Skip sections we didn't parse
            }

            for (offset, reloc) in section.relocations() {
                if parsed.sections[section_idx.unwrap()].section_type != SectionType::Code {
                    return Err(ObjectParseError::InvalidSection(format!(
                        "relocation source section {} is not executable code",
                        section.name().unwrap_or("<unnamed>")
                    )));
                }
                let symbol_index = match reloc.target() {
                    RelocationTarget::Symbol(sym_idx) => *object_symbol_indices
                        .get(&sym_idx)
                        .ok_or_else(|| ObjectParseError::SymbolNotFound(format!("object symbol {}", sym_idx.0)))?,
                    RelocationTarget::Section(section_idx) => *section_symbol_indices
                        .get(&section_idx)
                        .ok_or_else(|| ObjectParseError::SymbolNotFound(format!("section {}", section_idx.0)))?,
                    _ => continue,
                };

                // Map object relocation to SMF relocation type. A code
                // relocation that targeted a COFF `.refptr.SYMBOL` stub was a
                // GotRelative before the COFF writer lowered it (REL32 to a
                // pointer slot); restore GotPcRel so the SMF loader
                // materializes the GOT slot the code loads through.
                let targets_refptr_stub = matches!(
                    reloc.target(),
                    RelocationTarget::Symbol(sym_idx) if refptr_stub_symbols.contains_key(&sym_idx)
                );
                let reloc_type = if targets_refptr_stub {
                    RelocationType::GotPcRel
                } else {
                    map_relocation_type(obj_file.architecture(), reloc.kind(), reloc.encoding(), reloc.flags())?
                };

                let smf_reloc = SmfRelocation {
                    offset: section_idx
                        .and_then(|index| code_layout.get(&index).copied())
                        .unwrap_or(0)
                        + offset,
                    symbol_index,
                    reloc_type,
                    addend: reloc.addend(),
                };

                parsed.relocations.push(smf_reloc);
            }
        }

        parsed.drop_unreferenced_imports(undefined_symbols);
        Ok(parsed)
    }

    /// Drop imports that no relocation names. Codegen declares its whole
    /// runtime table in every object, and the object writer keeps each
    /// declaration as an undefined symbol: about 8 KB in every SMF, which put
    /// even a one-function module above the 4096-byte page part limit (bug
    /// ui_build_dyn_page_part_smf_never_below_4096_bytes_2026-12-30).
    fn drop_unreferenced_imports(&mut self, mut unused: HashSet<u32>) {
        for reloc in &self.relocations {
            unused.remove(&reloc.symbol_index);
        }
        if unused.is_empty() {
            return;
        }
        let mut new_index = vec![0u32; self.symbols.len()];
        let mut kept = Vec::with_capacity(self.symbols.len() - unused.len());
        for (old, symbol) in std::mem::take(&mut self.symbols).into_iter().enumerate() {
            if !unused.contains(&(old as u32)) {
                new_index[old] = kept.len() as u32;
                kept.push(symbol);
            }
        }
        self.symbols = kept;
        for reloc in &mut self.relocations {
            reloc.symbol_index = new_index[reloc.symbol_index as usize];
        }
        self.symbol_name_to_index
            .retain(|_, index| !unused.contains(&(*index as u32)));
        for index in self.symbol_name_to_index.values_mut() {
            *index = new_index[*index] as usize;
        }
    }

    /// Get section by name
    pub fn get_section(&self, name: &str) -> Option<&SmfSection> {
        self.section_name_to_index
            .get(name)
            .and_then(|&idx| self.sections.get(idx))
    }

    /// Get symbol by name
    pub fn get_symbol(&self, name: &str) -> Option<&SmfSymbol> {
        self.symbol_name_to_index
            .get(name)
            .and_then(|&idx| self.symbols.get(idx))
    }
}

impl Default for ParsedObject {
    fn default() -> Self {
        Self::new()
    }
}

/// Map object relocation type to SMF relocation type
fn map_relocation_type(
    arch: object::Architecture,
    kind: object::RelocationKind,
    encoding: object::RelocationEncoding,
    flags: object::RelocationFlags,
) -> ParseResult<RelocationType> {
    use object::RelocationEncoding::*;
    use object::RelocationFlags::*;
    use object::RelocationKind::*;

    // ELF r_type numbers are per-machine, and `object` classifies only a few
    // AArch64 ones (CALL26 even as PltRelative, which the generic arm below
    // would turn into x86 Plt32). Map aarch64 ELF by r_type first and fail
    // closed on anything the SMF loader cannot apply (bug
    // smf_aarch64_elf_relocations_dropped_2026-11-13).
    if let (object::Architecture::Aarch64, Elf { r_type }) = (arch, flags) {
        return map_aarch64_elf_relocation(r_type);
    }

    // Map based on relocation kind and encoding
    match (kind, encoding) {
        (Absolute, Generic) => Ok(RelocationType::Abs64),
        (Relative, Generic) => Ok(RelocationType::Pc32),
        (Relative, AArch64Call) => Ok(RelocationType::Arm64Branch26),
        (PltRelative, _) => Ok(RelocationType::Plt32),
        (Got, _) | (GotRelative, _) => Ok(RelocationType::GotPcRel),
        _ => match flags {
            MachO { r_type, .. } => match r_type {
                object::macho::ARM64_RELOC_BRANCH26 => Ok(RelocationType::Arm64Branch26),
                object::macho::ARM64_RELOC_PAGE21 => Ok(RelocationType::Arm64Page21),
                object::macho::ARM64_RELOC_PAGEOFF12 => Ok(RelocationType::Arm64PageOff12),
                object::macho::ARM64_RELOC_GOT_LOAD_PAGE21 => Ok(RelocationType::Arm64GotLoadPage21),
                object::macho::ARM64_RELOC_GOT_LOAD_PAGEOFF12 => Ok(RelocationType::Arm64GotLoadPageOff12),
                _ => Ok(RelocationType::None),
            },
            _ => {
                // Default to none for unknown types
                Ok(RelocationType::None)
            }
        },
    }
}

/// Map an aarch64 ELF relocation to the SMF type the loader applies.
/// `LDST128_ABS_LO12_NC` is deliberately unsupported: the PageOff12 applier
/// scales by instruction bits 31:30, which is wrong for 128-bit accesses.
fn map_aarch64_elf_relocation(r_type: u32) -> ParseResult<RelocationType> {
    use object::elf::*;
    match r_type {
        R_AARCH64_NONE => Ok(RelocationType::None),
        R_AARCH64_ABS64 => Ok(RelocationType::Abs64),
        R_AARCH64_PREL32 => Ok(RelocationType::Pc32),
        R_AARCH64_CALL26 | R_AARCH64_JUMP26 => Ok(RelocationType::Arm64Branch26),
        R_AARCH64_ADR_PREL_PG_HI21 | R_AARCH64_ADR_PREL_PG_HI21_NC => Ok(RelocationType::Arm64Page21),
        R_AARCH64_ADD_ABS_LO12_NC
        | R_AARCH64_LDST8_ABS_LO12_NC
        | R_AARCH64_LDST16_ABS_LO12_NC
        | R_AARCH64_LDST32_ABS_LO12_NC
        | R_AARCH64_LDST64_ABS_LO12_NC => Ok(RelocationType::Arm64PageOff12),
        R_AARCH64_ADR_GOT_PAGE => Ok(RelocationType::Arm64GotLoadPage21),
        R_AARCH64_LD64_GOT_LO12_NC => Ok(RelocationType::Arm64GotLoadPageOff12),
        _ => Err(ObjectParseError::UnsupportedRelocation(r_type)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parsed_object_new() {
        let parsed = ParsedObject::new();
        assert_eq!(parsed.sections.len(), 0);
        assert_eq!(parsed.symbols.len(), 0);
        assert_eq!(parsed.relocations.len(), 0);
    }

    #[test]
    fn test_map_relocation_type() {
        use object::RelocationEncoding::Generic;
        use object::RelocationFlags;
        use object::RelocationKind::*;

        assert_eq!(
            map_relocation_type(
                object::Architecture::X86_64,
                Absolute,
                Generic,
                RelocationFlags::Generic {
                    kind: Absolute,
                    encoding: Generic,
                    size: 64
                }
            )
            .unwrap(),
            RelocationType::Abs64
        );
        assert_eq!(
            map_relocation_type(
                object::Architecture::X86_64,
                Relative,
                Generic,
                RelocationFlags::Generic {
                    kind: Relative,
                    encoding: Generic,
                    size: 32
                }
            )
            .unwrap(),
            RelocationType::Pc32
        );
        assert_eq!(
            map_relocation_type(
                object::Architecture::Aarch64,
                object::RelocationKind::Unknown,
                object::RelocationEncoding::Generic,
                RelocationFlags::MachO {
                    r_type: object::macho::ARM64_RELOC_BRANCH26,
                    r_pcrel: true,
                    r_length: 2,
                }
            )
            .unwrap(),
            RelocationType::Arm64Branch26
        );
    }

    /// Build an aarch64 ELF object whose `.text` carries one relocation per
    /// `r_type`, each against an undefined external symbol.
    fn aarch64_elf_object_with_relocs(r_types: &[u32]) -> Vec<u8> {
        use object::write::{Object as WriteObject, Relocation, Symbol, SymbolSection};
        use object::{Architecture, BinaryFormat, Endianness, RelocationFlags, SymbolFlags, SymbolKind, SymbolScope};

        let mut object = WriteObject::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
        let text = object.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
        // One 4-byte instruction slot per relocation, then `ret`.
        let mut code = vec![0u8; r_types.len() * 4];
        code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        object.append_section_data(text, &code, 4);
        let ext = object.add_symbol(Symbol {
            name: b"rt_print_value".to_vec(),
            value: 0,
            size: 0,
            kind: SymbolKind::Text,
            scope: SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Undefined,
            flags: SymbolFlags::None,
        });
        for (i, r_type) in r_types.iter().enumerate() {
            object
                .add_relocation(
                    text,
                    Relocation {
                        offset: (i * 4) as u64,
                        symbol: ext,
                        addend: 0,
                        flags: RelocationFlags::Elf { r_type: *r_type },
                    },
                )
                .unwrap();
        }
        object.write().unwrap()
    }

    /// bug smf_aarch64_elf_relocations_dropped_2026-11-13: on aarch64 ELF
    /// (Linux/FreeBSD arm64) every ADRP/LO12/GOT relocation fell through to
    /// `RelocationType::None` and CALL26 became x86 `Plt32`, so every
    /// compiled `.smf` loaded through an unpatched `adrp; ldr; blr` and
    /// jumped to its own instruction bytes (SIGBUS on `print("hi")`).
    #[test]
    fn aarch64_elf_relocations_map_to_arm64_smf_types() {
        use object::elf::*;
        let cases = [
            (R_AARCH64_CALL26, RelocationType::Arm64Branch26),
            (R_AARCH64_JUMP26, RelocationType::Arm64Branch26),
            (R_AARCH64_ADR_PREL_PG_HI21, RelocationType::Arm64Page21),
            (R_AARCH64_ADR_PREL_PG_HI21_NC, RelocationType::Arm64Page21),
            (R_AARCH64_ADD_ABS_LO12_NC, RelocationType::Arm64PageOff12),
            (R_AARCH64_LDST8_ABS_LO12_NC, RelocationType::Arm64PageOff12),
            (R_AARCH64_LDST16_ABS_LO12_NC, RelocationType::Arm64PageOff12),
            (R_AARCH64_LDST32_ABS_LO12_NC, RelocationType::Arm64PageOff12),
            (R_AARCH64_LDST64_ABS_LO12_NC, RelocationType::Arm64PageOff12),
            (R_AARCH64_ADR_GOT_PAGE, RelocationType::Arm64GotLoadPage21),
            (R_AARCH64_LD64_GOT_LO12_NC, RelocationType::Arm64GotLoadPageOff12),
            (R_AARCH64_ABS64, RelocationType::Abs64),
        ];
        let r_types: Vec<u32> = cases.iter().map(|(r, _)| *r).collect();
        let parsed = ParsedObject::parse(&aarch64_elf_object_with_relocs(&r_types)).unwrap();
        assert_eq!(parsed.relocations.len(), cases.len());
        for (i, (r_type, expected)) in cases.iter().enumerate() {
            let reloc = &parsed.relocations[i];
            assert_eq!(reloc.offset, (i * 4) as u64);
            assert_eq!(reloc.reloc_type, *expected, "ELF aarch64 r_type {r_type}");
        }
    }

    /// An aarch64 ELF relocation the SMF loader cannot apply must fail the
    /// compile instead of being silently dropped as `None`.
    #[test]
    fn aarch64_elf_unsupported_relocation_fails_closed() {
        let err = ParsedObject::parse(&aarch64_elf_object_with_relocs(&[object::elf::R_AARCH64_LDST128_ABS_LO12_NC]))
            .expect_err("unsupported aarch64 relocation must not be dropped");
        assert!(format!("{err}").contains("299"), "{err}");
    }

    #[test]
    fn drops_only_imports_no_relocation_names() {
        use object::write::{Object, Relocation, Symbol, SymbolSection};
        let mut obj = Object::new(
            object::BinaryFormat::Elf,
            object::Architecture::X86_64,
            object::Endianness::Little,
        );
        let text = obj.section_id(object::write::StandardSection::Text);
        obj.append_section_data(text, &[0xE8, 0, 0, 0, 0, 0xC3], 16);
        let mut import = |obj: &mut Object, name: &str| {
            obj.add_symbol(Symbol {
                name: name.as_bytes().to_vec(),
                value: 0,
                size: 0,
                kind: SymbolKind::Text,
                scope: object::SymbolScope::Unknown,
                weak: false,
                section: SymbolSection::Undefined,
                flags: object::SymbolFlags::None,
            })
        };
        import(&mut obj, "rt_unused_before");
        let used = import(&mut obj, "rt_used");
        import(&mut obj, "rt_unused_after");
        obj.add_symbol(Symbol {
            name: b"entry".to_vec(),
            value: 0,
            size: 6,
            kind: SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(text),
            flags: object::SymbolFlags::None,
        });
        obj.add_relocation(
            text,
            Relocation {
                offset: 1,
                symbol: used,
                addend: -4,
                flags: object::RelocationFlags::Generic {
                    kind: object::RelocationKind::PltRelative,
                    encoding: object::RelocationEncoding::X86Branch,
                    size: 32,
                },
            },
        )
        .unwrap();

        let parsed = ParsedObject::parse(&obj.write().unwrap()).unwrap();

        assert!(parsed.get_symbol("rt_unused_before").is_none());
        assert!(parsed.get_symbol("rt_unused_after").is_none());
        // The index maps and the relocation follow the symbols that moved up.
        assert_eq!(parsed.get_symbol("entry").unwrap().name, "entry");
        assert_eq!(parsed.relocations.len(), 1);
        let target = &parsed.symbols[parsed.relocations[0].symbol_index as usize];
        assert_eq!(target.name, "rt_used");
        assert_eq!(target.section_index, 0);
    }

    #[test]
    fn flattens_duplicate_code_sections_and_preserves_section_relocation_identity() {
        use object::write::{Object as WriteObject, Relocation};
        use object::{Architecture, BinaryFormat, Endianness, RelocationEncoding, RelocationFlags, RelocationKind};

        let mut object = WriteObject::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
        let helper = object.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
        object.append_section_data(helper, &[0xc3], 1);
        let main = object.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
        object.append_section_data(main, &[0xe8, 0, 0, 0, 0, 0xc3], 1);
        let helper_section_symbol = object.section_symbol(helper);
        object
            .add_relocation(
                main,
                Relocation {
                    offset: 1,
                    symbol: helper_section_symbol,
                    addend: -4,
                    flags: RelocationFlags::Generic {
                        kind: RelocationKind::Relative,
                        encoding: RelocationEncoding::Generic,
                        size: 32,
                    },
                },
            )
            .unwrap();

        let parsed = ParsedObject::parse(&object.write().unwrap()).unwrap();
        let relocation = parsed.relocations.first().expect("relocation must survive parsing");
        let target = &parsed.symbols[relocation.symbol_index as usize];

        assert_eq!(
            relocation.offset, 2,
            "second section relocation must be flattened after the first byte"
        );
        assert_eq!(
            target.value, 0,
            "section relocation must still target the first code section"
        );
        assert!(target.name.starts_with("__smf_section_"));
    }

    #[test]
    fn coff_refptr_stub_becomes_gotpcrel_against_real_symbol() {
        // Windows COFF: the object crate's writer lowers a GotRelative
        // relocation into a `.refptr.SYMBOL` pointer stub inside a
        // `.rdata$.refptr` section carrying one DIR64 relocation — a
        // data-section relocation SMF cannot represent. The parser must
        // invert that lowering: drop the stub and emit GotPcRel against the
        // real symbol (bug: seed `compile` failed on every Windows build with
        // "relocation source section .rdata$.refptr is not executable code").
        use object::write::{Object as WriteObject, Relocation, Symbol, SymbolSection};
        use object::{
            Architecture, BinaryFormat, Endianness, RelocationEncoding, RelocationFlags, RelocationKind, SymbolFlags,
            SymbolScope,
        };

        let mut object = WriteObject::new(BinaryFormat::Coff, Architecture::X86_64, Endianness::Little);
        let text = object.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
        // mov rax, [rip+disp32]; ret
        object.append_section_data(text, &[0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3], 16);
        let target = object.add_symbol(Symbol {
            name: b"rt_print".to_vec(),
            value: 0,
            size: 0,
            kind: SymbolKind::Text,
            scope: SymbolScope::Dynamic,
            weak: false,
            section: SymbolSection::Undefined,
            flags: SymbolFlags::None,
        });
        object
            .add_relocation(
                text,
                Relocation {
                    offset: 3,
                    symbol: target,
                    addend: -4,
                    flags: RelocationFlags::Generic {
                        kind: RelocationKind::GotRelative,
                        encoding: RelocationEncoding::Generic,
                        size: 32,
                    },
                },
            )
            .unwrap();

        let bytes = object.write().unwrap();
        let parsed = ParsedObject::parse(&bytes).expect("COFF refptr stub object must parse");

        assert!(
            !parsed.sections.iter().any(|s| s.name.starts_with(".rdata$.refptr")),
            "refptr stub section must be dropped, got sections: {:?}",
            parsed.sections.iter().map(|s| &s.name).collect::<Vec<_>>()
        );
        assert!(
            !parsed.symbols.iter().any(|s| s.name.starts_with(".refptr.")),
            "refptr stub symbol must be dropped"
        );
        let reloc = parsed.relocations.first().expect("code relocation must survive");
        assert_eq!(
            reloc.reloc_type,
            RelocationType::GotPcRel,
            "stub-targeting REL32 must be restored to GotPcRel"
        );
        assert_eq!(reloc.addend, -4);
        assert_eq!(
            parsed.symbols[reloc.symbol_index as usize].name, "rt_print",
            "relocation must be redirected to the real symbol"
        );
    }

    #[test]
    fn coff_rdata_subsection_with_relocation_is_laid_into_code_buffer() {
        // Windows COFF: a pointer table emitted into `.rdata$<sub>` carries a
        // DIR64 relocation. Seed `compile` of disk_admission.spl failed with
        // "relocation source section .rdata$subsection is not executable code".
        use object::write::{Object as WriteObject, Relocation, Symbol, SymbolSection};
        use object::{
            Architecture, BinaryFormat, Endianness, RelocationEncoding, RelocationFlags, RelocationKind, SymbolFlags,
            SymbolScope,
        };

        let mut object = WriteObject::new(BinaryFormat::Coff, Architecture::X86_64, Endianness::Little);
        let text = object.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
        object.append_section_data(text, &[0xc3, 0x90, 0x90], 1); // 3 bytes: forces alignment padding
        let func = object.add_symbol(Symbol {
            name: b"f".to_vec(),
            value: 0,
            size: 1,
            kind: SymbolKind::Text,
            scope: SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(text),
            flags: SymbolFlags::None,
        });
        let rdata = object.add_section(Vec::new(), b".rdata$subsection".to_vec(), SectionKind::ReadOnlyData);
        object.append_section_data(rdata, &[0u8; 8], 8);
        object
            .add_relocation(
                rdata,
                Relocation {
                    offset: 0,
                    symbol: func,
                    addend: 0,
                    flags: RelocationFlags::Generic {
                        kind: RelocationKind::Absolute,
                        encoding: RelocationEncoding::Generic,
                        size: 64,
                    },
                },
            )
            .unwrap();

        let bytes = object.write().unwrap();
        let parsed = ParsedObject::parse(&bytes).expect("rdata relocation must parse");

        let rdata_section = parsed
            .sections
            .iter()
            .find(|s| s.name == ".rdata$subsection")
            .expect("rdata section kept");
        assert_eq!(rdata_section.section_type, SectionType::Code, "relocated rdata joins the code buffer");
        let text_len = parsed.sections.iter().find(|s| s.name == ".text").unwrap().data.len();
        assert_eq!(text_len % 8, 0, "previous code section padded to rdata alignment");
        let reloc = parsed.relocations.first().expect("data relocation kept");
        assert_eq!(reloc.offset, text_len as u64, "relocation offset is rdata's flattened position");
        assert_eq!(parsed.symbols[reloc.symbol_index as usize].name, "f");
    }

    #[test]
    fn coff_refptr_inversion_leaves_ordinary_relocations_untouched() {
        // Generalizing companion to the test above: the stub-inversion pass
        // must be SURGICAL. An object carrying two distinct `.refptr` stubs
        // AND an ordinary PC-relative call to a defined local symbol must
        // come back with both stubs inverted to GotPcRel and the ordinary
        // relocation passed through unchanged (still PcRel, still pointing
        // at the local symbol). This pins the fail-closed property the fix
        // rests on: only sections matching the stub shape exactly are
        // rewritten, so non-Windows objects -- which have no such sections
        // at all -- are structurally unaffected.
        use object::write::{Object as WriteObject, Relocation, Symbol, SymbolSection};
        use object::{
            Architecture, BinaryFormat, Endianness, RelocationEncoding, RelocationFlags, RelocationKind, SymbolFlags,
            SymbolScope,
        };

        let mut object = WriteObject::new(BinaryFormat::Coff, Architecture::X86_64, Endianness::Little);
        let text = object.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
        object.append_section_data(
            text,
            &[
                0x48, 0x8b, 0x05, 0, 0, 0, 0, // mov rax, [rip+d]   -> stub A
                0x48, 0x8b, 0x0d, 0, 0, 0, 0, // mov rcx, [rip+d]   -> stub B
                0xe8, 0, 0, 0, 0, // call rel32          -> local, ordinary
                0xc3,
            ],
            16,
        );

        let local = object.add_symbol(Symbol {
            name: b"local_helper".to_vec(),
            value: 0,
            size: 0,
            kind: SymbolKind::Text,
            scope: SymbolScope::Compilation,
            weak: false,
            section: SymbolSection::Section(text),
            flags: SymbolFlags::None,
        });

        let mut add_got = |object: &mut WriteObject, name: &[u8], offset: u64| {
            let sym = object.add_symbol(Symbol {
                name: name.to_vec(),
                value: 0,
                size: 0,
                kind: SymbolKind::Text,
                scope: SymbolScope::Dynamic,
                weak: false,
                section: SymbolSection::Undefined,
                flags: SymbolFlags::None,
            });
            object
                .add_relocation(
                    text,
                    Relocation {
                        offset,
                        symbol: sym,
                        addend: -4,
                        flags: RelocationFlags::Generic {
                            kind: RelocationKind::GotRelative,
                            encoding: RelocationEncoding::Generic,
                            size: 32,
                        },
                    },
                )
                .unwrap();
        };
        add_got(&mut object, b"rt_alpha", 3);
        add_got(&mut object, b"rt_beta", 10);

        object
            .add_relocation(
                text,
                Relocation {
                    offset: 15,
                    symbol: local,
                    addend: -4,
                    flags: RelocationFlags::Generic {
                        kind: RelocationKind::Relative,
                        encoding: RelocationEncoding::Generic,
                        size: 32,
                    },
                },
            )
            .unwrap();

        let bytes = object.write().unwrap();
        let parsed = ParsedObject::parse(&bytes).expect("mixed COFF object must parse");

        assert!(
            !parsed.sections.iter().any(|s| s.name.starts_with(".rdata$.refptr")),
            "every refptr stub section must be dropped"
        );
        assert!(
            !parsed.symbols.iter().any(|s| s.name.starts_with(".refptr.")),
            "no refptr stub symbol may survive"
        );

        let named = |r: &SmfRelocation| parsed.symbols[r.symbol_index as usize].name.clone();
        let mut got: Vec<(String, RelocationType)> =
            parsed.relocations.iter().map(|r| (named(r), r.reloc_type)).collect();
        got.sort_by(|a, b| a.0.cmp(&b.0));

        assert_eq!(
            got,
            vec![
                ("local_helper".to_string(), RelocationType::Pc32),
                ("rt_alpha".to_string(), RelocationType::GotPcRel),
                ("rt_beta".to_string(), RelocationType::GotPcRel),
            ],
            "both stubs must invert to GotPcRel while the ordinary call stays Pc32"
        );
    }

    #[test]
    fn normalizes_macho_symbol_address_before_flattening_code_sections() {
        use object::write::{Object as WriteObject, Symbol, SymbolSection};
        use object::{Architecture, BinaryFormat, Endianness, SymbolFlags, SymbolScope};

        let mut object = WriteObject::new(BinaryFormat::MachO, Architecture::Aarch64, Endianness::Little);
        let first = object.add_section(b"__TEXT".to_vec(), b"__text".to_vec(), SectionKind::Text);
        object.append_section_data(first, &[0xc0, 0x03, 0x5f, 0xd6], 4);
        let second = object.add_section(b"__TEXT".to_vec(), b"__text".to_vec(), SectionKind::Text);
        object.append_section_data(second, &[0xc0, 0x03, 0x5f, 0xd6], 16);
        object.add_symbol(Symbol {
            name: b"later".to_vec(),
            value: 0,
            size: 4,
            kind: SymbolKind::Text,
            scope: SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(second),
            flags: SymbolFlags::None,
        });

        let parsed = ParsedObject::parse(&object.write().unwrap()).unwrap();
        let later = parsed
            .get_symbol("_later")
            .expect("named Mach-O symbol must survive parsing");

        assert_eq!(
            later.value, 4,
            "later section symbol must use flattened code offset exactly once"
        );
    }

    #[test]
    fn elf_data_rel_ro_subsection_with_relocation_is_laid_into_code_buffer() {
        use object::write::{Object as WriteObject, Relocation, StandardSection, Symbol, SymbolSection};
        use object::{Architecture, BinaryFormat, Endianness, RelocationFlags, SymbolFlags, SymbolScope};

        // Test both explicit `.data.rel.ro` / `.data.rel.ro.subsection` sections
        // and `StandardSection::ReadOnlyDataWithRel` via `add_subsection` (which
        // is what Cranelift / object-0.36.7 emits on ELF with SHF_ALLOC|SHF_WRITE).
        for use_standard_subsection in [false, true] {
            let mut object = WriteObject::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
            let text = object.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
            // 4 bytes (.text) followed by 8-byte aligned .data.rel.ro* -> 4-byte padding.
            object.append_section_data(text, &0xd65f_03c0u32.to_le_bytes(), 4);
            let func = object.add_symbol(Symbol {
                name: b"target_fn".to_vec(),
                value: 0,
                size: 4,
                kind: SymbolKind::Text,
                scope: SymbolScope::Linkage,
                weak: false,
                section: SymbolSection::Section(text),
                flags: SymbolFlags::None,
            });

            let (relro, expected_name) = if use_standard_subsection {
                (
                    object.add_subsection(StandardSection::ReadOnlyDataWithRel, b"subsection"),
                    ".data.rel.ro.subsection",
                )
            } else {
                (
                    object.add_section(Vec::new(), b".data.rel.ro".to_vec(), SectionKind::Data),
                    ".data.rel.ro",
                )
            };
            object.append_section_data(relro, &[0u8; 8], 8);
            object.add_symbol(Symbol {
                name: b"jt_table".to_vec(),
                value: 0,
                size: 8,
                kind: SymbolKind::Data,
                scope: SymbolScope::Compilation,
                weak: false,
                section: SymbolSection::Section(relro),
                flags: SymbolFlags::None,
            });
            object
                .add_relocation(
                    relro,
                    Relocation {
                        offset: 0,
                        symbol: func,
                        addend: 0,
                        flags: RelocationFlags::Elf {
                            r_type: object::elf::R_AARCH64_ABS64,
                        },
                    },
                )
                .unwrap();

            let bytes = object.write().unwrap();
            let parsed = ParsedObject::parse(&bytes).expect(".data.rel.ro* with relocations must parse");
            let relro_sec = parsed
                .sections
                .iter()
                .find(|s| s.name == expected_name)
                .expect("relro section kept");
            assert_eq!(relro_sec.section_type, SectionType::Code);
            assert_eq!(relro_sec.flags, SECTION_FLAG_READ);

            let text_len = parsed.sections.iter().find(|s| s.name == ".text").unwrap().data.len();
            assert_eq!(text_len % 8, 0, "previous code section padded to relro alignment");
            assert_eq!(parsed.get_symbol("jt_table").unwrap().value, text_len as u64);

            let reloc = parsed.relocations.first().expect("relro relocation kept");
            assert_eq!(reloc.offset, text_len as u64);
            assert_eq!(reloc.reloc_type, RelocationType::Abs64);
            assert_eq!(parsed.symbols[reloc.symbol_index as usize].name, "target_fn");
        }
    }

    #[test]
    fn elf_writable_data_with_relocation_fails_closed() {
        use object::write::{Object as WriteObject, Relocation, Symbol, SymbolSection};
        use object::{Architecture, BinaryFormat, Endianness, RelocationFlags, SymbolFlags, SymbolScope};

        for data_name in [b".data".as_slice(), b".data.mutable".as_slice()] {
            let mut object = WriteObject::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
            let text = object.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
            object.append_section_data(text, &0xd65f_03c0u32.to_le_bytes(), 4);
            let func = object.add_symbol(Symbol {
                name: b"target_fn".to_vec(),
                value: 0,
                size: 4,
                kind: SymbolKind::Text,
                scope: SymbolScope::Linkage,
                weak: false,
                section: SymbolSection::Section(text),
                flags: SymbolFlags::None,
            });
            let data = object.add_section(Vec::new(), data_name.to_vec(), SectionKind::Data);
            object.append_section_data(data, &[0u8; 8], 8);
            object
                .add_relocation(
                    data,
                    Relocation {
                        offset: 0,
                        symbol: func,
                        addend: 0,
                        flags: RelocationFlags::Elf {
                            r_type: object::elf::R_AARCH64_ABS64,
                        },
                    },
                )
                .unwrap();

            let err = ParsedObject::parse(&object.write().unwrap())
                .expect_err("writable .data relocation must still fail closed");
            let msg = format!("{err}");
            assert!(msg.contains("is not executable code"), "unexpected error: {msg}");
        }
    }
}
