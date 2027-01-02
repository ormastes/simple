//! Object file parsing and relocation utilities.
//!
//! Supports both ELF (Linux) and COFF (Windows) object formats via the `object` crate.

use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind};
use simple_runtime::host_gpu_lane;
use simple_runtime::value;

/// Helper to extract a null-terminated section name from the string table.
#[inline]
pub(crate) fn get_section_name(shstrtab: &[u8], sh_name: usize) -> Option<&str> {
    if sh_name >= shstrtab.len() {
        return None;
    }
    let name_end = shstrtab[sh_name..]
        .iter()
        .position(|&c| c == 0)
        .unwrap_or(shstrtab.len() - sh_name);
    std::str::from_utf8(&shstrtab[sh_name..sh_name + name_end]).ok()
}

/// Extract code from an object file.
/// Uses the `object` crate to handle both ELF and COFF formats.
/// Falls back to manual ELF parsing with relocation support for ELF objects.
pub(crate) fn extract_code_from_object(object_code: &[u8]) -> Vec<u8> {
    // Try ELF first with full relocation support
    if object_code.len() > 4 && &object_code[0..4] == b"\x7fELF" {
        if let Some(text) = extract_elf_text_section(object_code) {
            return text;
        }
    }

    // Use `object` crate for any format (COFF, Mach-O, etc.)
    if let Ok(obj) = object::File::parse(object_code) {
        for section in obj.sections() {
            if section.kind() == SectionKind::Text {
                if let Ok(data) = section.data() {
                    if !data.is_empty() {
                        let mut code = data.to_vec();
                        apply_object_relocations(&mut code, &obj, &section);
                        return code;
                    }
                }
            }
        }
    }

    // Fallback: return a stub "mov eax, 0; ret"
    vec![0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3]
}

/// Parse ELF object file, extract .text section, and apply relocations.
pub(crate) fn extract_elf_text_section(elf_data: &[u8]) -> Option<Vec<u8>> {
    // Minimal ELF64 parsing to extract .text section
    if elf_data.len() < 64 {
        return None;
    }

    // Check ELF magic
    if &elf_data[0..4] != b"\x7fELF" {
        return None;
    }

    // ELF64 header fields
    let e_shoff = u64::from_le_bytes(elf_data[40..48].try_into().ok()?) as usize;
    let e_shentsize = u16::from_le_bytes(elf_data[58..60].try_into().ok()?) as usize;
    let e_shnum = u16::from_le_bytes(elf_data[60..62].try_into().ok()?) as usize;
    let e_shstrndx = u16::from_le_bytes(elf_data[62..64].try_into().ok()?) as usize;

    if e_shoff == 0 || e_shnum == 0 {
        return None;
    }

    // Find section header string table
    let shstrtab_hdr_offset = e_shoff + e_shstrndx * e_shentsize;
    if shstrtab_hdr_offset + e_shentsize > elf_data.len() {
        return None;
    }
    let shstrtab_offset = u64::from_le_bytes(
        elf_data[shstrtab_hdr_offset + 24..shstrtab_hdr_offset + 32]
            .try_into()
            .ok()?,
    ) as usize;
    let shstrtab_size = u64::from_le_bytes(
        elf_data[shstrtab_hdr_offset + 32..shstrtab_hdr_offset + 40]
            .try_into()
            .ok()?,
    ) as usize;

    if shstrtab_offset + shstrtab_size > elf_data.len() {
        return None;
    }
    let shstrtab = &elf_data[shstrtab_offset..shstrtab_offset + shstrtab_size];

    // Parse all sections to find .text, .rela.text, .symtab, and .strtab
    let mut text_section: Option<(usize, usize)> = None;
    let mut rela_text_section: Option<(usize, usize)> = None;
    let mut symtab_section: Option<(usize, usize, usize)> = None; // (offset, size, link)
    let mut strtab_offset: Option<usize> = None;

    for i in 0..e_shnum {
        let sh_offset = e_shoff + i * e_shentsize;
        if sh_offset + e_shentsize > elf_data.len() {
            continue;
        }

        let sh_name = u32::from_le_bytes(elf_data[sh_offset..sh_offset + 4].try_into().ok()?) as usize;
        let sh_type = u32::from_le_bytes(elf_data[sh_offset + 4..sh_offset + 8].try_into().ok()?);
        let sh_link = u32::from_le_bytes(elf_data[sh_offset + 40..sh_offset + 44].try_into().ok()?);

        // Get section name from string table
        if let Some(name) = get_section_name(shstrtab, sh_name) {
            let offset = u64::from_le_bytes(elf_data[sh_offset + 24..sh_offset + 32].try_into().ok()?) as usize;
            let size = u64::from_le_bytes(elf_data[sh_offset + 32..sh_offset + 40].try_into().ok()?) as usize;

            // Accept the SUFFIXED text sections too. An exact `".text"` match
            // missed Cranelift objects, whose code lands in `.text.subsection`
            // (and `-ffunction-sections`-style `.text.<symbol>` objects
            // generally), so this manual relocation-aware path returned None on
            // them and `extract_code_from_object` silently fell through — in the
            // worst case all the way to the `mov eax, 0; ret` stub. An exact
            // `.text` still wins over a suffixed one when both are present.
            match name {
                ".text" => text_section = Some((offset, size)),
                ".rela.text" => rela_text_section = Some((offset, size)),
                ".symtab" => symtab_section = Some((offset, size, sh_link as usize)),
                ".strtab" => strtab_offset = Some(offset),
                n if n.starts_with(".rela.text.") && rela_text_section.is_none() => {
                    rela_text_section = Some((offset, size))
                }
                n if n.starts_with(".text.") && text_section.is_none() => text_section = Some((offset, size)),
                _ => {}
            }

            // SHT_SYMTAB = 2
            if sh_type == 2 && symtab_section.is_none() {
                symtab_section = Some((offset, size, sh_link as usize));
            }
        }
    }

    let (text_offset, text_size) = text_section?;
    if text_offset + text_size > elf_data.len() || text_size == 0 {
        return None;
    }

    let mut code = elf_data[text_offset..text_offset + text_size].to_vec();
    // Apply relocations if present
    if let (Some((rela_offset, rela_size)), Some((symtab_off, symtab_size, symtab_link))) =
        (rela_text_section, symtab_section)
    {
        // Get string table for symbol names
        let strtab_off = if let Some(off) = strtab_offset {
            off
        } else {
            // Get strtab from symtab's link field
            let link_sh_offset = e_shoff + symtab_link * e_shentsize;
            if link_sh_offset + e_shentsize <= elf_data.len() {
                u64::from_le_bytes(elf_data[link_sh_offset + 24..link_sh_offset + 32].try_into().ok()?) as usize
            } else {
                return Some(code);
            }
        };

        apply_elf_relocations(
            &mut code,
            elf_data,
            rela_offset,
            rela_size,
            symtab_off,
            symtab_size,
            strtab_off,
            text_offset,
        );

        // Handle GOT-relative relocations by appending inline GOT entries
        apply_got_relocations(&mut code, elf_data, rela_offset, rela_size, symtab_off, strtab_off);
    }

    Some(code)
}

/// Apply ELF relocations to extracted code.
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
fn apply_elf_relocations(
    code: &mut [u8],
    elf_data: &[u8],
    rela_offset: usize,
    rela_size: usize,
    symtab_off: usize,
    _symtab_size: usize,
    strtab_off: usize,
    _text_base: usize,
) {
    // ELF64 relocation entry size is 24 bytes
    const RELA_ENTRY_SIZE: usize = 24;
    // ELF64 symbol entry size is 24 bytes
    const SYM_ENTRY_SIZE: usize = 24;

    // R_X86_64_PLT32 = 4, R_X86_64_PC32 = 2
    const R_X86_64_PC32: u32 = 2;
    const R_X86_64_PLT32: u32 = 4;

    let num_relocs = rela_size / RELA_ENTRY_SIZE;

    for i in 0..num_relocs {
        let rela_entry = rela_offset + i * RELA_ENTRY_SIZE;
        if rela_entry + RELA_ENTRY_SIZE > elf_data.len() {
            continue;
        }

        let r_offset = u64::from_le_bytes(elf_data[rela_entry..rela_entry + 8].try_into().unwrap()) as usize;
        let r_info = u64::from_le_bytes(elf_data[rela_entry + 8..rela_entry + 16].try_into().unwrap());
        let r_addend = i64::from_le_bytes(elf_data[rela_entry + 16..rela_entry + 24].try_into().unwrap());

        let r_type = (r_info & 0xffffffff) as u32;
        let r_sym = (r_info >> 32) as usize;

        // Only handle PC32 and PLT32 relocations (function calls)
        if r_type != R_X86_64_PC32 && r_type != R_X86_64_PLT32 {
            continue;
        }

        // Get symbol info
        let sym_entry = symtab_off + r_sym * SYM_ENTRY_SIZE;
        if sym_entry + SYM_ENTRY_SIZE > elf_data.len() {
            continue;
        }

        let st_name = u32::from_le_bytes(elf_data[sym_entry..sym_entry + 4].try_into().unwrap()) as usize;

        // Get symbol name from string table
        let sym_name = get_elf_string(elf_data, strtab_off, st_name);

        // Resolve runtime symbol address
        if let Some(sym_addr) = resolve_runtime_symbol(&sym_name) {
            // Calculate patch location in the extracted code
            if r_offset < code.len() && r_offset + 4 <= code.len() {
                // For PC-relative relocations, we need to calculate the offset
                // from the instruction address to the target.
                // But since our code will be loaded at an unknown address,
                // we use an absolute call instead.
                //
                // The relocation is: S + A - P
                // where S = symbol address, A = addend, P = patch address
                //
                // Since we're extracting code to a different location,
                // we need to patch with absolute addresses. For PC32/PLT32,
                // we'll compute assuming the code starts at 0 and adjust.
                //
                // Actually, for AOT code that will be mmap'd, we should
                // leave relocations in SMF format for the loader to apply.
                // For now, we patch assuming the code will be at a fixed location.

                // The patch is relative to where the code will be executed.
                // We'll compute a direct offset from the code buffer base.
                let patch_offset_in_text = r_offset;

                // Calculate the relative offset
                // P = address of the 4-byte patch location
                // We want: S + A - P
                // where P is the runtime address of the patch location
                // Since we don't know where the code will be loaded,
                // we need to leave this as a relocation for the loader.

                // For immediate execution in same address space,
                // compute relative offset from the code buffer
                let code_ptr = code.as_ptr() as usize;
                let patch_addr = code_ptr + patch_offset_in_text;
                let value = ((sym_addr as i64) + r_addend - (patch_addr as i64)) as i32;

                code[r_offset..r_offset + 4].copy_from_slice(&value.to_le_bytes());
            }
        }
    }
}

/// Find the offset of a named symbol within the .text section of an object file.
/// Supports both ELF and COFF formats via the `object` crate.
/// Returns the symbol's value (offset within .text) or None if not found.
pub(crate) fn find_symbol_offset_in_object(object_code: &[u8], symbol_name: &str) -> Option<u64> {
    if let Ok(obj) = object::File::parse(object_code) {
        for sym in obj.symbols() {
            if let Ok(name) = sym.name() {
                // On Windows/COFF, symbols may have a leading underscore
                let matches = name == symbol_name || name.strip_prefix('_') == Some(symbol_name);
                if matches {
                    // For COFF, the symbol value is the offset within the section
                    return Some(sym.address());
                }
            }
        }
    }
    None
}

/// Apply relocations from a parsed object file (COFF, Mach-O, etc.) to extracted code.
///
/// Uses the `object` crate's relocation iterator to handle relocations portably.
/// For COFF objects on Windows, handles IMAGE_REL_AMD64_REL32 including `.refptr.*`
/// reference pointers (Windows equivalent of GOT entries).
fn apply_object_relocations<'a>(code: &mut Vec<u8>, obj: &object::File<'a>, text_section: &object::Section<'a, 'a>) {
    use object::RelocationKind;

    let original_code_len = code.len();

    for (offset, reloc) in text_section.relocations() {
        let offset = offset as usize;
        if offset + 4 > original_code_len {
            continue;
        }

        // Get the target symbol name
        let sym_name = match reloc.target() {
            RelocationTarget::Symbol(sym_idx) => {
                if let Ok(sym) = obj.symbol_by_index(sym_idx) {
                    sym.name().unwrap_or("").to_string()
                } else {
                    continue;
                }
            }
            _ => continue,
        };

        // Strip leading underscore on Windows COFF symbols
        let clean_name = sym_name.strip_prefix('_').unwrap_or(&sym_name);

        // Handle Windows `.refptr.SYMBOL` references (COFF GOT-like entries).
        // The code references `.refptr.rt_foo` which is an 8-byte pointer in .rdata
        // that holds the address of `rt_foo`. We inline the pointer at the end of
        // the code buffer and patch the displacement.
        let runtime_name = clean_name.strip_prefix(".refptr.").unwrap_or(clean_name);

        match reloc.kind() {
            RelocationKind::Relative => {
                if let Some(sym_addr) = resolve_runtime_symbol(runtime_name) {
                    if clean_name.starts_with(".refptr.") {
                        // Indirect reference: append 8-byte pointer, patch disp to it
                        let inline_offset = code.len();
                        code.extend_from_slice(&(sym_addr as u64).to_le_bytes());
                        // disp32 = target - (patch_addr + 4)
                        // The addend from COFF is -4, so: disp = inline_offset + addend - offset
                        let disp = (inline_offset as i64) + reloc.addend() - (offset as i64);
                        code[offset..offset + 4].copy_from_slice(&(disp as i32).to_le_bytes());
                    } else {
                        // Direct call: patch PC-relative displacement
                        let code_ptr = code.as_ptr() as usize;
                        let patch_addr = code_ptr + offset;
                        let value = ((sym_addr as i64) + reloc.addend() - (patch_addr as i64)) as i32;
                        code[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
                    }
                }
            }
            RelocationKind::Got | RelocationKind::GotRelative | RelocationKind::PltRelative => {
                if let Some(sym_addr) = resolve_runtime_symbol(runtime_name) {
                    let got_offset = code.len();
                    code.extend_from_slice(&(sym_addr as u64).to_le_bytes());
                    let disp = (got_offset as i64) - ((offset + 4) as i64);
                    code[offset..offset + 4].copy_from_slice(&(disp as i32).to_le_bytes());
                }
            }
            RelocationKind::Absolute => {
                if offset + 8 <= original_code_len {
                    if let Some(sym_addr) = resolve_runtime_symbol(runtime_name) {
                        let value = (sym_addr as i64 + reloc.addend()) as u64;
                        code[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
                    }
                }
            }
            _ => {}
        }
    }
}

/// Handle GOT-relative relocations (R_X86_64_GOTPCREL = 9, GOTPCRELX = 41, REX_GOTPCRELX = 42).
/// Appends inline GOT entries to the code buffer and patches the displacement.
fn apply_got_relocations(
    code: &mut Vec<u8>,
    elf_data: &[u8],
    rela_offset: usize,
    rela_size: usize,
    symtab_off: usize,
    strtab_off: usize,
) {
    const RELA_ENTRY_SIZE: usize = 24;
    const SYM_ENTRY_SIZE: usize = 24;
    const R_X86_64_GOTPCREL: u32 = 9;
    const R_X86_64_GOTPCRELX: u32 = 41;
    const R_X86_64_REX_GOTPCRELX: u32 = 42;

    let num_relocs = rela_size / RELA_ENTRY_SIZE;
    // Track original code size (before GOT entries)
    let original_code_size = code.len();

    for i in 0..num_relocs {
        let rela_entry = rela_offset + i * RELA_ENTRY_SIZE;
        if rela_entry + RELA_ENTRY_SIZE > elf_data.len() {
            continue;
        }

        let r_offset = u64::from_le_bytes(elf_data[rela_entry..rela_entry + 8].try_into().unwrap()) as usize;
        let r_info = u64::from_le_bytes(elf_data[rela_entry + 8..rela_entry + 16].try_into().unwrap());
        let r_addend = i64::from_le_bytes(elf_data[rela_entry + 16..rela_entry + 24].try_into().unwrap());

        let r_type = (r_info & 0xffffffff) as u32;
        let r_sym = (r_info >> 32) as usize;

        if r_type != R_X86_64_GOTPCREL && r_type != R_X86_64_GOTPCRELX && r_type != R_X86_64_REX_GOTPCRELX {
            continue;
        }

        let sym_entry = symtab_off + r_sym * SYM_ENTRY_SIZE;
        if sym_entry + SYM_ENTRY_SIZE > elf_data.len() {
            continue;
        }
        let st_name = u32::from_le_bytes(elf_data[sym_entry..sym_entry + 4].try_into().unwrap()) as usize;
        let sym_name = get_elf_string(elf_data, strtab_off, st_name);

        if let Some(sym_addr) = resolve_runtime_symbol(&sym_name) {
            if r_offset < original_code_size && r_offset + 4 <= original_code_size {
                let got_offset = code.len();
                code.extend_from_slice(&(sym_addr as u64).to_le_bytes());
                // RIP-relative: disp = target - (r_offset + 4), where r_offset+4 is RIP after the disp field
                let disp = (got_offset as i64) - ((r_offset + 4) as i64);
                code[r_offset..r_offset + 4].copy_from_slice(&(disp as i32).to_le_bytes());
            }
        }
    }
}

/// Get a null-terminated string from ELF string table.
fn get_elf_string(elf_data: &[u8], strtab_off: usize, offset: usize) -> String {
    let start = strtab_off + offset;
    if start >= elf_data.len() {
        return String::new();
    }

    let end = elf_data[start..]
        .iter()
        .position(|&c| c == 0)
        .map(|p| start + p)
        .unwrap_or(elf_data.len());

    String::from_utf8_lossy(&elf_data[start..end]).into_owned()
}

/// Resolve a runtime symbol name to its address.
#[allow(clippy::fn_to_numeric_cast_any)] // reason: function pointer cast to usize for runtime symbol table address
pub(crate) fn resolve_runtime_symbol(name: &str) -> Option<usize> {
    // Map symbol names to function pointers
    let addr: usize = match name {
        // Array operations
        "rt_array_new" => simple_runtime::rt_array_new as *const () as usize,
        "rt_array_free" => value::rt_array_free as *const () as usize,
        "rt_array_free_deep" => value::rt_array_free_deep as *const () as usize,
        "rt_array_free_deep_numbers" => value::rt_array_free_deep_numbers as *const () as usize,
        "rt_string_free" => value::rt_string_free as *const () as usize,
        "rt_string_unscoped" => value::rt_string_unscoped as *const () as usize,
        "rt_object_unscoped" => value::rt_object_unscoped as *const () as usize,
        "rt_object_release_ok" => value::rt_object_release_ok as *const () as usize,
        "rt_allocation_owner_identity_v1" => value::rt_allocation_owner_identity_v1 as *const () as usize,
        "rt_string_release_fresh" => value::rt_string_release_fresh as *const () as usize,
        "rt_array_push" => simple_runtime::rt_array_push as *const () as usize,
        "rt_array_get" => simple_runtime::rt_array_get as *const () as usize,
        "rt_array_get_text" => value::rt_array_get_text as *const () as usize,
        "rt_array_set" => simple_runtime::rt_array_set as *const () as usize,
        "rt_array_set_text" => value::rt_array_set_text as *const () as usize,
        "rt_byte_array_new" => simple_runtime::rt_byte_array_new as *const () as usize,
        "rt_byte_array_new_len" => simple_runtime::rt_byte_array_new_len as *const () as usize,
        "rt_byte_array_from_hex" => value::rt_byte_array_from_hex as *const () as usize,
        "rt_array_from_hex_bytes" => value::rt_array_from_hex_bytes as *const () as usize,
        "rt_array_fill_span" => value::rt_array_fill_span as *const () as usize,
        "rt_array_new_with_cap_u64" => value::rt_array_new_with_cap_u64 as *const () as usize,
        "rt_array_new_with_cap_f64" => value::rt_array_new_with_cap_f64 as *const () as usize,
        "rt_bytes_u8_at" => value::rt_bytes_u8_at as *const () as usize,
        "rt_bytes_u32_le_at" => value::rt_bytes_u32_le_at as *const () as usize,
        "rt_bytes_u64_le_at" => value::rt_bytes_u64_le_at as *const () as usize,
        "rt_bytes_u8_set" => value::rt_bytes_u8_set as *const () as usize,
        "rt_array_data_ptr" => value::rt_array_data_ptr as *const () as usize,
        "rt_ptr_write_bytes_raw" => value::rt_ptr_write_bytes_raw_shim as *const () as usize,
        "rt_array_data_ptr_text" => value::rt_array_data_ptr_text as *const () as usize,
        "rt_array_header_ptr" => value::rt_array_header_ptr as *const () as usize,
        "rt_array_set_len_known" => value::rt_array_set_len_known as *const () as usize,
        "rt_array_set_len_known_text" => value::rt_array_set_len_known_text as *const () as usize,
        "rt_typed_bytes_u8_data_at" => value::rt_typed_bytes_u8_data_at as *const () as usize,
        "rt_array_is_byte_packed" => value::rt_array_is_byte_packed as *const () as usize,
        "rt_typed_bytes_u8_push" => value::rt_typed_bytes_u8_push as *const () as usize,
        "rt_typed_words_u32_at" => value::rt_typed_words_u32_at as *const () as usize,
        "rt_typed_words_u32_data_at" => value::rt_typed_words_u32_data_at as *const () as usize,
        "rt_typed_words_u32_unchecked" => value::rt_typed_words_u32_unchecked as *const () as usize,
        "rt_typed_words_u32_push" => value::rt_typed_words_u32_push as *const () as usize,
        "rt_typed_words_u32_push_known_at" => value::rt_typed_words_u32_push_known_at as *const () as usize,
        "rt_typed_words_u32_push_known_data_at" => value::rt_typed_words_u32_push_known_data_at as *const () as usize,
        "rt_typed_words_u32_store_known_data_at" => value::rt_typed_words_u32_store_known_data_at as *const () as usize,
        "rt_typed_words_u32_set" => value::rt_typed_words_u32_set as *const () as usize,
        "rt_typed_words_u64_at" => value::rt_typed_words_u64_at as *const () as usize,
        "rt_typed_words_u64_data_at" => value::rt_typed_words_u64_data_at as *const () as usize,
        "rt_typed_words_u64_data_at_checked" => value::rt_typed_words_u64_data_at_checked as *const () as usize,
        "rt_typed_words_u64_raw_data_at" => value::rt_typed_words_u64_raw_data_at as *const () as usize,
        "rt_typed_words_u64_unchecked" => value::rt_typed_words_u64_unchecked as *const () as usize,
        "rt_typed_words_u64_push" => value::rt_typed_words_u64_push as *const () as usize,
        "rt_typed_words_u64_push_known_at" => value::rt_typed_words_u64_push_known_at as *const () as usize,
        "rt_typed_words_u64_push_known_data_at" => value::rt_typed_words_u64_push_known_data_at as *const () as usize,
        "rt_typed_words_u64_store_known_data_at" => value::rt_typed_words_u64_store_known_data_at as *const () as usize,
        "rt_typed_words_u64_set" => value::rt_typed_words_u64_set as *const () as usize,
        "rt_typed_f64_at" => value::rt_typed_f64_at as *const () as usize,
        "rt_typed_f64_set" => value::rt_typed_f64_set as *const () as usize,
        "rt_typed_f64_push" => value::rt_typed_f64_push as *const () as usize,
        "rt_array_concat_checked" => value::rt_array_concat_checked as *const () as usize,
        "rt_float_array_extend" => value::rt_float_array_extend as *const () as usize,
        "rt_float_array_numeric_input" => value::rt_float_array_numeric_input as *const () as usize,
        "rt_typed_f64_store_type_trap" => value::rt_typed_f64_store_type_trap as *const () as usize,
        "rt_typed_words_i64_at" => value::rt_typed_words_i64_at as *const () as usize,
        "rt_typed_words_i64_set" => value::rt_typed_words_i64_set as *const () as usize,
        "rt_typed_words_byte_write_trap" => value::rt_typed_words_byte_write_trap as *const () as usize,
        "rt_trap_index_oob" => value::rt_trap_index_oob as *const () as usize,
        "rt_trap_div_zero" => value::rt_trap_div_zero as *const () as usize,
        "rt_trap_negative_exponent" => value::rt_trap_negative_exponent as *const () as usize,
        "rt_typed_words_i64_push" => value::rt_typed_words_i64_push as *const () as usize,
        "rt_array_pop" => simple_runtime::rt_array_pop as *const () as usize,
        "rt_array_clear" => value::rt_array_clear as *const () as usize,
        "rt_array_reserve" => value::rt_array_reserve as *const () as usize,
        "rt_transient_array_scope_begin" => value::rt_transient_array_scope_begin as *const () as usize,
        "rt_transient_array_scope_pause" => value::rt_transient_array_scope_pause as *const () as usize,
        "rt_transient_heap_promote" => value::rt_transient_heap_promote as *const () as usize,
        "rt_transient_heap_promote_share_begin" => value::rt_transient_heap_promote_share_begin as *const () as usize,
        "rt_transient_heap_promote_share_end" => value::rt_transient_heap_promote_share_end as *const () as usize,
        "rt_session_heap_begin" => value::rt_session_heap_begin as *const () as usize,
        "rt_session_heap_end" => value::rt_session_heap_end as *const () as usize,
        "rt_session_alloc_begin" => value::rt_session_alloc_begin as *const () as usize,
        "rt_session_alloc_end" => value::rt_session_alloc_end as *const () as usize,
        "rt_transient_heap_adopt" => value::rt_transient_heap_adopt as *const () as usize,
        "rt_session_heap_id" => value::rt_session_heap_id as *const () as usize,
        "rt_transient_array_scope_end" => value::rt_transient_array_scope_end as *const () as usize,
        "rt_rc_share" => value::rt_rc_share as *const () as usize,
        "rt_rc_retain" => value::rt_rc_retain as *const () as usize,
        "rt_rc_release" => value::rt_rc_release as *const () as usize,
        "rt_rc_count" => value::rt_rc_count as *const () as usize,
        "rt_num_box_rc_share_fresh" => value::rt_num_box_rc_share_fresh as *const () as usize,
        "rt_num_box_rc_retain" => value::rt_num_box_rc_retain as *const () as usize,
        "rt_num_box_rc_release" => value::rt_num_box_rc_release as *const () as usize,
        "rt_heap_graph_bytes" => value::rt_heap_graph_bytes as *const () as usize,
        // Diagnostic heap counters. Registered here as well as in
        // codegen::runtime_sffi so a JIT-hosted call resolves to the real
        // counter instead of silently returning nil (which is
        // indistinguishable from a true 0 and has hidden defects before).
        "rt_heap_live_bytes" => value::heap::rt_heap_live_bytes as *const () as usize,
        "rt_heap_peak_bytes" => value::heap::rt_heap_peak_bytes as *const () as usize,
        "rt_heap_alloc_count" => value::heap::rt_heap_alloc_count as *const () as usize,
        "rt_heap_free_count" => value::heap::rt_heap_free_count as *const () as usize,
        // Receiver-polymorphic map (array or Option). See rt_map.
        "rt_map" => simple_runtime::rt_map as *const () as usize,
        "rt_array_all" => simple_runtime::rt_array_all as *const () as usize,
        "rt_array_any" => simple_runtime::rt_array_any as *const () as usize,
        "rt_array_filter" => simple_runtime::rt_array_filter as *const () as usize,
        "rt_array_find" => simple_runtime::rt_array_find as *const () as usize,
        "rt_array_map" => simple_runtime::rt_array_map as *const () as usize,
        "rt_array_each" => simple_runtime::rt_array_each as *const () as usize,
        "rt_array_reduce" => simple_runtime::rt_array_reduce as *const () as usize,
        "rt_array_extend_i64" => value::rt_array_extend_i64 as *const () as usize,
        "rt_len" => value::rt_len as *const () as usize,

        // Tuple operations
        "rt_tuple_new" => simple_runtime::rt_tuple_new as *const () as usize,
        "rt_tuple_set" => simple_runtime::rt_tuple_set as *const () as usize,
        "rt_tuple_get" => simple_runtime::rt_tuple_get as *const () as usize,
        "rt_tuple_len" => simple_runtime::rt_tuple_len as *const () as usize,

        // Dict operations
        "rt_dict_new" => simple_runtime::rt_dict_new as *const () as usize,
        "rt_dict_copy" => value::rt_dict_copy as *const () as usize,
        "rt_dict_set" => simple_runtime::rt_dict_set as *const () as usize,
        "rt_dict_get" => simple_runtime::rt_dict_get as *const () as usize,
        "rt_dict_len" => simple_runtime::rt_dict_len as *const () as usize,
        "rt_dict_clear" => value::rt_dict_clear as *const () as usize,
        "rt_dict_keys" => value::rt_dict_keys as *const () as usize,
        "rt_dict_values" => value::rt_dict_values as *const () as usize,
        "rt_dict_scope_read_bound_v1" => value::rt_dict_scope_read_bound_v1 as *const () as usize,
        "rt_dict_scope_read_owner_v1" => value::rt_dict_scope_read_owner_v1 as *const () as usize,
        "rt_dict_scope_read_epoch_v1" => value::rt_dict_scope_read_epoch_v1 as *const () as usize,
        "rt_dict_scope_read_meta_v1" => value::rt_dict_scope_read_meta_v1 as *const () as usize,
        "rt_dict_scope_read_slot_v1" => value::rt_dict_scope_read_slot_v1 as *const () as usize,

        // Host/GPU lane marker runtime bridge
        "rt_host_gpu_lane_event" => host_gpu_lane::rt_host_gpu_lane_event as *const () as usize,
        "rt_host_gpu_lane_reset" => host_gpu_lane::rt_host_gpu_lane_reset as *const () as usize,
        "rt_host_gpu_lane_event_count" => host_gpu_lane::rt_host_gpu_lane_event_count as *const () as usize,
        "rt_host_gpu_lane_begin_count" => host_gpu_lane::rt_host_gpu_lane_begin_count as *const () as usize,
        "rt_host_gpu_lane_end_count" => host_gpu_lane::rt_host_gpu_lane_end_count as *const () as usize,
        "rt_host_gpu_lane_last_lane" => host_gpu_lane::rt_host_gpu_lane_last_lane as *const () as usize,
        "rt_host_gpu_lane_last_phase" => host_gpu_lane::rt_host_gpu_lane_last_phase as *const () as usize,
        "rt_host_gpu_queue_reset" => host_gpu_lane::rt_host_gpu_queue_reset as *const () as usize,
        "rt_host_gpu_queue_emit" => host_gpu_lane::rt_host_gpu_queue_emit as *const () as usize,
        "rt_host_gpu_queue_drain" => host_gpu_lane::rt_host_gpu_queue_drain as *const () as usize,
        "rt_host_gpu_queue_submit" => host_gpu_lane::rt_host_gpu_queue_submit as *const () as usize,
        "rt_host_gpu_queue_complete" => host_gpu_lane::rt_host_gpu_queue_complete as *const () as usize,
        "rt_host_gpu_queue_packet_count" => host_gpu_lane::rt_host_gpu_queue_packet_count as *const () as usize,
        "rt_host_gpu_queue_submitted_count" => host_gpu_lane::rt_host_gpu_queue_submitted_count as *const () as usize,
        "rt_host_gpu_queue_completed_count" => host_gpu_lane::rt_host_gpu_queue_completed_count as *const () as usize,
        "rt_host_gpu_queue_in_flight_count" => host_gpu_lane::rt_host_gpu_queue_in_flight_count as *const () as usize,
        "rt_host_gpu_queue_last_status" => host_gpu_lane::rt_host_gpu_queue_last_status as *const () as usize,
        "rt_host_gpu_queue_last_backend_handle" => {
            host_gpu_lane::rt_host_gpu_queue_last_backend_handle as *const () as usize
        }

        // Process operations
        "rt_process_run" => value::rt_process_run as *const () as usize,
        "rt_process_run_bounded" => value::rt_process_run_bounded as *const () as usize,
        "rt_process_run_bounded_bytes" => value::sffi::env_process::rt_process_run_bounded_bytes as *const () as usize,
        "rt_process_run_timeout" => value::rt_process_run_timeout as *const () as usize,
        "rt_process_run_with_limits" => value::sffi::rt_process_run_with_limits as *const () as usize,
        "rt_process_run_with_limits_tuple" => value::sffi::rt_process_run_with_limits_tuple as *const () as usize,
        "rt_process_spawn" => value::rt_process_spawn as *const () as usize,
        "rt_process_spawn_async" => value::rt_process_spawn_async as *const () as usize,
        "rt_process_spawn_async_value" => value::rt_process_spawn_async_value as *const () as usize,
        "rt_process_spawn_guarded" => value::rt_process_spawn_guarded as *const () as usize,
        "rt_process_execute" => value::rt_process_execute as *const () as usize,
        "rt_exec" => value::rt_exec as *const () as usize,
        "spl_dlopen" => value::spl_dlopen as *const () as usize,
        "spl_backend_plugin_run_v1" => value::spl_backend_plugin_run_v1 as *const () as usize,
        "spl_backend_plugin_describe_v1" => value::spl_backend_plugin_describe_v1 as *const () as usize,
        "spl_dlopen_checked" => value::spl_dlopen_checked as *const () as usize,
        "spl_dlsym" => value::spl_dlsym as *const () as usize,
        "spl_dlsym_checked" => value::spl_dlsym_checked as *const () as usize,
        "spl_dlsym_process_checked" => value::spl_dlsym_process_checked as *const () as usize,
        "spl_dynlib_snapshot_linux" => value::spl_dynlib_snapshot_linux as *const () as usize,
        "spl_dlclose" => value::spl_dlclose as *const () as usize,
        "spl_wffi_call_i64" => value::spl_wffi_call_i64 as *const () as usize,
        "spl_wffi_call_i32_i64_u32_u32_f64_bits" => value::spl_wffi_call_i32_i64_u32_u32_f64_bits as *const () as usize,
        "spl_wffi_call_bool0_checked" => value::spl_wffi_call_bool0_checked as *const () as usize,
        "spl_wffi_call_bool1_checked" => value::spl_wffi_call_bool1_checked as *const () as usize,
        "spl_wffi_call_f64_checked" => value::spl_wffi_call_f64_checked as *const () as usize,
        "spl_wffi_call_i64_checked" => value::spl_wffi_call_i64_checked as *const () as usize,
        "spl_wffi_try_call_i64_out" => value::spl_wffi_try_call_i64_out as *const () as usize,
        "spl_wffi_call_i64_into_bytes" => value::spl_wffi_call_i64_into_bytes as *const () as usize,
        "spl_wffi_call_i64_with_bytes" => value::spl_wffi_call_i64_with_bytes as *const () as usize,
        "spl_wffi_call_i64_with_bytes_checked" => value::spl_wffi_call_i64_with_bytes_checked as *const () as usize,
        "spl_fonts_call_init_blob" => value::spl_fonts_call_init_blob as *const () as usize,
        "spl_fonts_call_init_path" => value::spl_fonts_call_init_path as *const () as usize,
        "spl_fonts_call_layout_text" => value::spl_fonts_call_layout_text as *const () as usize,
        "rt_file_write_bytes_array" => value::rt_file_write_bytes_array as *const () as usize,
        "rt_file_atomic_write" => value::rt_file_atomic_write as *const () as usize,
        "rt_file_atomic_write_last_error" => value::rt_file_atomic_write_last_error as *const () as usize,
        "rt_file_atomic_write_mode" => value::rt_file_atomic_write_mode as *const () as usize,
        "rt_file_atomic_write_bytes_array" => value::rt_file_atomic_write_bytes_array as *const () as usize,
        "rt_pty_open" => value::pty::rt_pty_open as *const () as usize,
        "rt_pty_spawn" => value::pty::rt_pty_spawn as *const () as usize,
        "rt_pty_write" => value::pty::rt_pty_write as *const () as usize,
        "rt_pty_read" => value::pty::rt_pty_read as *const () as usize,
        "rt_pty_close" => value::pty::rt_pty_close as *const () as usize,
        "rt_pty_is_running" => value::pty::rt_pty_is_running as *const () as usize,
        "rt_pty_hangup" => value::pty::rt_pty_hangup as *const () as usize,
        "rt_pty_write_bytes_v1" => value::pty::rt_pty_write_bytes_v1 as *const () as usize,
        "rt_pty_exit_code_v1" => value::pty::rt_pty_exit_code_v1 as *const () as usize,
        "rt_pty_resize" => value::pty::rt_pty_resize as *const () as usize,
        "rt_font_load_array" => crate::interpreter::interpreter_extern::font::rt_font_load_array_jit as *const () as usize,
        "rt_metal_load_library_array" => {
            simple_runtime::metal_graphics_runtime::rt_metal_load_library_array as *const () as usize
        }
        "rt_cuda_module_load_data_array" => {
            simple_runtime::cuda_runtime::rt_cuda_module_load_data_array as *const () as usize
        }
        "rt_cuda_launch_kernel_name_array" => {
            simple_runtime::cuda_runtime::rt_cuda_launch_kernel_name_array as *const () as usize
        }
        "rt_cuda_memcpy_htod_array" => simple_runtime::cuda_runtime::rt_cuda_memcpy_htod_array as *const () as usize,
        "rt_vulkan_copy_to_buffer_array" => {
            simple_runtime::vulkan_graphics_runtime::rt_vulkan_copy_to_buffer_array as *const () as usize
        }
        "rt_vulkan_copy_from_buffer_array" => {
            simple_runtime::vulkan_graphics_runtime::rt_vulkan_copy_from_buffer_array as *const () as usize
        }
        "rt_vulkan_copy_from_buffer_regions" => {
            simple_runtime::vulkan_graphics_runtime::rt_vulkan_copy_from_buffer_regions as *const () as usize
        }
        "rt_vulkan_copy_from_buffer_strided" => {
            simple_runtime::vulkan_graphics_runtime::rt_vulkan_copy_from_buffer_strided as *const () as usize
        }
        "rt_vulkan_compile_spirv_array" => {
            simple_runtime::vulkan_graphics_runtime::rt_vulkan_compile_spirv_array as *const () as usize
        }
        "rt_vulkan_push_constants_array" => {
            simple_runtime::vulkan_graphics_runtime::rt_vulkan_push_constants_array as *const () as usize
        }
        "rt_vulkan_present_buffer_regions" => {
            simple_runtime::vulkan_graphics_runtime::rt_vulkan_present_buffer_regions as *const () as usize
        }
        "rt_provider_query_v1_call" => simple_runtime::rt_provider_query_v1_call as *const () as usize,
        "rt_cli_command_v1_call" => simple_runtime::value::sffi::rt_cli_command_v1_call as *const () as usize,
        "rt_host_dynlib_open" => value::rt_host_dynlib_open as *const () as usize,
        "rt_host_dynlib_symbol" => value::rt_host_dynlib_symbol as *const () as usize,
        "rt_host_dynlib_close" => value::rt_host_dynlib_close as *const () as usize,
        "rt_process_is_running" => value::rt_process_is_running as *const () as usize,
        "rt_process_wait" => value::rt_process_wait as *const () as usize,
        "rt_process_kill" => value::rt_process_kill as *const () as usize,

        // Index/slice operations
        "rt_index_get" => simple_runtime::rt_index_get as *const () as usize,
        "rt_get" => simple_runtime::rt_get as *const () as usize,
        "rt_index_set" => simple_runtime::rt_index_set as *const () as usize,
        "rt_collection_set" => simple_runtime::rt_collection_set as *const () as usize,
        "rt_slice" => simple_runtime::rt_slice as *const () as usize,
        "rt_slice_text_bytes" => simple_runtime::rt_slice_text_bytes as *const () as usize,
        "rt_string_slice_fresh" => simple_runtime::rt_string_slice_fresh as *const () as usize,
        "rt_string_count" => simple_runtime::rt_string_count as *const () as usize,
        "rt_contains" => value::rt_contains as *const () as usize,

        // String operations
        "rt_string_new" => simple_runtime::rt_string_new as *const () as usize,
        "rt_string_new_literal" => simple_runtime::rt_string_new_literal as *const () as usize,
        "rt_string_concat" => simple_runtime::rt_string_concat as *const () as usize,
        "rt_any_add" => simple_runtime::rt_any_add as *const () as usize,
        "rt_string_builder_new" => simple_runtime::rt_string_builder_new as *const () as usize,
        "rt_string_builder_push" => simple_runtime::rt_string_builder_push as *const () as usize,
        "rt_string_builder_finish" => simple_runtime::rt_string_builder_finish as *const () as usize,
        "rt_string_builder_len" => simple_runtime::rt_string_builder_len as *const () as usize,
        "rt_string_builder_free" => simple_runtime::rt_string_builder_free as *const () as usize,
        "rt_string_eq" => simple_runtime::rt_string_eq as *const () as usize,
        "rt_string_char_code_at" => value::rt_string_char_code_at as *const () as usize,
        "rt_string_byte_at" => value::rt_string_byte_at as *const () as usize,
        "rt_cstring_to_text" => simple_runtime::rt_cstring_to_text as *const () as usize,

        // Value creation/conversion
        "rt_value_int" => simple_runtime::rt_value_int as *const () as usize,
        "rt_value_u64" => simple_runtime::rt_value_u64 as *const () as usize,
        "rt_value_u64_compact" => simple_runtime::rt_value_u64_compact as *const () as usize,
        "rt_value_is_u64" => simple_runtime::rt_value_is_u64 as *const () as usize,
        "rt_value_unit" => simple_runtime::rt_value_unit as *const () as usize,
        "rt_value_is_unit" => simple_runtime::rt_value_is_unit as *const () as usize,
        "rt_unit_type_id" => simple_runtime::rt_unit_type_id as *const () as usize,
        "rt_unit_inner" => simple_runtime::rt_unit_inner as *const () as usize,
        "rt_value_float" => simple_runtime::rt_value_float as *const () as usize,
        "rt_value_bool" => simple_runtime::rt_value_bool as *const () as usize,
        "rt_value_nil" => simple_runtime::rt_value_nil as *const () as usize,
        "rt_value_as_int" => simple_runtime::rt_value_as_int as *const () as usize,
        "rt_value_as_bool" => simple_runtime::rt_value_as_bool as *const () as usize,
        "rt_value_as_u64" => simple_runtime::rt_value_as_u64 as *const () as usize,
        "rt_value_as_float" => simple_runtime::rt_value_as_float as *const () as usize,

        // Object operations
        "rt_object_new" => simple_runtime::rt_object_new as *const () as usize,
        "rt_object_field_get" => simple_runtime::rt_object_field_get as *const () as usize,
        "rt_object_field_set" => simple_runtime::rt_object_field_set as *const () as usize,

        // Closure operations
        "rt_closure_new" => simple_runtime::rt_closure_new as *const () as usize,
        "rt_closure_set_capture" => simple_runtime::rt_closure_set_capture as *const () as usize,
        "rt_closure_get_capture" => simple_runtime::rt_closure_get_capture as *const () as usize,
        "rt_closure_func_ptr" => simple_runtime::rt_closure_func_ptr as *const () as usize,

        // Enum operations
        "rt_enum_new" => simple_runtime::rt_enum_new as *const () as usize,
        "rt_enum_new_none" => simple_runtime::rt_enum_new_none as *const () as usize,
        "rt_enum_new_raw_f64" => simple_runtime::rt_enum_new_raw_f64 as *const () as usize,
        "rt_is_none_variant" => simple_runtime::rt_is_none_variant as *const () as usize,
        "rt_enum_register_name" => simple_runtime::rt_enum_register_name as *const () as usize,
        "rt_enum_register_raw_f64_payload" => simple_runtime::rt_enum_register_raw_f64_payload as *const () as usize,
        "rt_enum_register_renderer" => simple_runtime::rt_enum_register_renderer as *const () as usize,
        "rt_struct_register_any_renderer" => {
            simple_runtime::rt_struct_register_any_renderer as *const () as usize
        }
        "rt_enum_check_discriminant" => simple_runtime::rt_enum_check_discriminant as *const () as usize,
        "rt_enum_check_variant" => simple_runtime::rt_enum_check_variant as *const () as usize,
        "rt_try_is_absent" => simple_runtime::rt_try_is_absent as *const () as usize,
        "rt_enum_id" => simple_runtime::rt_enum_id as *const () as usize,
        "rt_enum_discriminant" => simple_runtime::rt_enum_discriminant as *const () as usize,
        "rt_enum_payload" => simple_runtime::rt_enum_payload as *const () as usize,
        "rt_enum_payload_tagged" => simple_runtime::rt_enum_payload_tagged as *const () as usize,
        "rt_unwrap_or_else" => value::rt_unwrap_or_else as *const () as usize,
        "rt_unwrap_or_trap_tagged" => value::rt_unwrap_or_trap_tagged as *const () as usize,
        "rt_enum_box_free" => simple_runtime::rt_enum_box_free as *const () as usize,
        "rt_option_release_local" => simple_runtime::rt_option_release_local as *const () as usize,
        "rt_enum_release_fresh" => simple_runtime::rt_enum_release_fresh as *const () as usize,
        "rt_float_release_fresh" => simple_runtime::rt_float_release_fresh as *const () as usize,
        "rt_float_release_fresh_unless_returned" => simple_runtime::rt_float_release_fresh_unless_returned as *const () as usize,
        "rt_float_unscoped_token" => simple_runtime::rt_float_unscoped_token as *const () as usize,
        "rt_closure_set_boundary_facts" => simple_runtime::rt_closure_set_boundary_facts as *const () as usize,
        "rt_closure_release_fresh" => simple_runtime::rt_closure_release_fresh as *const () as usize,
        "rt_closure_unscoped" => simple_runtime::rt_closure_unscoped as *const () as usize,
        "rt_closure_boundary_facts" => simple_runtime::rt_closure_boundary_facts as *const () as usize,
        "rt_closure_new_text_borrow" => simple_runtime::rt_closure_new_text_borrow as *const () as usize,
        "rt_closure_borrows_text" => simple_runtime::rt_closure_borrows_text as *const () as usize,

        // Raw memory allocation
        "rt_alloc" => simple_runtime::rt_alloc as *const () as usize,
        "rt_free" => simple_runtime::rt_free as *const () as usize,
        "rt_ptr_to_value" => simple_runtime::rt_ptr_to_value as *const () as usize,
        "rt_value_to_ptr" => simple_runtime::rt_value_to_ptr as *const () as usize,

        // Async/concurrency operations
        "rt_wait" => simple_runtime::rt_wait as *const () as usize,
        "rt_thread_error" => simple_runtime::rt_thread_error as *const () as usize,
        "rt_thread_error_limited" => simple_runtime::rt_thread_error_limited as *const () as usize,
        "rt_get_host_target_code" => value::rt_get_host_target_code as *const () as usize,
        "rt_future_new" => simple_runtime::rt_future_new as *const () as usize,
        "rt_future_await" => simple_runtime::rt_future_await as *const () as usize,
        "rt_actor_spawn" => simple_runtime::rt_actor_spawn as *const () as usize,
        "rt_actor_send" => simple_runtime::rt_actor_send as *const () as usize,
        "rt_actor_stop" => simple_runtime::rt_actor_stop as *const () as usize,
        "rt_actor_try_send" => simple_runtime::rt_actor_try_send as *const () as usize,
        "rt_actor_recv" => simple_runtime::rt_actor_recv as *const () as usize,
        "rt_pool_submit" => simple_runtime::rt_pool_submit as *const () as usize,
        "rt_pool_join" => simple_runtime::rt_pool_join as *const () as usize,
        "rt_pool_is_done" => simple_runtime::rt_pool_is_done as *const () as usize,
        "rt_pool_set_parallelism" => simple_runtime::rt_pool_set_parallelism as *const () as usize,
        "rt_pool_get_parallelism" => simple_runtime::rt_pool_get_parallelism as *const () as usize,
        "rt_pool_uses_global_fifo_queue" => simple_runtime::rt_pool_uses_global_fifo_queue as *const () as usize,
        "rt_pool_uses_work_stealing" => simple_runtime::rt_pool_uses_work_stealing as *const () as usize,
        "rt_pool_safepoint" => simple_runtime::rt_pool_safepoint as *const () as usize,
        "rt_pool_worker_active" => simple_runtime::rt_pool_worker_active as *const () as usize,
        "rt_pool_submitted_count" => simple_runtime::rt_pool_submitted_count as *const () as usize,
        "rt_pool_completed_count" => simple_runtime::rt_pool_completed_count as *const () as usize,
        "rt_pool_pending_count" => simple_runtime::rt_pool_pending_count as *const () as usize,
        "rt_pool_busy_count" => simple_runtime::rt_pool_busy_count as *const () as usize,
        "rt_pool_blocked_count" => simple_runtime::rt_pool_blocked_count as *const () as usize,
        "rt_pool_state_create_v1" => simple_runtime::rt_pool_state_create_v1 as *const () as usize,
        "rt_pool_state_try_submit_i64_v1" => simple_runtime::rt_pool_state_try_submit_i64_v1 as *const () as usize,
        "rt_pool_task_status_i64_v1" => simple_runtime::rt_pool_task_status_i64_v1 as *const () as usize,
        "rt_pool_task_join_i64_v1" => simple_runtime::rt_pool_task_join_i64_v1 as *const () as usize,
        "rt_pool_task_release_i64_v1" => simple_runtime::rt_pool_task_release_i64_v1 as *const () as usize,
        "rt_pool_state_close_v1" => simple_runtime::rt_pool_state_close_v1 as *const () as usize,
        "rt_pool_state_join_idle_v1" => simple_runtime::rt_pool_state_join_idle_v1 as *const () as usize,
        "rt_pool_state_outstanding_v1" => simple_runtime::rt_pool_state_outstanding_v1 as *const () as usize,
        "rt_pool_state_pending_v1" => simple_runtime::rt_pool_state_pending_v1 as *const () as usize,
        "rt_pool_state_running_v1" => simple_runtime::rt_pool_state_running_v1 as *const () as usize,
        "rt_pool_state_completed_v1" => simple_runtime::rt_pool_state_completed_v1 as *const () as usize,
        "rt_pool_state_destroy_v1" => simple_runtime::rt_pool_state_destroy_v1 as *const () as usize,

        // Generator operations
        "rt_generator_new" => simple_runtime::rt_generator_new as *const () as usize,
        "rt_generator_next" => simple_runtime::rt_generator_next as *const () as usize,
        "rt_generator_get_state" => simple_runtime::rt_generator_get_state as *const () as usize,
        "rt_generator_set_state" => simple_runtime::rt_generator_set_state as *const () as usize,
        "rt_generator_store_slot" => simple_runtime::rt_generator_store_slot as *const () as usize,
        "rt_generator_load_slot" => simple_runtime::rt_generator_load_slot as *const () as usize,
        "rt_generator_get_ctx" => simple_runtime::rt_generator_get_ctx as *const () as usize,
        "rt_generator_mark_done" => simple_runtime::rt_generator_mark_done as *const () as usize,

        // Interpreter bridge SFFI
        "rt_interp_call" => value::rt_interp_call as *const () as usize,
        "rt_interp_eval" => value::rt_interp_eval as *const () as usize,

        // Comparison/equality operations
        "rt_value_compare" => value::rt_value_compare as *const () as usize,
        "rt_value_eq" => value::rt_value_eq as *const () as usize,

        // Error handling
        "rt_function_not_found" => value::rt_function_not_found as *const () as usize,
        "rt_method_not_found" => value::rt_method_not_found as *const () as usize,
        "rt_value_not_callable" => value::rt_value_not_callable as *const () as usize,

        // I/O operations
        "rt_print_str" => value::rt_print_str as *const () as usize,
        "rt_println_str" => value::rt_println_str as *const () as usize,
        "rt_eprint_str" => value::rt_eprint_str as *const () as usize,
        "rt_eprintln_str" => value::rt_eprintln_str as *const () as usize,
        "rt_print_value" => value::rt_print_value as *const () as usize,
        "rt_println_value" => value::rt_println_value as *const () as usize,
        "rt_eprint_value" => value::rt_eprint_value as *const () as usize,
        "rt_eprintln_value" => value::rt_eprintln_value as *const () as usize,
        "rt_raw_u64_to_string" => value::rt_raw_u64_to_string as *const () as usize,
        "rt_raw_i64_to_string" => value::rt_raw_i64_to_string as *const () as usize,
        "rt_raw_f32_to_string" => value::rt_raw_f32_to_string as *const () as usize,
        // Flat-optional print helpers: emitted for `print opt` (e.g.
        // `print s.parse_int()`). Without an explicit address here a Windows
        // JIT cannot reach them (no dlsym fallback for exe symbols) and strict
        // mode refuses the module. doc/08_tracking/bug/jit_primitive_method_parity_gaps_2026-11-13.md
        "rt_opt_i64_to_string" => simple_runtime::rt_opt_i64_to_string as *const () as usize,
        "rt_i64_to_hex" => simple_runtime::rt_i64_to_hex as *const () as usize,
        "rt_opt_value_to_string" => simple_runtime::rt_opt_value_to_string as *const () as usize,
        "rt_opt_f64_value_to_string" => simple_runtime::rt_opt_f64_value_to_string as *const () as usize,
        "rt_option_float_bits" => simple_runtime::rt_option_float_bits as *const () as usize,
        "rt_option_float_tagged" => simple_runtime::rt_option_float_tagged as *const () as usize,
        "rt_option_float_pack" => simple_runtime::rt_option_float_pack as *const () as usize,
        "rt_option_float_tag" => simple_runtime::rt_option_float_tag as *const () as usize,
        "rt_float_option_release_word" => simple_runtime::rt_float_option_release_word as *const () as usize,
        "rt_box_flat_i64_option_for_any" => simple_runtime::rt_box_flat_i64_option_for_any as *const () as usize,
        "rt_box_flat_bool_option_for_any" => simple_runtime::rt_box_flat_bool_option_for_any as *const () as usize,
        "rt_box_flat_f64_option_for_any" => simple_runtime::rt_box_flat_f64_option_for_any as *const () as usize,
        "rt_box_tagged_option_for_any" => simple_runtime::rt_box_tagged_option_for_any as *const () as usize,
        "rt_opt_bool_to_string" => simple_runtime::rt_opt_bool_to_string as *const () as usize,
        "rt_opt_f64_to_string" => simple_runtime::rt_opt_f64_to_string as *const () as usize,
        "rt_capture_stdout_start" => value::rt_capture_stdout_start as *const () as usize,
        "rt_capture_stderr_start" => value::rt_capture_stderr_start as *const () as usize,
        "rt_file_mmap_len" => value::rt_file_mmap_len as *const () as usize,
        "rt_file_mmap_read_text_rv" => value::rt_file_mmap_read_text_rv as *const () as usize,
        "rt_file_mmap_read_bytes_rv" => value::rt_file_mmap_read_bytes_rv as *const () as usize,
        "rt_io_tcp_read_exact" => simple_runtime::rt_io_tcp_read_exact as *const () as usize,
        "rt_io_tcp_read_exact_len" => simple_runtime::rt_io_tcp_read_exact_len as *const () as usize,
        "rt_io_tcp_write_text_read_exact_len" => {
            simple_runtime::rt_io_tcp_write_text_read_exact_len as *const () as usize
        }

        // Security gate AOP runtime operations
        "rt_security_enter_gate" => simple_runtime::rt_security_enter_gate as *const () as usize,
        "rt_security_exit_gate" => simple_runtime::rt_security_exit_gate as *const () as usize,
        "rt_security_require_policy" => simple_runtime::rt_security_require_policy as *const () as usize,
        "rt_security_enter_sandbox" => simple_runtime::rt_security_enter_sandbox as *const () as usize,
        "rt_security_exit_sandbox" => simple_runtime::rt_security_exit_sandbox as *const () as usize,
        "rt_security_audit_start" => simple_runtime::rt_security_audit_start as *const () as usize,
        "rt_security_audit_success" => simple_runtime::rt_security_audit_success as *const () as usize,
        "rt_security_audit_failure" => simple_runtime::rt_security_audit_failure as *const () as usize,
        "rt_security_reset_counters" => simple_runtime::rt_security_reset_counters as *const () as usize,
        "rt_security_gate_depth" => simple_runtime::rt_security_gate_depth as *const () as usize,
        "rt_security_policy_checks" => simple_runtime::rt_security_policy_checks as *const () as usize,
        "rt_security_audit_events" => simple_runtime::rt_security_audit_events as *const () as usize,
        "rt_security_last_gate_id" => simple_runtime::rt_security_last_gate_id as *const () as usize,
        "rt_security_last_policy_id" => simple_runtime::rt_security_last_policy_id as *const () as usize,
        "rt_security_last_sandbox_id" => simple_runtime::rt_security_last_sandbox_id as *const () as usize,
        "rt_security_last_sandbox_backend_id" => {
            simple_runtime::rt_security_last_sandbox_backend_id as *const () as usize
        }
        "rt_security_last_sandbox_capability_handles" => {
            simple_runtime::rt_security_last_sandbox_capability_handles as *const () as usize
        }
        "rt_security_last_audit_id" => simple_runtime::rt_security_last_audit_id as *const () as usize,
        "rt_security_load_registry_sdn" => simple_runtime::rt_security_load_registry_sdn as *const () as usize,
        "rt_security_loaded_registry_entries" => {
            simple_runtime::rt_security_loaded_registry_entries as *const () as usize
        }
        "rt_security_register_policy" => simple_runtime::rt_security_register_policy as *const () as usize,
        "rt_security_policy_allowed" => simple_runtime::rt_security_policy_allowed as *const () as usize,
        "rt_security_register_sandbox" => simple_runtime::rt_security_register_sandbox as *const () as usize,
        "rt_security_sandbox_registered" => simple_runtime::rt_security_sandbox_registered as *const () as usize,
        "rt_security_sandbox_capability_allowed" => {
            simple_runtime::rt_security_sandbox_capability_allowed as *const () as usize
        }
        "rt_security_last_sandbox_capability_allowed" => {
            simple_runtime::rt_security_last_sandbox_capability_allowed as *const () as usize
        }
        "rt_security_sandbox_capability_denials" => {
            simple_runtime::rt_security_sandbox_capability_denials as *const () as usize
        }
        "rt_security_host_import_allowed" => simple_runtime::rt_security_host_import_allowed as *const () as usize,
        "rt_security_last_host_import_allowed" => {
            simple_runtime::rt_security_last_host_import_allowed as *const () as usize
        }
        "rt_security_host_import_denials" => simple_runtime::rt_security_host_import_denials as *const () as usize,

        // Doctest I/O operations (file discovery)
        "doctest_read_file" => simple_runtime::doctest_read_file as *const () as usize,
        "doctest_path_exists" => simple_runtime::doctest_path_exists as *const () as usize,
        "doctest_is_file" => simple_runtime::doctest_is_file as *const () as usize,
        "doctest_is_dir" => simple_runtime::doctest_is_dir as *const () as usize,
        "doctest_walk_directory" => simple_runtime::doctest_walk_directory as *const () as usize,
        "doctest_path_has_extension" => simple_runtime::doctest_path_has_extension as *const () as usize,
        "doctest_path_contains" => simple_runtime::doctest_path_contains as *const () as usize,

        // Cranelift SFFI operations (for self-hosting compiler)
        "rt_cranelift_module_new" => crate::codegen::cranelift_sffi::rt_cranelift_module_new as *const () as usize,
        "rt_cranelift_new_module" => crate::codegen::cranelift_sffi::rt_cranelift_new_module as *const () as usize,
        "rt_cranelift_new_aot_module" => {
            crate::codegen::cranelift_sffi::rt_cranelift_new_aot_module as *const () as usize
        }
        "rt_cranelift_new_aot_module_triple" => {
            crate::codegen::cranelift_sffi::rt_cranelift_new_aot_module_triple as *const () as usize
        }
        "spl_cranelift_new_aot_module_config_v2" => {
            crate::codegen::cranelift_sffi::spl_cranelift_new_aot_module_config_v2 as *const () as usize
        }
        "spl_cranelift_aot_isa_feature_v2" => {
            crate::codegen::cranelift_sffi::spl_cranelift_aot_isa_feature_v2 as *const () as usize
        }
        "spl_cranelift_aot_opt_level_v2" => {
            crate::codegen::cranelift_sffi::spl_cranelift_aot_opt_level_v2 as *const () as usize
        }
        "rt_cranelift_finalize_module" => {
            crate::codegen::cranelift_sffi::rt_cranelift_finalize_module as *const () as usize
        }
        "rt_cranelift_free_module" => crate::codegen::cranelift_sffi::rt_cranelift_free_module as *const () as usize,
        "rt_cranelift_new_signature" => {
            crate::codegen::cranelift_sffi::rt_cranelift_new_signature as *const () as usize
        }
        "rt_cranelift_sig_add_param" => {
            crate::codegen::cranelift_sffi::rt_cranelift_sig_add_param as *const () as usize
        }
        "rt_cranelift_sig_set_return" => {
            crate::codegen::cranelift_sffi::rt_cranelift_sig_set_return as *const () as usize
        }
        "rt_cranelift_declare_function" => {
            crate::codegen::cranelift_sffi::rt_cranelift_declare_function as *const () as usize
        }
        "rt_cranelift_import_function" => {
            crate::codegen::cranelift_sffi::rt_cranelift_import_function as *const () as usize
        }
        "rt_cranelift_begin_function" => {
            crate::codegen::cranelift_sffi::rt_cranelift_begin_function as *const () as usize
        }
        "rt_cranelift_end_function" => crate::codegen::cranelift_sffi::rt_cranelift_end_function as *const () as usize,
        "rt_cranelift_define_function" => {
            crate::codegen::cranelift_sffi::rt_cranelift_define_function as *const () as usize
        }
        "rt_cranelift_aot_define_function" => {
            crate::codegen::cranelift_sffi::rt_cranelift_aot_define_function as *const () as usize
        }
        "rt_cranelift_create_block" => crate::codegen::cranelift_sffi::rt_cranelift_create_block as *const () as usize,
        "rt_cranelift_switch_to_block" => {
            crate::codegen::cranelift_sffi::rt_cranelift_switch_to_block as *const () as usize
        }
        "rt_cranelift_seal_block" => crate::codegen::cranelift_sffi::rt_cranelift_seal_block as *const () as usize,
        "rt_cranelift_seal_all_blocks" => {
            crate::codegen::cranelift_sffi::rt_cranelift_seal_all_blocks as *const () as usize
        }
        "rt_cranelift_iconst" => crate::codegen::cranelift_sffi::rt_cranelift_iconst as *const () as usize,
        "rt_cranelift_fconst" => crate::codegen::cranelift_sffi::rt_cranelift_fconst as *const () as usize,
        "rt_cranelift_bconst" => crate::codegen::cranelift_sffi::rt_cranelift_bconst as *const () as usize,
        "rt_cranelift_null" => crate::codegen::cranelift_sffi::rt_cranelift_null as *const () as usize,
        "rt_cranelift_iadd" => crate::codegen::cranelift_sffi::rt_cranelift_iadd as *const () as usize,
        "rt_cranelift_isub" => crate::codegen::cranelift_sffi::rt_cranelift_isub as *const () as usize,
        "rt_cranelift_imul" => crate::codegen::cranelift_sffi::rt_cranelift_imul as *const () as usize,
        "rt_cranelift_sdiv" => crate::codegen::cranelift_sffi::rt_cranelift_sdiv as *const () as usize,
        "rt_cranelift_udiv" => crate::codegen::cranelift_sffi::rt_cranelift_udiv as *const () as usize,
        "rt_cranelift_srem" => crate::codegen::cranelift_sffi::rt_cranelift_srem as *const () as usize,
        "rt_cranelift_urem" => crate::codegen::cranelift_sffi::rt_cranelift_urem as *const () as usize,
        "rt_cranelift_fadd" => crate::codegen::cranelift_sffi::rt_cranelift_fadd as *const () as usize,
        "rt_cranelift_fsub" => crate::codegen::cranelift_sffi::rt_cranelift_fsub as *const () as usize,
        "rt_cranelift_fmul" => crate::codegen::cranelift_sffi::rt_cranelift_fmul as *const () as usize,
        "rt_cranelift_fdiv" => crate::codegen::cranelift_sffi::rt_cranelift_fdiv as *const () as usize,
        "rt_cranelift_band" => crate::codegen::cranelift_sffi::rt_cranelift_band as *const () as usize,
        "rt_cranelift_bor" => crate::codegen::cranelift_sffi::rt_cranelift_bor as *const () as usize,
        "rt_cranelift_bxor" => crate::codegen::cranelift_sffi::rt_cranelift_bxor as *const () as usize,
        "rt_cranelift_bnot" => crate::codegen::cranelift_sffi::rt_cranelift_bnot as *const () as usize,
        "rt_cranelift_ishl" => crate::codegen::cranelift_sffi::rt_cranelift_ishl as *const () as usize,
        "rt_cranelift_sshr" => crate::codegen::cranelift_sffi::rt_cranelift_sshr as *const () as usize,
        "rt_cranelift_ushr" => crate::codegen::cranelift_sffi::rt_cranelift_ushr as *const () as usize,
        "rt_cranelift_icmp" => crate::codegen::cranelift_sffi::rt_cranelift_icmp as *const () as usize,
        "rt_cranelift_fcmp" => crate::codegen::cranelift_sffi::rt_cranelift_fcmp as *const () as usize,
        "rt_cranelift_load" => crate::codegen::cranelift_sffi::rt_cranelift_load as *const () as usize,
        "rt_cranelift_store" => crate::codegen::cranelift_sffi::rt_cranelift_store as *const () as usize,
        "rt_cranelift_stack_slot" => crate::codegen::cranelift_sffi::rt_cranelift_stack_slot as *const () as usize,
        "rt_cranelift_stack_addr" => crate::codegen::cranelift_sffi::rt_cranelift_stack_addr as *const () as usize,
        "rt_cranelift_jump" => crate::codegen::cranelift_sffi::rt_cranelift_jump as *const () as usize,
        "rt_cranelift_brif" => crate::codegen::cranelift_sffi::rt_cranelift_brif as *const () as usize,
        "rt_cranelift_return" => crate::codegen::cranelift_sffi::rt_cranelift_return as *const () as usize,
        "rt_cranelift_return_void" => crate::codegen::cranelift_sffi::rt_cranelift_return_void as *const () as usize,
        "rt_cranelift_trap" => crate::codegen::cranelift_sffi::rt_cranelift_trap as *const () as usize,
        "rt_cranelift_call_args_clear" => {
            crate::codegen::cranelift_sffi::rt_cranelift_call_args_clear as *const () as usize
        }
        "rt_cranelift_call_arg" => crate::codegen::cranelift_sffi::rt_cranelift_call_arg as *const () as usize,
        "rt_cranelift_call" => crate::codegen::cranelift_sffi::rt_cranelift_call as *const () as usize,
        "rt_cranelift_call_indirect" => {
            crate::codegen::cranelift_sffi::rt_cranelift_call_indirect as *const () as usize
        }
        "rt_cranelift_declare_string_data" => {
            crate::codegen::cranelift_sffi::rt_cranelift_declare_string_data as *const () as usize
        }
        "rt_cranelift_declare_global_data" => {
            crate::codegen::cranelift_sffi::rt_cranelift_declare_global_data as *const () as usize
        }
        "rt_cranelift_declare_global_data_v2" => {
            crate::codegen::cranelift_sffi::rt_cranelift_declare_global_data_v2 as *const () as usize
        }
        "rt_cranelift_data_addr_in_func" => {
            crate::codegen::cranelift_sffi::rt_cranelift_data_addr_in_func as *const () as usize
        }
        "rt_cranelift_function_addr_in_func" => {
            crate::codegen::cranelift_sffi::rt_cranelift_function_addr_in_func as *const () as usize
        }
        "rt_cranelift_sextend" => crate::codegen::cranelift_sffi::rt_cranelift_sextend as *const () as usize,
        "rt_cranelift_uextend" => crate::codegen::cranelift_sffi::rt_cranelift_uextend as *const () as usize,
        "rt_cranelift_ireduce" => crate::codegen::cranelift_sffi::rt_cranelift_ireduce as *const () as usize,
        "rt_cranelift_fcvt_to_sint" => crate::codegen::cranelift_sffi::rt_cranelift_fcvt_to_sint as *const () as usize,
        "rt_cranelift_fcvt_to_uint" => crate::codegen::cranelift_sffi::rt_cranelift_fcvt_to_uint as *const () as usize,
        "rt_cranelift_fcvt_from_sint" => {
            crate::codegen::cranelift_sffi::rt_cranelift_fcvt_from_sint as *const () as usize
        }
        "rt_cranelift_fcvt_from_uint" => {
            crate::codegen::cranelift_sffi::rt_cranelift_fcvt_from_uint as *const () as usize
        }
        "rt_cranelift_fpromote" => crate::codegen::cranelift_sffi::rt_cranelift_fpromote as *const () as usize,
        "rt_cranelift_fdemote" => crate::codegen::cranelift_sffi::rt_cranelift_fdemote as *const () as usize,
        "rt_cranelift_bitcast" => crate::codegen::cranelift_sffi::rt_cranelift_bitcast as *const () as usize,
        "rt_cranelift_append_block_param" => {
            crate::codegen::cranelift_sffi::rt_cranelift_append_block_param as *const () as usize
        }
        "rt_cranelift_block_param" => crate::codegen::cranelift_sffi::rt_cranelift_block_param as *const () as usize,
        "rt_cranelift_append_func_params" => {
            crate::codegen::cranelift_sffi::rt_cranelift_append_func_params as *const () as usize
        }
        "rt_cranelift_get_function_ptr" => {
            crate::codegen::cranelift_sffi::rt_cranelift_get_function_ptr as *const () as usize
        }
        "rt_cranelift_call_function_ptr" => {
            crate::codegen::cranelift_sffi::rt_cranelift_call_function_ptr as *const () as usize
        }
        "rt_cranelift_emit_object" => crate::codegen::cranelift_sffi::rt_cranelift_emit_object as *const () as usize,
        "rt_cranelift_emit_object_raw" => {
            crate::codegen::cranelift_sffi::rt_cranelift_emit_object_raw as *const () as usize
        }

        _ => return None,
    };

    Some(addr)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_array_free_runtime_symbol() {
        assert!(resolve_runtime_symbol("rt_array_free").unwrap_or(0) != 0);
    }

    /// Every `.spl` extern with a definition in this table (the "runtime
    /// definition" oracle) must pass the seed JIT's import check without
    /// `dlsym`. Otherwise a seed linked without `--export-dynamic` routes every
    /// call to it through the interpreter bridge (`hybrid-interp-splice`). A
    /// MIR-emitted name with no declaration instead drops the whole module,
    /// which is what happened with `rt_array_is_byte_packed`.
    #[test]
    fn declared_externs_with_a_runtime_definition_resolve_for_the_jit_without_dlsym() {
        fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
                let path = entry.path();
                if path.is_dir() {
                    walk(&path, out);
                } else if path.extension().is_some_and(|ext| ext == "spl") {
                    out.push(path);
                }
            }
        }
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(3)
            .expect("repo root")
            .to_path_buf();
        let mut files = Vec::new();
        for sub in ["src/lib", "src/app", "src/compiler"] {
            walk(&root.join(sub), &mut files);
        }
        assert!(
            files.len() > 100,
            "expected a populated .spl tree, found {}",
            files.len()
        );
        let mut declared = std::collections::BTreeSet::new();
        for file in files {
            for line in std::fs::read_to_string(&file).unwrap_or_default().lines() {
                if line.trim_start().starts_with('#') {
                    continue;
                }
                if let Some(idx) = line.find("extern fn ") {
                    let name: String = line[idx + "extern fn ".len()..]
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect();
                    declared.insert(name);
                }
            }
        }
        let backed: Vec<&String> = declared
            .iter()
            .filter(|name| resolve_runtime_symbol(name).is_some())
            .collect();
        assert!(
            backed.len() > 100,
            "oracle intersection unexpectedly small: {}",
            backed.len()
        );
        let provider = simple_native_loader::default_runtime_provider();
        let missing: Vec<&String> = backed
            .into_iter()
            .filter(|name| {
                !crate::codegen::jit::jit_import_resolves_without_dlsym(provider.as_ref(), name)
                    && !crate::codegen::instr::calls::is_inline_lowered_byte_accessor(name)
            })
            .collect();
        assert!(
            missing.is_empty(),
            "{} declared extern(s) with a runtime definition do not resolve for the JIT without dlsym: {missing:?}",
            missing.len()
        );
    }

    #[test]
    fn resolves_call_scoped_packed_byte_runtime_symbols() {
        for symbol in [
            "rt_cuda_module_load_data_array",
            "rt_cuda_launch_kernel_name_array",
            "rt_cuda_memcpy_htod_array",
            "rt_font_load_array",
            "rt_file_write_bytes_array",
            "rt_file_atomic_write_bytes_array",
            "rt_metal_load_library_array",
            "rt_vulkan_copy_to_buffer_array",
            "rt_vulkan_copy_from_buffer_array",
            "rt_vulkan_copy_from_buffer_regions",
            "rt_vulkan_copy_from_buffer_strided",
            "rt_vulkan_compile_spirv_array",
            "rt_vulkan_push_constants_array",
            "rt_vulkan_present_buffer_regions",
            "spl_fonts_call_init_blob",
            "spl_fonts_call_init_path",
            "spl_fonts_call_layout_text",
            "spl_wffi_call_i64_into_bytes",
            "spl_wffi_call_i32_i64_u32_u32_f64_bits",
            "spl_wffi_call_i64_with_bytes",
            "spl_wffi_call_i64_with_bytes_checked",
            "spl_wffi_call_i64_checked",
            "spl_wffi_try_call_i64_out",
            "spl_wffi_call_bool0_checked",
            "spl_wffi_call_bool1_checked",
            "spl_wffi_call_f64_checked",
            "spl_dlopen_checked",
            "spl_backend_plugin_run_v1",
            "spl_backend_plugin_describe_v1",
            "spl_dlsym_checked",
            "spl_dlsym_process_checked",
            "spl_dynlib_snapshot_linux",
        ] {
            assert!(resolve_runtime_symbol(symbol).unwrap_or(0) != 0, "{symbol}");
        }
    }

    #[test]
    fn resolves_security_sandbox_capability_runtime_symbols() {
        for symbol in [
            "rt_security_last_sandbox_backend_id",
            "rt_security_last_sandbox_capability_handles",
            "rt_security_sandbox_capability_allowed",
            "rt_security_last_sandbox_capability_allowed",
            "rt_security_sandbox_capability_denials",
            "rt_security_host_import_allowed",
            "rt_security_last_host_import_allowed",
            "rt_security_host_import_denials",
        ] {
            assert!(resolve_runtime_symbol(symbol).unwrap_or(0) != 0, "{symbol}");
        }
    }

    #[test]
    fn resolves_runtime_pool_symbols() {
        for symbol in [
            "rt_pool_submit",
            "rt_pool_join",
            "rt_pool_is_done",
            "rt_pool_set_parallelism",
            "rt_pool_get_parallelism",
            "rt_pool_uses_global_fifo_queue",
            "rt_pool_uses_work_stealing",
            "rt_pool_safepoint",
            "rt_pool_submitted_count",
            "rt_pool_completed_count",
            "rt_pool_pending_count",
            "rt_pool_busy_count",
            "rt_pool_blocked_count",
            "rt_pool_state_create_v1",
            "rt_pool_state_try_submit_i64_v1",
            "rt_pool_task_status_i64_v1",
            "rt_pool_task_join_i64_v1",
            "rt_pool_task_release_i64_v1",
            "rt_pool_state_close_v1",
            "rt_pool_state_join_idle_v1",
            "rt_pool_state_outstanding_v1",
            "rt_pool_state_pending_v1",
            "rt_pool_state_running_v1",
            "rt_pool_state_completed_v1",
            "rt_pool_state_destroy_v1",
        ] {
            assert!(resolve_runtime_symbol(symbol).unwrap_or(0) != 0, "{symbol}");
        }
    }

    #[test]
    fn resolves_cranelift_emit_object_raw() {
        assert!(resolve_runtime_symbol("rt_cranelift_emit_object_raw").unwrap_or(0) != 0);
    }

    #[test]
    fn resolves_wave2c10_runtime_symbols() {
        for symbol in [
            "rt_byte_array_from_hex",
            "rt_array_from_hex_bytes",
            "rt_thread_error",
            "rt_thread_error_limited",
            "rt_get_host_target_code",
        ] {
            assert!(resolve_runtime_symbol(symbol).unwrap_or(0) != 0, "{symbol}");
        }
    }
}
