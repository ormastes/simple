use std::fs::File;
use std::io::{Cursor, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::collections::HashMap;

use thiserror::Error;
use tracing::{debug, error, instrument, trace, warn};

use simple_common::smf::apply_relocations_with_symbol_resolver;
use simple_common::target::TargetArch;
use simple_common::DynLoader;

use super::memory::*;
use super::module::LoadedModule;
use super::smf::*;

pub struct ModuleLoader {
    allocator: PlatformAllocator,
}

impl Default for ModuleLoader {
    fn default() -> Self {
        Self::new()
    }
}

impl ModuleLoader {
    pub fn new() -> Self {
        Self {
            allocator: PlatformAllocator::new(),
        }
    }

    /// Load an SMF module from file
    #[instrument(skip(self), fields(path = %path.display()))]
    pub fn load(&self, path: &Path) -> Result<LoadedModule, LoadError> {
        debug!("Loading SMF module from file");
        self.load_with_resolver(path, |_name| None)
    }

    /// Load an SMF module from file using a custom import resolver.
    /// The resolver is called for every non-local symbol reference during relocation.
    #[instrument(skip(self, resolver), fields(path = %path.display()))]
    pub fn load_with_resolver<F>(&self, path: &Path, resolver: F) -> Result<LoadedModule, LoadError>
    where
        F: Fn(&str) -> Option<usize>,
    {
        debug!("Opening file for SMF loading");
        let mut file = File::open(path).map_err(|e| {
            error!(error = %e, "Failed to open SMF file");
            LoadError::Io(e)
        })?;
        trace!("File opened successfully, delegating to reader");
        self.load_from_reader(&mut file, Some(path.to_path_buf()), resolver)
    }

    /// Load an SMF module from a memory buffer
    #[instrument(skip(self, bytes), fields(size = bytes.len()))]
    pub fn load_from_memory(&self, bytes: &[u8]) -> Result<LoadedModule, LoadError> {
        debug!("Loading SMF module from memory buffer");
        self.load_from_memory_with_resolver(bytes, |_name| None)
    }

    /// Load an SMF module from a memory buffer using a custom import resolver.
    #[instrument(skip(self, bytes, resolver), fields(size = bytes.len()))]
    pub fn load_from_memory_with_resolver<F>(&self, bytes: &[u8], resolver: F) -> Result<LoadedModule, LoadError>
    where
        F: Fn(&str) -> Option<usize>,
    {
        debug!("Loading SMF from memory with custom resolver");
        let mut cursor = Cursor::new(bytes);
        self.load_from_reader(&mut cursor, None, resolver)
    }

    /// Internal: Load from any Read+Seek source
    #[instrument(skip(self, reader, resolver), fields(path = ?path))]
    fn load_from_reader<R, F>(
        &self,
        reader: &mut R,
        path: Option<PathBuf>,
        resolver: F,
    ) -> Result<LoadedModule, LoadError>
    where
        R: Read + Seek,
        F: Fn(&str) -> Option<usize>,
    {
        let combined_resolver = |name: &str| resolve_builtin_runtime_symbol(name).or_else(|| resolver(name));

        // ⭐ v1.1: Read header from trailer (EOF-128) with v1.0 fallback
        debug!("Reading SMF header (trying v1.1 trailer, fallback to v1.0)");
        let header = SmfHeader::read_trailer(reader).map_err(|e| {
            error!(error = %e, "Failed to read SMF header");
            e
        })?;
        trace!(
            version = format!("{}.{}", header.version_major, header.version_minor),
            section_count = header.section_count,
            symbol_count = header.symbol_count,
            has_stub = header.has_stub(),
            compression = header.compression,
            "Header read successfully"
        );

        let refuse = |reason: String| {
            let file = path.as_deref().map_or("SMF in memory".to_string(), |p| p.display().to_string());
            LoadError::InvalidFormat(format!("{file}: {reason}"))
        };
        self.validate_header(&header, &refuse).map_err(|e| {
            error!(error = %e, "Header validation failed");
            e
        })?;

        // ⭐ v1.1: Calculate base offset (accounts for executable stub)
        let base_offset = if header.has_stub() {
            debug!(
                stub_size = header.stub_size,
                smf_data_offset = header.smf_data_offset,
                "File has executable stub, adjusting offsets"
            );
            header.smf_data_offset as u64
        } else {
            0
        };

        // Read sections (adjust offset by base_offset for v1.1 stub support)
        let section_table_offset = base_offset + header.section_table_offset;
        debug!(
            offset = section_table_offset,
            base_offset = base_offset,
            count = header.section_count,
            "Reading section table"
        );
        reader.seek(SeekFrom::Start(section_table_offset)).map_err(|e| {
            error!(offset = section_table_offset, error = %e, "Failed to seek to section table");
            LoadError::Io(e)
        })?;
        let sections = self.read_sections(reader, &header, &refuse)?;
        trace!(sections = sections.len(), "Section table read successfully");

        // Calculate total memory needed
        let (code_size, data_size) = self.calculate_sizes(&sections);
        debug!(code_size, data_size, "Calculated memory sizes");

        if code_size == 0 {
            warn!("Module has no code section - this may be invalid");
        }

        // Allocate memory
        debug!(size = code_size, "Allocating code memory");
        let code_mem = self.allocator.allocate(code_size, 4096).map_err(|e| {
            error!(size = code_size, error = %e, "Failed to allocate code memory");
            e
        })?;

        let data_mem = if data_size > 0 {
            debug!(size = data_size, "Allocating data memory");
            Some(self.allocator.allocate(data_size, 4096).map_err(|e| {
                error!(size = data_size, error = %e, "Failed to allocate data memory");
                e
            })?)
        } else {
            trace!("No data section needed");
            None
        };

        // Load sections with bounds checking
        let mut code_offset = 0usize;
        let mut data_offset = 0usize;
        let mut interp_snapshot: Option<Vec<u8>> = None;
        let mut section_bases = vec![0usize; sections.len() + 1];

        for (idx, section) in sections.iter().enumerate() {
            trace!(
                section_idx = idx,
                section_type = ?section.section_type,
                offset = section.offset,
                size = section.size,
                virtual_size = section.virtual_size,
                "Processing section"
            );

            match section.section_type {
                SectionType::Code => {
                    // Bounds check: ensure we won't overflow the code buffer
                    let section_size = section.size as usize;
                    let virtual_size = section.virtual_size as usize;
                    let end_offset = code_offset.checked_add(virtual_size).ok_or_else(|| {
                        error!(code_offset, virtual_size, "Code offset overflow");
                        LoadError::InvalidFormat("Code section offset overflow".to_string())
                    })?;

                    if end_offset > code_size {
                        error!(
                            end_offset,
                            code_size,
                            section_idx = idx,
                            "Code section exceeds allocated memory"
                        );
                        return Err(LoadError::InvalidFormat(format!(
                            "Code section {} at offset {} with size {} exceeds allocated code memory {}",
                            idx, code_offset, virtual_size, code_size
                        )));
                    }
                    section_bases[idx + 1] = code_mem.as_ptr() as usize + code_offset;

                    // ⭐ v1.1: Adjust section offset by base_offset (for stub support)
                    let actual_offset = base_offset + section.offset;
                    reader.seek(SeekFrom::Start(actual_offset)).map_err(|e| {
                        error!(offset = actual_offset, error = %e, "Failed to seek to code section");
                        LoadError::Io(e)
                    })?;

                    let slice =
                        unsafe { std::slice::from_raw_parts_mut(code_mem.as_mut_ptr().add(code_offset), section_size) };
                    reader.read_exact(slice).map_err(|e| {
                        error!(section_idx = idx, size = section_size, error = %e, "Failed to read code section");
                        LoadError::Io(e)
                    })?;

                    // Zero any padding up to virtual size
                    if virtual_size > section_size {
                        let extra = virtual_size - section_size;
                        trace!(extra, "Zeroing code section padding");
                        let pad_slice = unsafe {
                            std::slice::from_raw_parts_mut(code_mem.as_mut_ptr().add(code_offset + section_size), extra)
                        };
                        pad_slice.fill(0);
                    }

                    code_offset = end_offset;
                }

                SectionType::Data | SectionType::RoData => {
                    if let Some(ref data_mem) = data_mem {
                        let section_size = section.size as usize;
                        let virtual_size = section.virtual_size as usize;
                        let end_offset = data_offset.checked_add(virtual_size).ok_or_else(|| {
                            error!(data_offset, virtual_size, "Data offset overflow");
                            LoadError::InvalidFormat("Data section offset overflow".to_string())
                        })?;

                        if end_offset > data_size {
                            error!(
                                end_offset,
                                data_size,
                                section_idx = idx,
                                "Data section exceeds allocated memory"
                            );
                            return Err(LoadError::InvalidFormat(format!(
                                "Data section {} at offset {} with size {} exceeds allocated data memory {}",
                                idx, data_offset, virtual_size, data_size
                            )));
                        }
                        section_bases[idx + 1] = data_mem.as_ptr() as usize + data_offset;

                        // ⭐ v1.1: Adjust section offset by base_offset (for stub support)
                        let actual_offset = base_offset + section.offset;
                        reader.seek(SeekFrom::Start(actual_offset)).map_err(|e| {
                            error!(offset = actual_offset, error = %e, "Failed to seek to data section");
                            LoadError::Io(e)
                        })?;

                        let slice = unsafe {
                            std::slice::from_raw_parts_mut(data_mem.as_mut_ptr().add(data_offset), section_size)
                        };
                        reader.read_exact(slice).map_err(|e| {
                            error!(section_idx = idx, size = section_size, error = %e, "Failed to read data section");
                            LoadError::Io(e)
                        })?;

                        if virtual_size > section_size {
                            let extra = virtual_size - section_size;
                            trace!(extra, "Zeroing data section padding");
                            let pad_slice = unsafe {
                                std::slice::from_raw_parts_mut(
                                    data_mem.as_mut_ptr().add(data_offset + section_size),
                                    extra,
                                )
                            };
                            pad_slice.fill(0);
                        }

                        data_offset = end_offset;
                    }
                }

                SectionType::Bss => {
                    if let Some(ref data_mem) = data_mem {
                        let virtual_size = section.virtual_size as usize;
                        let end_offset = data_offset.checked_add(virtual_size).ok_or_else(|| {
                            error!(data_offset, virtual_size, "BSS offset overflow");
                            LoadError::InvalidFormat("BSS section offset overflow".to_string())
                        })?;

                        if end_offset > data_size {
                            error!(
                                end_offset,
                                data_size,
                                section_idx = idx,
                                "BSS section exceeds allocated memory"
                            );
                            return Err(LoadError::InvalidFormat(format!(
                                "BSS section {} at offset {} with size {} exceeds allocated data memory {}",
                                idx, data_offset, virtual_size, data_size
                            )));
                        }
                        section_bases[idx + 1] = data_mem.as_ptr() as usize + data_offset;

                        trace!(size = virtual_size, "Zeroing BSS section");
                        let slice = unsafe {
                            std::slice::from_raw_parts_mut(data_mem.as_mut_ptr().add(data_offset), virtual_size)
                        };
                        slice.fill(0);
                        data_offset = end_offset;
                    }
                }

                // Interpreter fallback snapshot: not mapped, handed to the
                // driver verbatim so it can re-seed the interpreter before the
                // module's `rt_interp_call`-routed functions are reached.
                SectionType::InterpSnapshot => {
                    let actual_offset = base_offset + section.offset;
                    reader.seek(SeekFrom::Start(actual_offset)).map_err(|e| {
                        error!(offset = actual_offset, error = %e, "Failed to seek to interp snapshot section");
                        LoadError::Io(e)
                    })?;
                    let mut payload = vec![0u8; section.size as usize];
                    reader.read_exact(&mut payload).map_err(|e| {
                        error!(section_idx = idx, size = section.size, error = %e, "Failed to read interp snapshot");
                        LoadError::Io(e)
                    })?;
                    interp_snapshot = Some(payload);
                }

                _ => {
                    trace!(section_type = ?section.section_type, "Skipping unknown section type");
                }
            }
        }

        // Read symbol table
        debug!(
            offset = header.symbol_table_offset,
            count = header.symbol_count,
            "Reading symbol table"
        );
        let symbols = self.read_symbols(reader, &header).map_err(|e| {
            error!(error = %e, "Failed to read symbol table");
            e
        })?;
        trace!(symbols = symbols.symbols.len(), "Symbol table read successfully");

        // Read relocations
        debug!("Reading relocations");
        let relocs = self.read_relocations(reader, &sections, &refuse).map_err(|e| {
            error!(error = %e, "Failed to read relocations");
            e
        })?;
        trace!(relocations = relocs.len(), "Relocations read successfully");

        let got_slot_count = relocs
            .iter()
            .filter(|r| {
                matches!(
                    r.reloc_type,
                    RelocationType::GotPcRel
                        | RelocationType::Arm64GotLoadPage21
                        | RelocationType::Arm64GotLoadPageOff12
                )
            })
            .map(|r| r.symbol_index)
            .collect::<std::collections::BTreeSet<_>>()
            .len();

        let got_mem = if got_slot_count > 0 {
            let got_size = (got_slot_count * 8).max(4096);
            debug!(got_slot_count, got_size, "Allocating GOT memory");
            Some(self.allocator.allocate(got_size, 4096).map_err(|e| {
                error!(got_slot_count, got_size, error = %e, "Failed to allocate GOT memory");
                e
            })?)
        } else {
            None
        };

        // Apply relocations
        debug!(count = relocs.len(), "Applying relocations");
        let code_slice = unsafe { std::slice::from_raw_parts_mut(code_mem.as_mut_ptr(), code_size) };
        let mut got_offsets: HashMap<u32, usize> = HashMap::new();
        let mut next_got_offset = 0usize;
        let mut got_slot_resolver = |symbol_index: u32, sym_addr: usize| -> Result<usize, String> {
            let mem = got_mem
                .as_ref()
                .ok_or_else(|| "GOT slot requested without allocated GOT memory".to_string())?;
            if let Some(&addr) = got_offsets.get(&symbol_index) {
                return Ok(addr);
            }
            let slot_offset = next_got_offset;
            let end = slot_offset
                .checked_add(8)
                .ok_or_else(|| "GOT slot offset overflow".to_string())?;
            if end > mem.size() {
                return Err(format!("GOT memory exhausted: need {}, have {}", end, mem.size()));
            }
            unsafe {
                std::ptr::write_unaligned(mem.as_mut_ptr().add(slot_offset) as *mut u64, sym_addr as u64);
            }
            let addr = mem.as_ptr() as usize + slot_offset;
            got_offsets.insert(symbol_index, addr);
            next_got_offset = end;
            Ok(addr)
        };

        let local_symbol_resolver = |sym: &SmfSymbol| -> Option<usize> {
            let section_index = sym.section_index() as usize;
            let section_base = section_bases.get(section_index).copied().unwrap_or(0);
            if section_base == 0 {
                None
            } else {
                Some(section_base.wrapping_add(sym.value as usize))
            }
        };

        apply_relocations_with_symbol_resolver(
            code_slice,
            &relocs,
            &symbols,
            code_mem.as_ptr() as usize,
            &combined_resolver,
            &mut got_slot_resolver,
            &local_symbol_resolver,
        )
        .map_err(|e| {
            error!(error = %e, "Failed to apply relocations");
            LoadError::RelocationFailed(e)
        })?;
        trace!("Relocations applied successfully");

        // Set memory protection
        debug!("Setting memory protection for code section (READ_EXECUTE)");
        self.allocator
            .protect(&code_mem, Protection::READ_EXECUTE)
            .map_err(|e| {
                error!(error = %e, "Failed to set code memory protection");
                e
            })?;

        if let Some(ref data_mem) = data_mem {
            debug!("Setting memory protection for data section (READ_WRITE)");
            self.allocator.protect(data_mem, Protection::READ_WRITE).map_err(|e| {
                error!(error = %e, "Failed to set data memory protection");
                e
            })?;
        }

        let module_path = path.unwrap_or_else(|| PathBuf::from("<memory>"));
        debug!(path = ?module_path, "Module loaded successfully");

        Ok(LoadedModule {
            path: module_path,
            header,
            code_mem,
            data_mem,
            got_mem,
            symbols,
            version: 1,
            section_bases,
            interp_snapshot,
        })
    }

    #[instrument(skip_all)]
    fn validate_header(&self, header: &SmfHeader, refuse: &dyn Fn(String) -> LoadError) -> Result<(), LoadError> {
        trace!(
            platform = header.platform,
            arch = header.arch,
            "Validating header compatibility"
        );

        // Check platform compatibility
        #[cfg(target_os = "linux")]
        if header.platform != Platform::Any as u8 && header.platform != Platform::Linux as u8 {
            error!(
                expected = Platform::Linux as u8,
                got = header.platform,
                "Platform mismatch"
            );
            return Err(LoadError::IncompatiblePlatform);
        }

        #[cfg(target_os = "windows")]
        if header.platform != Platform::Any as u8 && header.platform != Platform::Windows as u8 {
            error!(
                expected = Platform::Windows as u8,
                got = header.platform,
                "Platform mismatch"
            );
            return Err(LoadError::IncompatiblePlatform);
        }

        // Check architecture
        let expected = Arch::from_target_arch(TargetArch::host());
        match Arch::from_u8(header.arch) {
            None => return Err(refuse(format!("unknown machine {}", header.arch))),
            Some(arch) if arch != expected => {
                error!(?expected, got = ?arch, "Architecture mismatch");
                return Err(LoadError::IncompatibleArch);
            }
            Some(_) => {}
        }

        trace!("Header validation passed");
        Ok(())
    }

    #[instrument(skip_all)]
    fn read_sections<R: Read>(
        &self,
        reader: &mut R,
        header: &SmfHeader,
        refuse: &dyn Fn(String) -> LoadError,
    ) -> Result<Vec<SmfSection>, LoadError> {
        let count = header.section_count;
        trace!(count, "Reading section table entries");
        let mut sections = Vec::with_capacity(count as usize);

        for i in 0..count {
            let mut buf = [0u8; std::mem::size_of::<SmfSection>()];
            reader.read_exact(&mut buf).map_err(|e| {
                error!(section_idx = i, error = %e, "Failed to read section entry");
                LoadError::Io(e)
            })?;
            let section = SmfSection::decode(
                &buf,
                i,
                count,
                header.section_table_offset,
                header.symbol_table_offset,
            )
            .map_err(refuse)?;
            trace!(
                section_idx = i,
                section_type = ?section.section_type,
                offset = section.offset,
                size = section.size,
                "Read section entry"
            );
            sections.push(section);
        }

        trace!(count = sections.len(), "Section table read complete");
        Ok(sections)
    }

    fn calculate_sizes(&self, sections: &[SmfSection]) -> (usize, usize) {
        let mut code_size = 0usize;
        let mut data_size = 0usize;

        for section in sections {
            match section.section_type {
                SectionType::Code => {
                    code_size += section.virtual_size as usize;
                }
                SectionType::Data | SectionType::RoData | SectionType::Bss => {
                    data_size += section.virtual_size as usize;
                }
                _ => {}
            }
        }

        // Align to page size
        let page_size = 4096;
        let aligned_code_size = (code_size + page_size - 1) & !(page_size - 1);
        let aligned_data_size = (data_size + page_size - 1) & !(page_size - 1);

        trace!(
            raw_code = code_size,
            aligned_code = aligned_code_size,
            raw_data = data_size,
            aligned_data = aligned_data_size,
            "Calculated section sizes"
        );

        (aligned_code_size, aligned_data_size)
    }

    #[instrument(skip(self, reader, header))]
    fn read_symbols<R: Read + Seek>(&self, reader: &mut R, header: &SmfHeader) -> Result<SymbolTable, LoadError> {
        trace!(
            offset = header.symbol_table_offset,
            count = header.symbol_count,
            "Seeking to symbol table"
        );
        reader.seek(SeekFrom::Start(header.symbol_table_offset)).map_err(|e| {
            error!(offset = header.symbol_table_offset, error = %e, "Failed to seek to symbol table");
            LoadError::Io(e)
        })?;

        let mut symbols = Vec::with_capacity(header.symbol_count as usize);
        for i in 0..header.symbol_count {
            let mut buf = [0u8; std::mem::size_of::<SmfSymbol>()];
            reader.read_exact(&mut buf).map_err(|e| {
                error!(symbol_idx = i, error = %e, "Failed to read symbol entry");
                LoadError::Io(e)
            })?;
            let sym: SmfSymbol = unsafe { std::ptr::read(buf.as_ptr() as *const SmfSymbol) };
            trace!(
                symbol_idx = i,
                name_offset = sym.name_offset,
                sym_type = ?sym.sym_type,
                value = sym.value,
                "Read symbol entry"
            );
            symbols.push(sym);
        }

        // Read string table (follows symbols)
        trace!("Reading string table");
        let mut string_table = Vec::new();
        reader.read_to_end(&mut string_table).map_err(|e| {
            error!(error = %e, "Failed to read string table");
            LoadError::Io(e)
        })?;
        trace!(string_table_size = string_table.len(), "String table read complete");

        Ok(SymbolTable::new(symbols, string_table))
    }

    #[instrument(skip_all)]
    fn read_relocations<R: Read + Seek>(
        &self,
        reader: &mut R,
        sections: &[SmfSection],
        refuse: &dyn Fn(String) -> LoadError,
    ) -> Result<Vec<SmfRelocation>, LoadError> {
        let mut relocs = Vec::new();

        for (section_idx, section) in sections.iter().enumerate() {
            if section.section_type == SectionType::Reloc {
                trace!(
                    section_idx,
                    offset = section.offset,
                    size = section.size,
                    "Found relocation section"
                );
                reader.seek(SeekFrom::Start(section.offset)).map_err(|e| {
                    error!(
                        section_idx,
                        offset = section.offset,
                        error = %e,
                        "Failed to seek to relocation section"
                    );
                    LoadError::Io(e)
                })?;

                let entry_size = std::mem::size_of::<SmfRelocation>();
                if section.size as usize % entry_size != 0 {
                    return Err(refuse(format!(
                        "relocation section {section_idx} has {} bytes, no multiple of {entry_size}",
                        section.size
                    )));
                }
                let count = section.size as usize / entry_size;
                trace!(count, "Reading relocation entries");

                for i in 0..count {
                    let mut buf = [0u8; std::mem::size_of::<SmfRelocation>()];
                    reader.read_exact(&mut buf).map_err(|e| {
                        error!(reloc_idx = i, error = %e, "Failed to read relocation entry");
                        LoadError::Io(e)
                    })?;
                    let reloc = SmfRelocation::decode(&buf, i).map_err(refuse)?;
                    trace!(
                        reloc_idx = i,
                        offset = reloc.offset,
                        symbol_index = reloc.symbol_index,
                        reloc_type = ?reloc.reloc_type,
                        "Read relocation entry"
                    );
                    relocs.push(reloc);
                }
            }
        }

        trace!(total_relocations = relocs.len(), "Finished reading relocations");
        Ok(relocs)
    }
}

fn resolve_builtin_runtime_symbol(name: &str) -> Option<usize> {
    let normalized = name.strip_prefix('_').unwrap_or(name);
    match normalized {
        "rt_decision_probe" => Some(crate::value::rt_decision_probe as *const () as usize),
        "rt_condition_probe" => Some(crate::value::rt_condition_probe as *const () as usize),
        "rt_path_probe" => Some(crate::value::rt_path_probe as *const () as usize),
        "rt_coverage_decision_probe" => Some(crate::coverage::rt_coverage_decision_probe as *const () as usize),
        "rt_coverage_condition_probe" => Some(crate::coverage::rt_coverage_condition_probe as *const () as usize),
        "rt_coverage_path_probe" => Some(crate::coverage::rt_coverage_path_probe as *const () as usize),
        "rt_coverage_path_finalize" => Some(crate::coverage::rt_coverage_path_finalize as *const () as usize),
        _ => {
            let aliased = match normalized {
                "rt_file_delete" => "rt_file_remove",
                "rt_file_read_text" => "rt_file_read_text_rv",
                other => other,
            };
            simple_runtime_abi::lookup_registered_static_runtime_symbol(aliased)
                .or_else(|| simple_runtime_abi::lookup_registered_static_runtime_symbol(normalized))
                .map(|ptr| ptr as usize)
                // Fallback: runtime externs (e.g. rt_io_tcp_socket_create) that are
                // defined in runtime_native.c are NOT in the static RUNTIME_SYMBOL_ENTRIES
                // table (build.rs only scans .rs + 4 LINKED_C_SOURCES). But `bin/simple run
                // x.smf` runs INSIDE the host process, which links `native_all` and therefore
                // exports every rt_* symbol. Resolve any missing rt_* extern from the current
                // process image. Gated on the `rt_` prefix so we never mis-resolve arbitrary
                // names (user functions are handled by a separate resolver, not this path).
                .or_else(|| {
                    if normalized.starts_with("rt_") {
                        resolve_process_runtime_symbol(normalized)
                    } else {
                        None
                    }
                })
        }
    }
}

/// dlsym a runtime symbol from the current process image. Used as a last-resort
/// fallback for rt_* externs that exist in the host binary (via `native_all`) but
/// are absent from the statically-generated RUNTIME_SYMBOL_ENTRIES table.
fn resolve_process_runtime_symbol(name: &str) -> Option<usize> {
    use std::sync::OnceLock;

    #[cfg(unix)]
    {
        // Handle to the current process image (NULL => global symbol table).
        // Cached: dlopen(NULL) is cheap but the handle is process-wide and stable.
        static PROCESS_HANDLE: OnceLock<usize> = OnceLock::new();
        let handle = *PROCESS_HANDLE.get_or_init(|| {
            let h = unsafe { libc::dlopen(std::ptr::null(), libc::RTLD_NOW | libc::RTLD_GLOBAL) };
            h as usize
        });
        if handle == 0 {
            return None;
        }
        let c_name = std::ffi::CString::new(name).ok()?;
        let sym = unsafe { libc::dlsym(handle as *mut libc::c_void, c_name.as_ptr()) };
        if sym.is_null() {
            None
        } else {
            Some(sym as usize)
        }
    }

    #[cfg(windows)]
    {
        use windows_sys::Win32::System::LibraryLoader::{GetModuleHandleW, GetProcAddress};
        static PROCESS_HANDLE: OnceLock<usize> = OnceLock::new();
        let handle = *PROCESS_HANDLE.get_or_init(|| {
            let h = unsafe { GetModuleHandleW(std::ptr::null()) };
            h as usize
        });
        if handle == 0 {
            return None;
        }
        let c_name = std::ffi::CString::new(name).ok()?;
        let sym = unsafe { GetProcAddress(handle as _, c_name.as_ptr() as *const u8) };
        sym.map(|f| f as *const () as usize)
    }

    #[cfg(not(any(unix, windows)))]
    {
        let _ = name;
        None
    }
}

impl DynLoader for ModuleLoader {
    type Module = LoadedModule;
    type Error = LoadError;

    fn load(&self, path: &Path) -> Result<Self::Module, Self::Error> {
        self.load_with_resolver(path, |_name| None)
    }

    fn load_with_resolver<F>(&self, path: &Path, resolver: F) -> Result<Self::Module, Self::Error>
    where
        F: Fn(&str) -> Option<usize>,
    {
        ModuleLoader::load_with_resolver(self, path, resolver)
    }
}

#[derive(Debug, Error)]
pub enum LoadError {
    #[error("io error: {0}")]
    Io(#[from] std::io::Error),
    #[error("invalid format: {0}")]
    InvalidFormat(String),
    #[error("incompatible platform")]
    IncompatiblePlatform,
    #[error("incompatible architecture")]
    IncompatibleArch,
    #[error("undefined symbol: {0}")]
    UndefinedSymbol(String),
    #[error("relocation failed: {0}")]
    RelocationFailed(String),
}

impl From<String> for LoadError {
    fn from(e: String) -> Self {
        LoadError::RelocationFailed(e)
    }
}
