use std::path::PathBuf;

use super::memory::ExecutableMemory;
use super::smf::*;
use simple_common::DynModule;

/// A loaded Simple module
pub struct LoadedModule {
    pub path: PathBuf,
    pub header: SmfHeader,
    pub code_mem: ExecutableMemory,
    pub data_mem: Option<ExecutableMemory>,
    pub got_mem: Option<ExecutableMemory>,
    pub symbols: SymbolTable,
    pub version: u32,
    /// Base runtime address of each 1-based SMF section (index 0 unused),
    /// populated by the loader when sections are mapped so data symbols such as
    /// vtables can be resolved alongside code symbols.
    pub section_bases: Vec<usize>,
    /// Raw payload of the `.interp_snapshot` section (`SectionType::InterpSnapshot`),
    /// when the SMF carries one: the entry source its interpreter-routed
    /// functions must be re-seeded from before `main` runs. `None` for an SMF
    /// whose every function compiled natively.
    pub interp_snapshot: Option<Vec<u8>>,
}

impl LoadedModule {
    /// Get function pointer by name
    pub fn get_function<F>(&self, name: &str) -> Option<F> {
        let sym = self.symbols.lookup(name)?;

        if sym.sym_type != SymbolType::Function {
            return None;
        }

        Some(unsafe { self.code_mem.get_fn(sym.value as usize) })
    }

    /// Resolve the runtime address of any defined local/global symbol in this
    /// module (code or data, e.g. a compiled struct vtable).
    pub fn get_symbol_addr(&self, name: &str) -> Option<usize> {
        let sym = self.symbols.lookup(name)?;
        let section_base = self.section_bases.get(sym.section_index() as usize).copied().unwrap_or(0);
        if section_base == 0 {
            return None;
        }
        let offset = usize::try_from(sym.value).ok()?;
        section_base.checked_add(offset)
    }

    /// Get entry point (for executables)
    pub fn entry_point<F>(&self) -> Option<F> {
        if !self.header.is_executable() {
            return None;
        }

        let entry_offset = if self.header.entry_point != 0 {
            Some(self.header.entry_point as usize)
        } else {
            ["_spl_main", "spl_main", "_main", "main"]
                .iter()
                .find_map(|name| self.symbols.lookup(name).map(|sym| sym.value as usize))
        }?;

        Some(unsafe { self.code_mem.get_fn(entry_offset) })
    }

    /// Check if module supports hot reload
    pub fn is_reloadable(&self) -> bool {
        self.header.is_reloadable()
    }

    /// Get module source hash (for rebuild detection)
    pub fn source_hash(&self) -> u64 {
        self.header.source_hash
    }

    /// List all exported symbols
    pub fn exports(&self) -> Vec<(&str, SymbolType)> {
        self.symbols
            .exports()
            .map(|s| (self.symbols.symbol_name(s), s.sym_type))
            .collect()
    }
}

impl DynModule for LoadedModule {
    fn get_fn<F: Copy>(&self, name: &str) -> Option<F> {
        self.get_function(name)
    }

    fn entry_fn<F: Copy>(&self) -> Option<F> {
        self.entry_point()
    }
}
