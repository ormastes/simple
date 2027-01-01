//! Export handling for the Simple interpreter.
//!
//! This module handles loading modules for re-export statements
//! (e.g., `export X, Y from module`).

use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tracing::{instrument, trace, warn};

use simple_parser::ast::{ClassDef, EnumDef, ExportUseStmt, ImportTarget, UseStmt};

use crate::error::CompileError;
use crate::interpreter::module_cache::module_exports_owner;
use crate::value::{DictMap, Value};

use super::module_loader::load_and_merge_module;

type Enums = HashMap<String, Arc<EnumDef>>;

/// Load a module for re-export (export X from Y)
#[instrument(skip(export_stmt, current_file, functions, classes, enums), fields(path = ?export_stmt.path.segments))]
pub fn load_export_source(
    export_stmt: &ExportUseStmt,
    current_file: Option<&Path>,
    functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    classes: &mut HashMap<String, Arc<ClassDef>>,
    enums: &mut Enums,
) -> Result<(Arc<DictMap>, Option<Arc<str>>), CompileError> {
    trace!(path = ?export_stmt.path.segments, target = ?export_stmt.target, "Loading export source");

    // Skip if path is empty - this happens with bare exports like `export X`
    // which mark local symbols for export, not re-exports from other modules
    if export_stmt.path.segments.is_empty() {
        trace!("Skipping export with empty path (bare export)");
        return Ok((Arc::new(DictMap::new()), None));
    }

    // Build a UseStmt to load the source module. This always loads the full
    // module regardless of target (see the `requested_names`/"Keep the full
    // module" comment in `load_and_merge_module`) — callers here re-filter
    // the returned dict by `export_stmt.target` themselves. `Group` targets
    // are preserved so the loader sees the requested names (sibling-preload
    // filtering); keep every other target forced to `Glob` exactly as
    // before (`Single`/`Aliased` in particular must stay `Glob` — those
    // extract a single value rather than a `Dict`, which would break the
    // `Ok(Value::Dict(dict))` match below).
    let use_target = match &export_stmt.target {
        ImportTarget::Group(_) => export_stmt.target.clone(),
        _ => ImportTarget::Glob,
    };
    let mut use_stmt = UseStmt {
        span: export_stmt.span,
        path: export_stmt.path.clone(),
        target: use_target,
        is_type_only: false, // Runtime export loading is never type-only
        is_lazy: false,
        attributes: vec![],
    };

    loop {
        match load_and_merge_module(&use_stmt, current_file, functions, classes, enums) {
            Ok(value @ Value::Dict(_)) => {
                let owner = module_exports_owner(&value);
                let Value::Dict(dict) = value else { unreachable!() };
                return Ok((dict, owner));
            }
            Ok(_) => return Ok((Arc::new(DictMap::new()), None)),
            Err(e) if super::module_loader::is_unprovided_use_error(&e) => return Err(e),
            Err(e) if crate::interpreter::is_ambiguous_private_global_error(&e) => return Err(e),
            Err(e) if super::module_loader::is_circular_import_error(&e) => return Err(e),
            Err(e) => {
                warn!(error = %e, "Failed to load export source");
                // One private name in `export use m.{a, b, priv}` used to void
                // the whole group, so the facade silently re-exported nothing
                // from `m` (bug seed_export_use_group_private_name_drops_group_2026-12-19).
                // Drop only the refused name and keep the visible ones.
                if let (ImportTarget::Group(items), Some(refused)) =
                    (&use_stmt.target, super::module_loader::private_use_rejected_name(&e))
                {
                    let kept: Vec<ImportTarget> = items
                        .iter()
                        .filter(|item| {
                            !matches!(item, ImportTarget::Single(n) | ImportTarget::Aliased { name: n, .. } if *n == refused)
                        })
                        .cloned()
                        .collect();
                    if !kept.is_empty() && kept.len() < items.len() {
                        use_stmt.target = ImportTarget::Group(kept);
                        continue;
                    }
                }
                return Ok((Arc::new(DictMap::new()), None));
            }
        }
    }
}
