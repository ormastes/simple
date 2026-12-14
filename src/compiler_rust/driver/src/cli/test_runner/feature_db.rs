//! Feature database update utilities.
//!
//! Handles updating the feature database from test results.

use std::path::{Path, PathBuf};

use super::types::{TestFileResult, DebugLevel, debug_log};

/// Update feature database from test results
pub fn update_feature_database(test_files: &[PathBuf], results: &mut [TestFileResult], total_failed: &mut usize) {
    debug_log!(DebugLevel::Basic, "FeatureDB", "Updating feature database");

    // A test sweep observes spec support/results; it cannot authorize a
    // workflow lifecycle transition or invalidate a feature without a spec.
    // Keep its generated evidence out of the canonical tracking database.
    let spipe_files: Vec<PathBuf> = test_files
        .iter()
        .filter(|path| {
            path.file_name()
                .and_then(|n| n.to_str())
                .map(|n| n.ends_with("_spec.spl"))
                .unwrap_or(false)
        })
        .cloned()
        .collect();

    debug_log!(
        DebugLevel::Detailed,
        "FeatureDB",
        "  Found {} SPipe files",
        spipe_files.len()
    );

    let failed_specs: Vec<PathBuf> = results
        .iter()
        .filter(|result| result.failed > 0 || result.error.is_some())
        .map(|result| result.path.clone())
        .collect();

    debug_log!(
        DebugLevel::Detailed,
        "FeatureDB",
        "  {} failed specs to mark",
        failed_specs.len()
    );

    if let Err(e) = crate::feature_db::update_feature_db_from_spipe(Path::new("."), &spipe_files, &failed_specs) {
        debug_log!(
            DebugLevel::Basic,
            "FeatureDB",
            "  WARNING: Feature DB update failed (non-fatal): {}",
            e
        );
        // Don't treat feature database update failures as test failures
        // This allows tests to pass even if feature DB update has issues
    } else {
        debug_log!(
            DebugLevel::Basic,
            "FeatureDB",
            "  Successfully updated feature database"
        );
    }
}
