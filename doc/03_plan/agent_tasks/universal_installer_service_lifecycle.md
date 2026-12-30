# Agent Tasks — Universal Installer, Service Lifecycle & Deferred Updater

- **Feature:** `universal_installer_service_lifecycle`
- **Lane:** Lane A (exclusive worktree `simple-wt-rel100-lane-a-installer`)
- **Branch:** `work/rel100-universal-installer-service-updater-20261227`
- **Sidecar Lanes:** `N/A`
- **Merge Owner:** Coordinator (Wave 2 serialized integration)
- **Final Reviewer:** Coordinator exact-head PR diff review (`0 P0 / 0 P1`)

## Task Breakdown

1. Common contracts (`src/lib/common/install/*`) — done
2. Runtime providers (`src/lib/nogc_sync_mut/install/*`) — done
3. Hardened `src/lib/nogc_sync_mut/desktop/updater.spl` — done
4. SPipe documentation suite — done
5. Unit, integration, and system specs + generated `doc/06_spec` manual — done
6. Wave 2 coordinator follow-up: unit-graph regen (`gen-lib-unit-manifests.shs`), Carbon pack check, PR creation/review/merge.
