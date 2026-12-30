# System Test Plan — Universal Installer, Service Lifecycle & Deferred Updater

- **Feature:** `universal_installer_service_lifecycle`
- **Primary Spec:** `test/03_system/app/install/feature/universal_installer_service_lifecycle_spec.spl`
- **Generated Manual:** `doc/06_spec/03_system/app/install/feature/universal_installer_service_lifecycle_spec.md`

## Coverage Matrix

| Level | Spec | Requirements |
|---|---|---|
| Unit | `test/01_unit/lib/common/install/intent_v1_spec.spl` | `REQ-UNI-INST-001` |
| Unit | `test/01_unit/lib/common/install/service_contract_v1_spec.spl` | `REQ-UNI-INST-003` |
| Unit | `test/01_unit/lib/common/install/web_deploy_contract_v1_spec.spl` | `REQ-UNI-INST-005` |
| Unit | `test/01_unit/lib/common/install/update_contract_v1_spec.spl` | `REQ-UNI-INST-007` |
| Unit | `test/01_unit/lib/nogc_sync_mut/install/provider_v1_spec.spl` | `REQ-UNI-INST-002` |
| Unit | `test/01_unit/lib/nogc_sync_mut/install/service_provider_v1_spec.spl` | `REQ-UNI-INST-004` |
| Unit | `test/01_unit/lib/nogc_sync_mut/install/web_deploy_v1_spec.spl` | `REQ-UNI-INST-006` |
| Unit | `test/01_unit/lib/nogc_sync_mut/install/update_coordinator_v1_spec.spl` | `REQ-UNI-INST-008` |
| Integration | `test/02_integration/lib/install/universal_installer_lifecycle_spec.spl` | `REQ-UNI-INST-001, 004, 006, 008` |
| System | `test/03_system/app/install/feature/universal_installer_service_lifecycle_spec.spl` | `REQ-UNI-INST-001..008` |
