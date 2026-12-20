# System Test Plan: SimpleOS P0–P1 Wave 1 (F02, §5.1, §7, F03)

## Executable Specs
- `test/01_unit/os/services/device_registry/device_registry_spec.spl` (REQ-SOS-006)
- `test/01_unit/os/services/driver_supervisor/supervisor_grant_pool_spec.spl` (REQ-SOS-007)
- `test/01_unit/os/drivers/nvme/nvme_async_health_spec.spl` (REQ-SOS-009)
- `test/01_unit/os/services/storage/block_health_service_spec.spl` (REQ-SOS-005)
- `test/03_system/os/simpleos/feature/simpleos_p0_foundation_drivers_spec.spl` (REQ-SOS-002..009, REQ-SOS-024)

## Existing Regression Specs
- `test/01_unit/lib/common/plugin/negotiation_spec.spl`
- `test/01_unit/lib/common/app_interface/app_interface_authority_query_spec.spl`
- `test/01_unit/os/sosix/host_service_contract_spec.spl`
- `test/01_unit/lib/driver/driver_manifest_test.spl`
- `test/01_unit/lib/driver_registry_writeback_spec.spl`
- `test/01_unit/os/services/driver_supervisor/device_grant_policy_spec.spl`

## Generated Manuals
- `doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_foundation_drivers_spec.md` (via `spipe-docgen`, require `0 stubs`)
