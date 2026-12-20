# NFR Requirements: SimpleOS P0–P1 Consumer Desktop & Server

| ID | Category | Target / Constraint | Verification |
|---|---|---|---|
| NFR-SOS-001 | Layering | `src/os/kernel/**` and `src/os/drivers/**` are strictly MDSOC-only (no ECS, UI, SDN parsing, or blocking POSIX calls). | Code review & import boundary checks |
| NFR-SOS-002 | Portability | One App, One Host Interface: no `*_simpleos.spl` app forks or OS-name branches in `src/os/apps/**`. | Import/grep audit |
| NFR-SOS-003 | Safety & Isolation | Fail-closed grant issuance (valid owner, BDF, BAR <= 5, DMA > 0, IOMMU domain != 0), stale-generation rejection, zero silent remote-to-local fallback. | SSpec negative controls |
| NFR-SOS-004 | Bounded Memory | Fixed/bounded rings and logs (`MAX_REGISTRATIONS = 64`, `WATCH_RING_CAPACITY = 64`, `APP_DEDUPE_MAX_ENTRIES = 256`, `ManagedDeviceGrantBroker` capacity pools). | Unit & stress specs |
| NFR-SOS-005 | Maintainability | Every source file <= 800 lines, pure `.spl`, zero `pass_todo`, explicit error returns. | Guard scripts & review |
| NFR-SOS-006 | Evidence Honesty | Label seed-interpreter vs self-hosted vs QEMU vs physical evidence distinctly; never fabricate hardware or cross-OS pass receipts. | SPipe receipts & qualification report |
| NFR-SOS-007 | Performance (Pending Measurement) | 1080p C2 >= 55 FPS (p95 <= 20 ms), 4K C2 / 1080p C1 >= 29 FPS (p95 <= 33.4 ms), H1/V1 >= 58 FPS (p95 <= 16.7 ms), p95 input-to-present <= 33.4 ms. | Pending physical/QEMU benchmark runs |
