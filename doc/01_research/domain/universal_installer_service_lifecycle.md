# Domain Research — Universal Installer, Service Lifecycle & Deferred Updater

- **Feature:** `universal_installer_service_lifecycle`
- **Plan Reference:** [simple_universal_installer_plan.md](../../03_plan/release/1.0.0/simple_universal_installer_plan.md)
- **Date:** 2026-12-27

## Standards & Prior Art

1. **Systemd unit lifecycle:** `systemd.service(5)` recommends `Type=exec` for foreground services without `sd_notify` and `Restart=on-failure` with bounded `StartLimitBurst` plus explicit `TimeoutStopSec`.
2. **macOS launchd & Windows SCM & FreeBSD rc.d:** Each OS supervisor owns its native unit format (`launchd` `.plist` with `ProgramArguments`, FreeBSD `rc.subr` scripts with `PROVIDE`/`REQUIRE`/`rcvar`, Windows SCM `CreateServiceW`/`DeleteService`, SimpleOS init SDN manifests).
3. **SemVer 2.0.0 precedence:** Numeric major/minor/patch comparison with release > prerelease, numeric prerelease identifiers compared numerically and ranked below alphanumeric identifiers, and build metadata ignored for ordering.
4. **Deferred CLI update notices:** Precedent from GitHub CLI (`gh`): check at most once per 24 hours, respect opt-out environment variables (`SIMPLE_NO_UPDATE_NOTIFIER=1`), emit notices only to interactive stderr, never alter stdout/exit codes/pipes, and show cached candidates only on a subsequent launch.
5. **Web deployment CAS transactions:** Atomic snapshot replacement with compare-and-swap on route revision prevents lost updates across concurrent operators and isolates tenant routes behind reserved control-plane prefixes (`/management/`, `/boot/`).
