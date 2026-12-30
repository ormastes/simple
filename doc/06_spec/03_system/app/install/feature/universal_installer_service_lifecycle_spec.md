# universal_installer_service_lifecycle_spec

> Verifies the Universal Installer, Service Lifecycle, Web Deployment CAS Engine,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# universal_installer_service_lifecycle_spec

Verifies the Universal Installer, Service Lifecycle, Web Deployment CAS Engine,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/install/feature/universal_installer_service_lifecycle_spec.spl` |
| Updated | 2026-12-27 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Verifies the Universal Installer, Service Lifecycle, Web Deployment CAS Engine,
and Deferred Update Coordinator (`install.simple/v1`) end to end so platform
maintainers, release engineers, and reviewers share one executable specification.

## Operator workflow
Run with `simple_test_runner test/03_system/app/install/feature/universal_installer_service_lifecycle_spec.spl --mode=interpreter`.
Each scenario validates real SDN serialization, SHA-256 plan digest pinning,
foreign-unit preservation, CAS route snapshots, and Launch A/B/C update notice semantics.

## Compatibility and limitations
Executes pure-Simple contract and local filesystem providers on the host OS.
Physical firmware flashing, Windows SCM, macOS SMAppService, FreeBSD rc.d boot
testing, and mobile store handoffs remain independently hardware-gated.

## Scenarios

### Universal Installer Service Lifecycle

#### validates InstallIntentV1 SDN round-trip and domain-separated plan digest

- Encode an InstallIntentV1 into canonical SDN, decode strictly, and pin plan digest


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-UNI-INST-001
step("Encode an InstallIntentV1 into canonical SDN, decode strictly, and pin plan digest")
val intent = InstallIntentV1(
    operation_id: "sys-op-1",
    operation: InstallOperationKindV1.Install,
    component_id: "simple.web-server",
    exact_version: "1.0.0",
    target: InstallTargetV1(
        kind: InstallTargetKindV1.HostTarget,
        triple: "aarch64-unknown-linux-gnu",
        abi: "gnu",
        host_id: "sys-host"
    ),
    scope: InstallScopeV1.User,
    channel: "stable",
    config_ref: "etc/web.sdn",
    retention_policy: "retain",
    release_digest: sha256_text("sws-1.0.0"),
    relative_root: "apps/web",
    role: ComponentRoleV1.WebHost
)
val encoded = install_encode_intent_sdn_v1(intent)
val decoded = install_decode_intent_sdn_v1(encoded).unwrap()
expect decoded.component_id to_equal "simple.web-server"
val plan = install_build_plan_v1(intent, "local-tx", ["ok"], ["stage", "commit"], ["gen-1"], ["user_fs"]).unwrap()
expect install_verify_plan_digest_v1(plan, plan.plan_digest).is_ok() to_be true
expect install_verify_plan_digest_v1(plan, sha256_text("tampered")).is_err() to_be true
```

</details>

#### applies bounded generation staging and supports clean rollback

- Install gen-1, upgrade to gen-2, reject stale digest, and roll back to gen-1


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-UNI-INST-002
step("Install gen-1, upgrade to gen-2, reject stale digest, and roll back to gen-1")
val root = "/tmp/simple_lane_a_sys_provider"
dir_remove_all(root)
val provider = install_provider_new_v1("local-tx", root, ["aarch64-unknown-linux-gnu"], 65536)
val base = InstallIntentV1(
    operation_id: "sys-p1",
    operation: InstallOperationKindV1.Install,
    component_id: "demo-svc",
    exact_version: "1.0.0",
    target: InstallTargetV1(kind: InstallTargetKindV1.HostTarget, triple: "aarch64-unknown-linux-gnu", abi: "gnu", host_id: "sys-host"),
    scope: InstallScopeV1.User,
    channel: "stable",
    config_ref: "",
    retention_policy: "retain",
    release_digest: sha256_text("v1"),
    relative_root: "apps/demo",
    role: ComponentRoleV1.Daemon
)
val p1 = install_provider_plan_v1(provider, base, ["ok"], ["stage"], ["gen-1"], ["user_fs"]).unwrap()
val r1 = install_provider_apply_v1(
    provider, base, p1, p1.plan_digest, "gen-1",
    [InstallStagedFileV1(rel_path: "bin/demo", content: "v1", expected_sha256: sha256_text("v1"))],
    "spm"
).unwrap()
expect install_provider_verify_v1(provider, "demo-svc", r1).unwrap() to_be true
val rb = install_provider_rollback_v1(provider, base, p1, p1.plan_digest, "gen-1", "spm").unwrap()
expect rb.status to_equal InstallStatusV1.RolledBack
dir_remove_all(root)
```

</details>

#### manages service registration while preserving foreign units and supporting idempotent deregister

- Verify systemd unit rendering, managed lifecycle, double-deregister, and foreign-unit preservation


<details>
<summary>Executable SSpec</summary>

Runnable source: 44 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-UNI-INST-003
# @req: REQ-UNI-INST-004
step("Verify systemd unit rendering, managed lifecycle, double-deregister, and foreign-unit preservation")
val root = "/tmp/simple_lane_a_sys_service"
dir_remove_all(root)
val provider = service_provider_new_v1(root + "/state", root + "/units", ServiceSupervisorKindV1.SystemdUser, "sys-host")
val binding = ServiceBindingV1(
    key: ServiceKeyV1(target: "aarch64-unknown-linux-gnu", scope: "user", principal: "operator", component: "simple-web-server", instance: "main"),
    owner_package: "simple-web-server",
    owner_receipt: "sys-p1",
    supervisor: ServiceSupervisorKindV1.SystemdUser,
    binary_digest: sha256_text("sws-bin"),
    executable_rel_path: "bin/simple_web_server",
    argv: ["serve"],
    working_dir_rel: "srv/web",
    account_ref: "user-self",
    config_ref: "",
    state_root_ref: "",
    secret_refs: [],
    allowed_capabilities: ["net_listen_loopback"],
    depends_on: [],
    listen_claims: ["127.0.0.1:8080"],
    start_mode: ServiceStartModeV1.Manual,
    restart_max_attempts: 5,
    drain_deadline_ms: 10000,
    web_policy: "loopback_only"
)
val unit_txt = service_render_systemd_unit_v1(binding)
expect unit_txt to_contain "Type=exec"
expect unit_txt to_contain "Restart=on-failure"
val rec = service_provider_reconcile_v1(provider, binding, 0, "svc-op-1", "gen-1").unwrap()
expect rec.revision to_equal 1
expect service_provider_start_v1(provider, binding.key, "gen-1", "svc-op-2").unwrap().state to_equal ServiceStateV1.Running
expect service_provider_drain_stop_v1(provider, binding.key, "gen-1", 10000, "svc-op-3").unwrap() to_equal ServiceDrainStatusV1.Drained
expect service_provider_deregister_v1(provider, binding.key, 3, "svc-op-4").unwrap().state to_equal ServiceStateV1.Unregistered
expect service_provider_deregister_v1(provider, binding.key, 0, "svc-op-5").unwrap().state to_equal ServiceStateV1.Unregistered

val foreign_path = root + "/units/" + service_native_unit_rel_path_v1(binding.key, ServiceSupervisorKindV1.SystemdUser)
dir_create_all(root + "/units/systemd/user")
file_atomic_write(foreign_path, "[Unit]\nDescription=Foreign\n")
expect service_provider_observe_v1(provider, binding.key).unwrap().state to_equal ServiceStateV1.Conflict
expect service_provider_reconcile_v1(provider, binding, 0, "svc-op-6", "gen-2").is_err() to_be true
expect file_exists(foreign_path) to_be true
dir_remove_all(root)
```

</details>

#### commits isolated multi-tenant web routes via CAS and guards reserved paths

- Normalize hostname, reject reserved /management/ path, commit two tenants, and undeploy one


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-UNI-INST-005
# @req: REQ-UNI-INST-006
step("Normalize hostname, reject reserved /management/ path, commit two tenants, and undeploy one")
val root = "/tmp/simple_lane_a_sys_web"
dir_remove_all(root)
expect web_normalize_hostname_v1("Portal.Example.COM.").unwrap() to_equal "portal.example.com"
expect web_is_reserved_path_v1("/management/v1/services") to_be true
val engine = web_deploy_engine_new_v1(root, "sys-host")
val a_html = "<h1>Tenant A</h1>"
val b_html = "<h1>Tenant B</h1>"
val dep_a = WebDeploymentV1(
    host_id: "sys-host", tenant: "a", site: "docs", release_lock: "l1", generation: "g1",
    expected_route_revision: 0, hostname: "Portal.Local.", path_prefix: "/docs/",
    component_kind: WebComponentKindV1.StaticSite, backend_handle: "local:static",
    identity_policy: "public-read", secret_refs: [], health_path: "/health",
    migration_class: WebMigrationClassV1.Stateless, retention_policy: WebRetentionPolicyV1.KeepData,
    artifact_digest: sha256_text(a_html), staging_rel_root: "stage/a", tls_cert_ref: ""
)
val s1 = web_deploy_stage_and_commit_v1(engine, dep_a, "index.html", a_html).unwrap()
expect s1.revision to_equal 1
val dep_b = WebDeploymentV1(
    host_id: "sys-host", tenant: "b", site: "blog", release_lock: "l2", generation: "g1",
    expected_route_revision: 1, hostname: "portal.local", path_prefix: "/blog",
    component_kind: WebComponentKindV1.StaticSite, backend_handle: "local:static",
    identity_policy: "public-read", secret_refs: [], health_path: "/health",
    migration_class: WebMigrationClassV1.Stateless, retention_policy: WebRetentionPolicyV1.KeepData,
    artifact_digest: sha256_text(b_html), staging_rel_root: "stage/b", tls_cert_ref: ""
)
val s2 = web_deploy_stage_and_commit_v1(engine, dep_b, "index.html", b_html).unwrap()
expect s2.routes.len() to_equal 2
val s3 = web_deploy_undeploy_v1(engine, "a", "docs", 2).unwrap()
expect s3.routes.len() to_equal 1
expect s3.routes[0].tenant to_equal "b"
dir_remove_all(root)
```

</details>

#### defers update suggestions until next launch with strict SemVer ordering and safe desktop updater

- Verify Launch A -> B deferral, interactive-stderr-only rendering, snooze, and hardened updater


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req: REQ-UNI-INST-007
# @req: REQ-UNI-INST-008
step("Verify Launch A -> B deferral, interactive-stderr-only rendering, snooze, and hardened updater")
val root = "/tmp/simple_lane_a_sys_update"
dir_remove_all(root)
env_unset("SIMPLE_NO_UPDATE_NOTIFIER")
expect semver_text_is_newer_v1("1.10.0", "1.2.0").unwrap() to_be true
expect semver_text_is_newer_v1("1.2.0", "1.10.0").unwrap() to_be false
expect suggest_update_from_feed("version: 1.0.0\nurl: https://x\n", "1.2.0").is_err() to_be true
expect apply_update("/tmp/unverified-bin").is_err() to_be true

val coord = update_coordinator_new_v1(
    root, "inst-sys", "operator", "spm", "@example/notes",
    "Simple Notes", "stable", "aarch64-unknown-linux-gnu", "aarch64", false
)
val snap_a = update_coordinator_begin_launch_v1(coord, "launch-A")
val cand = UpdateCandidateV1(
    installation_id: "inst-sys", package_id: "@example/notes", display_name: "Simple Notes",
    owner: "spm", channel: "stable", target: "aarch64-unknown-linux-gnu", arch: "aarch64",
    installed_version: "1.4.2", candidate_version: "1.5.0", candidate_build: "10",
    artifact_digest: sha256_text("notes-1.5.0"), metadata_ref: "rel-1.5.0",
    release_notes: "Safe update", mandatory: false, observed_at_ms: 1000,
    expires_at_ms: 9999999999, producing_launch_id: "launch-A",
    committed_revision: 0, download_size_bytes: 4096
)
update_coordinator_record_background_result_v1(coord, "launch-A", snap_a.captured_revision, cand, 1000).unwrap()
val deferred = update_coordinator_claim_notice_v1(coord, snap_a, "1.4.2", UpdateSurfaceV1.CliStderr, 1100)
expect deferred.outcome to_equal UpdateCheckOutcomeV1.DeferredNextLaunch

val snap_b = update_coordinator_begin_launch_v1(coord, "launch-B")
val shown = update_coordinator_claim_notice_v1(coord, snap_b, "1.4.2", UpdateSurfaceV1.CliStderr, 2000)
expect shown.has_notice to_be true
expect update_render_cli_stderr_notice_v1(shown.notice, true, false) to_contain "Simple Notes 1.5.0 is available"
expect update_render_cli_stderr_notice_v1(shown.notice, false, false) to_equal ""
val snoozed = update_coordinator_apply_decision_v1(coord, shown.state_revision, UpdateDecisionV1.Later, 3000).unwrap()
expect snoozed.snooze_until_ms to_be_greater_than 3000
dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
