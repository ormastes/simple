use simple_compiler::hir::{self, HirCapabilityItem, HirSandboxItem, HirSecurityItem};
use simple_compiler::security::{
    build_security_gate_map, build_security_inventory, build_security_inventory_for_source, build_security_maps,
    infer_security_coordinate, lower_security_to_aop, security_metadata_id, security_sdn_merge_violations_sdn,
    source_security_violations_sdn, source_security_violations_sdn_with_module,
    source_security_violations_sdn_with_modules, SecurityAdviceStep, SecuritySdnConfig, SecuritySourceFile,
};
use simple_compiler::weaving::WeavingConfig;
use simple_parser::Parser;
use std::path::Path;

fn lower(source: &str) -> simple_compiler::hir::HirModule {
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse source");
    hir::lower(&ast).expect("lower to HIR")
}

fn hir_function(name: &str, body: Vec<hir::HirStmt>) -> hir::HirFunction {
    hir_function_with_params(name, vec![], body)
}

fn hir_function_with_params(name: &str, params: Vec<hir::LocalVar>, body: Vec<hir::HirStmt>) -> hir::HirFunction {
    hir::HirFunction {
        name: name.to_string(),
        span: None,
        params,
        locals: vec![],
        return_type: hir::TypeId::I64,
        body,
        visibility: simple_parser::ast::Visibility::Public,
        contract: None,
        is_pure: false,
        inject: false,
        concurrency_mode: hir::ConcurrencyMode::Actor,
        module_path: String::new(),
        attributes: vec![],
        effects: vec![],
        layout_hint: None,
        verification_mode: hir::VerificationMode::default(),
        is_ghost: false,
        is_sync: false,
        has_suspension: false,
        generic_params: vec![],
        generic_bounds: vec![],
    }
}

fn capability_param(name: &str, type_name: &str) -> hir::LocalVar {
    hir::LocalVar {
        name: name.to_string(),
        ty: hir::TypeId::I64,
        type_name_hint: Some(type_name.to_string()),
        trait_dispatch_owner: None,
        mutability: simple_parser::ast::Mutability::Immutable,
        borrowed_mut: false,
        inject: false,
        is_ghost: false,
    }
}

#[test]
fn lowers_security_policy_with_default_conventions() {
    let module = lower(
        r#"security AppSecurity:
    root src/security
    default deny
    allow feature user -> feature admin through UserAdminGate
"#,
    );
    let policy = &module.security_policies[0];
    assert_eq!(policy.name, "AppSecurity");
    assert!(policy.conventions_enabled);
    assert!(matches!(&policy.items[0], HirSecurityItem::Root { path } if path == "src/security"));
    assert!(matches!(
        &policy.items[2],
        HirSecurityItem::Allow {
            from,
            to,
            through: Some(gate),
            ..
        }
            if from == "feature user" && to == "feature admin" && gate == "UserAdminGate"
    ));
}

#[test]
fn lowers_minimal_security_policy_sugar_into_dimensions() {
    let module = lower(
        r#"security:
    layers ui -> api -> service -> domain -> port -> infra
    isolate user, admin, billing
"#,
    );
    let policy = &module.security_policies[0];
    assert_eq!(policy.name, "default");
    assert!(policy.conventions_enabled);
    assert!(matches!(
        &policy.items[0],
        HirSecurityItem::Dimension { name, rules }
            if name == "layer" && rules == &vec!["order ui->api->service->domain->port->infra".to_string()]
    ));
    assert!(matches!(
        &policy.items[1],
        HirSecurityItem::Dimension { name, rules }
            if name == "feature" && rules == &vec!["isolate user,admin,billing".to_string()]
    ));

    let inventory = build_security_inventory(&module);
    assert!(inventory.access_matrix_sdn.contains("policy: default"));
    assert!(inventory.access_matrix_sdn.contains("name: layer"));
    assert!(inventory
        .access_matrix_sdn
        .contains("order ui->api->service->domain->port->infra"));
    assert!(inventory.access_matrix_sdn.contains("isolate user,admin,billing"));
}

#[test]
fn lowers_gate_sandbox_and_inventory() {
    let module = lower(
        r#"security gate UserAdminGate:
    from feature user
    to feature admin
    policy CanRequestAdminAction
    audit all
    sandbox admin_sandbox
    grant:
        ReadDir["/reports"]
        AuditLog

sandbox admin_sandbox:
    backend auto
    net deny all
"#,
    );

    let gate = &module.security_gates[0];
    assert_eq!(gate.from.as_deref(), Some("feature user"));
    assert_eq!(gate.to.as_deref(), Some("feature admin"));
    assert_eq!(gate.policy.as_deref(), Some("CanRequestAdminAction"));
    assert_eq!(module.aop_advices.len(), 1);
    assert_eq!(module.aop_advices[0].form, "around");
    assert_eq!(
        module.aop_advices[0].advice_function,
        "__simple_security_gate_UserAdminGate"
    );
    assert_eq!(
        module.aop_advices[0].predicate_text,
        "pc{ execution(* UserAdminGate.*(..)) }"
    );
    let generated = lower_security_to_aop(&module);
    let gate_id = security_metadata_id("UserAdminGate");
    let policy_id = security_metadata_id("CanRequestAdminAction");
    let sandbox_id = security_metadata_id("admin_sandbox");
    let audit_id = security_metadata_id("all");
    assert_eq!(generated.advice_plans.len(), 1);
    assert_eq!(generated.advice_plans[0].gate_id, gate_id);
    assert_eq!(
        generated.advice_plans[0].steps,
        vec![
            SecurityAdviceStep::EnterGate {
                gate: "UserAdminGate".to_string(),
                gate_id,
            },
            SecurityAdviceStep::RequirePolicy {
                policy: "CanRequestAdminAction".to_string(),
                policy_id,
            },
            SecurityAdviceStep::EnterSandbox {
                sandbox: "admin_sandbox".to_string(),
                sandbox_id,
            },
            SecurityAdviceStep::AuditStart {
                gate: "UserAdminGate".to_string(),
                gate_id,
                audit: "all".to_string(),
                audit_id,
            },
            SecurityAdviceStep::Proceed,
            SecurityAdviceStep::AuditSuccess {
                gate: "UserAdminGate".to_string(),
                gate_id,
            },
            SecurityAdviceStep::AuditFailure {
                gate: "UserAdminGate".to_string(),
                gate_id,
            },
            SecurityAdviceStep::ExitSandbox { sandbox_id },
            SecurityAdviceStep::ExitGate { gate_id },
        ]
    );
    assert!(matches!(&module.sandbox_policies[0].items[0], HirSandboxItem::Backend { name } if name == "auto"));

    let inventory = build_security_inventory(&module);
    assert!(inventory.gate_inventory_md.contains("UserAdminGate"));
    assert!(inventory
        .security_aspects_spl
        .contains("aspect GeneratedUserAdminGateAdvice"));
    assert!(inventory.security_aspects_spl.contains("PolicyRuntime.require"));
    assert!(inventory.security_aspects_spl.contains("SandboxRuntime.enter"));
    assert!(inventory
        .security_aop_sdn
        .contains("__simple_security_gate_UserAdminGate"));
    assert!(inventory
        .security_aop_sdn
        .contains("pc{ execution(* UserAdminGate.*(..)) }"));
    assert!(inventory
        .security_aop_sdn
        .contains("require_policy: CanRequestAdminAction"));
    assert!(inventory.security_aop_sdn.contains("enter_sandbox: admin_sandbox"));
    assert!(inventory.security_aop_sdn.contains("audit_success: UserAdminGate"));
    assert!(inventory.security_aop_sdn.contains(&format!("gate_id: {}", gate_id)));
    assert!(inventory.sandbox_manifest_sdn.contains("- ReadDir[\"/reports\"]"));
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("lowered_backend: linux_landlock_seccomp_namespaces"));
    assert!(inventory.sandbox_lowering_sdn.contains("landlock_ruleset"));
    assert!(inventory.sandbox_lowering_sdn.contains("- ReadDir[\"/reports\"]"));
    assert!(inventory.violations_sdn.contains("[]"));

    let weaving_config = WeavingConfig::from_hir_module(&module);
    assert!(weaving_config.enabled);
    assert_eq!(weaving_config.security_advice_plans.len(), 1);
}

#[test]
fn lowers_simple_os_sandbox_to_native_object_capability_handles() {
    let module = lower(
        r#"security gate PluginGate:
    sandbox plugin_sandbox
    grant:
        ReadDir["/reports"]
        AuditLog

sandbox plugin_sandbox:
    backend simple_os
    net deny all
"#,
    );

    let inventory = build_security_inventory(&module);
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("lowered_backend: simple_os_native_object_capability_handles"));
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("native_object_capability_handles"));
    assert!(inventory.sandbox_lowering_sdn.contains("handle_transfer_table"));
    assert!(inventory.sandbox_lowering_sdn.contains("kernel_rights_mask"));
    assert!(inventory.sandbox_lowering_sdn.contains("- ReadDir[\"/reports\"]"));
    assert!(inventory.sandbox_lowering_sdn.contains("policy_rules:"));
    assert!(inventory.sandbox_lowering_sdn.contains("net:"));
}

#[test]
fn lowers_baremetal_sandbox_to_mpu_linker_sections() {
    let module = lower(
        r#"security gate DriverGate:
    sandbox driver_sandbox
    grant:
        ReadDir["/drivers"]

sandbox driver_sandbox:
    backend baremetal
    memory kernel_driver rw
    mmio uart0 rw
    pmp_region 2147483648|4096|rw|locked
"#,
    );

    let inventory = build_security_inventory(&module);
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("lowered_backend: baremetal_mpu_linker_regions"));
    assert!(inventory.sandbox_lowering_sdn.contains("linker_sections"));
    assert!(inventory.sandbox_lowering_sdn.contains("mpu_regions"));
    assert!(inventory.sandbox_lowering_sdn.contains("static_capability_table"));
    assert!(inventory.sandbox_lowering_sdn.contains("baremetal:"));
    assert!(inventory.sandbox_lowering_sdn.contains("sandbox_id:"));
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("static_capability_section: .simple.sandbox.driver_sandbox"));
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("mpu_section: .simple.mpu.driver_sandbox"));
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("linker_start: __simple_sandbox_start"));
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("linker_end: __simple_sandbox_end"));
    assert!(inventory.sandbox_lowering_sdn.contains("memory:"));
    assert!(inventory.sandbox_lowering_sdn.contains("mmio:"));
    assert!(inventory.sandbox_lowering_sdn.contains("pmp_program:"));
    assert!(inventory
        .sandbox_lowering_sdn
        .contains("- pmp_region|2147483648|4096|rw|locked"));
}

#[test]
fn baremetal_linker_scripts_keep_sandbox_metadata_sections() {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(|path| path.parent())
        .and_then(|path| path.parent())
        .expect("compiler crate is under src/compiler_rust/compiler");
    let scripts = [
        "src/os/kernel/arch/riscv64/fpga_linker.ld",
        "src/os/kernel/arch/riscv64/platform/fpga_linker.ld",
        "src/os/kernel/arch/riscv64/linker.ld",
        "src/os/kernel/arch/riscv32/linker.ld",
        "src/os/kernel/arch/arm64/linker.ld",
        "src/os/kernel/arch/arm32/linker.ld",
        "src/os/kernel/arch/x86_64/linker.ld",
        "src/os/kernel/arch/x86_32/linker.ld",
    ];

    for script in scripts {
        let text = std::fs::read_to_string(repo_root.join(script)).expect(script);
        assert!(
            text.contains("__simple_sandbox_start"),
            "{} missing sandbox start symbol",
            script
        );
        assert!(
            text.contains("__simple_sandbox_end"),
            "{} missing sandbox end symbol",
            script
        );
        assert!(
            text.contains("KEEP(*(.simple.sandbox*))"),
            "{} missing sandbox KEEP section",
            script
        );
        assert!(
            text.contains("KEEP(*(.simple.mpu*))"),
            "{} missing MPU KEEP section",
            script
        );
    }
}

#[test]
fn renders_security_boundary_aspect_from_policy_rules() {
    let module = lower(
        r#"security AppSecurity:
    allow feature user -> feature admin through UserAdminGate
    deny feature plugin -> feature infra except PluginInfraGate
"#,
    );

    let inventory = build_security_inventory(&module);
    assert!(inventory
        .security_aspects_spl
        .contains("aspect GeneratedSecurityBoundary"));
    assert!(inventory
        .security_aspects_spl
        .contains("through security_gate(UserAdminGate)"));
    assert!(inventory
        .security_aspects_spl
        .contains("unless security_gate(PluginInfraGate)"));
}

#[test]
fn lowers_security_boundary_rules_to_hir_arch_rules() {
    let module = lower(
        r#"security AppSecurity:
    deny feature user -> feature admin except UserAdminGate
    allow feature admin -> feature audit
"#,
    );

    let generated = lower_security_to_aop(&module);
    assert_eq!(generated.arch_rules.len(), 2);
    assert!(generated.arch_rules.iter().any(|rule| {
        rule.rule_type == "forbid"
            && rule.predicate_text == "pc{ depend(feature.user.**, feature.admin.**) }"
            && rule.message.as_deref() == Some("Security boundary requires gate UserAdminGate")
    }));
    assert!(generated.arch_rules.iter().any(|rule| {
        rule.rule_type == "allow" && rule.predicate_text == "pc{ depend(feature.admin.**, feature.audit.**) }"
    }));
    let inventory = build_security_inventory(&module);
    assert!(inventory.security_aop_sdn.contains("type: forbid"));
    assert!(inventory
        .security_aop_sdn
        .contains("pc{ depend(feature.user.**, feature.admin.**) }"));
    assert!(module
        .arch_rules
        .iter()
        .any(|rule| rule.predicate_text == "pc{ depend(feature.user.**, feature.admin.**) }"));
}

#[test]
fn infers_security_coordinates_from_feature_folders() {
    let coordinate = infer_security_coordinate(Path::new("src/feature/user/service/profile.spl"));
    assert_eq!(coordinate.feature.as_deref(), Some("user"));
    assert_eq!(coordinate.layer.as_deref(), Some("service"));
    assert_eq!(coordinate.trust.as_deref(), Some("app"));
    assert_eq!(coordinate.runtime.as_deref(), None);
    assert!(!coordinate.security_root);

    let security = infer_security_coordinate(Path::new("src/security/gate/user_admin_gate.spl"));
    assert_eq!(security.feature.as_deref(), Some("security"));
    assert_eq!(security.layer.as_deref(), Some("security_gate"));
    assert_eq!(security.trust.as_deref(), Some("app"));
    assert!(security.security_root);

    let plugin = infer_security_coordinate(Path::new("src/feature/plugin/sandbox/report.spl"));
    assert_eq!(plugin.feature.as_deref(), Some("plugin"));
    assert_eq!(plugin.layer.as_deref(), Some("sandbox"));
    assert_eq!(plugin.trust.as_deref(), Some("plugin"));
    assert_eq!(plugin.runtime.as_deref(), Some("sandboxed"));
}

#[test]
fn infers_security_coordinates_from_layer_first_folders() {
    let coordinate = infer_security_coordinate(Path::new("src/service/user/profile/profile_service.spl"));
    assert_eq!(coordinate.feature.as_deref(), Some("user.profile"));
    assert_eq!(coordinate.layer.as_deref(), Some("service"));
    assert_eq!(coordinate.trust.as_deref(), Some("app"));
    assert_eq!(coordinate.runtime.as_deref(), None);
    assert!(!coordinate.security_root);
}

#[test]
fn reports_sec101_for_layer_skip_in_layer_first_layout() {
    let files = vec![
        SecuritySourceFile {
            path: "src/ui/user/profile/view.spl".to_string(),
            source: "use domain.user.profile.model\nclass ProfileView:\n    pass\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/domain/user/profile/model.spl".to_string(),
            source: "class ProfileModel:\n    pass\n".to_string(),
        },
    ];

    let violations = source_security_violations_sdn(&files);
    assert!(violations.contains("code: SEC101"));
    assert!(violations.contains("from_layer: ui"));
    assert!(violations.contains("to_layer: domain"));
    assert!(violations.contains("feature: user.profile"));
}

#[test]
fn allows_adjacent_layer_access_in_layer_first_layout() {
    let files = vec![
        SecuritySourceFile {
            path: "src/service/user/profile/profile_service.spl".to_string(),
            source: "use domain.user.profile.model\nclass ProfileService:\n    pass\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/domain/user/profile/model.spl".to_string(),
            source: "class ProfileModel:\n    pass\n".to_string(),
        },
    ];

    let violations = source_security_violations_sdn(&files);
    assert!(!violations.contains("code: SEC101"));
    assert!(!violations.contains("code: SEC201"));
}

#[test]
fn renders_convention_first_layer_and_feature_maps() {
    let files = vec![
        SecuritySourceFile {
            path: "src/service/user/profile/profile_service.spl".to_string(),
            source: "class ProfileService:\n    pass\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/security/gate/user_admin.spl".to_string(),
            source: "security gate UserAdmin:\n    from feature user\n    to feature admin\n".to_string(),
        },
    ];

    let (layer_map, feature_map) = build_security_maps(&files);
    assert!(layer_map.contains("security_layer_map:"));
    assert!(layer_map.contains("layer: service"));
    assert!(layer_map.contains("feature: user.profile"));
    assert!(feature_map.contains("security_feature_map:"));
    assert!(feature_map.contains("security_root: true"));
}

#[test]
fn infers_gate_boundaries_from_security_gate_filename() {
    let source = "security gate UserAdmin:\n    policy CanRequestAdmin\n";
    let file = SecuritySourceFile {
        path: "src/security/gate/user_admin.spl".to_string(),
        source: source.to_string(),
    };
    let module = lower(source);

    let inventory = build_security_inventory_for_source(&file, &module);
    assert!(inventory
        .gate_inventory_md
        .contains("| UserAdmin | feature user | feature admin |"));
    assert!(!inventory.violations_sdn.contains("SEC_GATE_INCOMPLETE_BOUNDARY"));

    let gate_map = build_security_gate_map(&[file], &[module]);
    assert!(gate_map.contains("gate: UserAdmin"));
    assert!(gate_map.contains("from: feature user"));
    assert!(gate_map.contains("to: feature admin"));
    assert!(gate_map.contains("inferred: true"));
}

#[test]
fn sec201_uses_convention_gate_filename_as_required_crossing() {
    let user_file = SecuritySourceFile {
        path: "src/service/user/profile/profile_service.spl".to_string(),
        source: "class ProfileService:\n    fn run():\n        AdminUser.delete(1)\n".to_string(),
    };
    let admin_file = SecuritySourceFile {
        path: "src/service/admin/user/admin_user_service.spl".to_string(),
        source: "class AdminUser:\n    fn delete(id: Int):\n        return\n".to_string(),
    };
    let gate_file = SecuritySourceFile {
        path: "src/security/gate/user_admin.spl".to_string(),
        source: "security gate UserAdmin:\n    policy CanRequestAdmin\n".to_string(),
    };
    let mut user_module = hir::HirModule::new();
    user_module.functions.push(hir_function(
        "run",
        vec![hir::HirStmt::Expr(hir::HirExpr {
            kind: hir::HirExprKind::Call {
                func: Box::new(hir::HirExpr {
                    kind: hir::HirExprKind::Global("AdminUser.delete".to_string()),
                    ty: hir::TypeId::I64,
                }),
                args: vec![],
            },
            ty: hir::TypeId::I64,
        })],
    ));
    let mut admin_module = hir::HirModule::new();
    admin_module.functions.push(hir_function("AdminUser.delete", vec![]));
    let gate_module = lower(&gate_file.source);

    let violations = source_security_violations_sdn_with_modules(
        &[user_file, admin_file, gate_file],
        &[user_module, admin_module, gate_module],
    );

    assert!(violations.contains("code: SEC201"));
    assert!(violations.contains("required: route through UserAdmin"));
}

#[test]
fn reports_sec501_for_thread_local_security_context_in_async_function() {
    let files = vec![SecuritySourceFile {
        path: "src/service/user/profile/profile_service.spl".to_string(),
        source: "async fn load_profile():\n    ctx = thread_local SecurityContext\n".to_string(),
    }];

    let violations = source_security_violations_sdn(&files);
    assert!(violations.contains("code: SEC501"));
    assert!(violations.contains("unsafe SecurityContext access inside async function"));
    assert!(violations.contains("required: use task-local SecurityContext"));
}

#[test]
fn renders_ui_policy_and_report_artifacts() {
    let file = SecuritySourceFile {
        path: "src/ui/user/profile/profile_view.spl".to_string(),
        source: "@security_observation\nfn can_show_admin_button():\n    current_user().has_role(\"admin\")\n"
            .to_string(),
    };
    let module = hir::HirModule::new();

    let inventory = build_security_inventory_for_source(&file, &module);
    assert!(inventory.ui_policy_sdn.contains("ui_policy:"));
    assert!(inventory.ui_policy_sdn.contains("permission_snapshot:"));
    assert!(inventory.ui_policy_sdn.contains("authority: display_only"));
    assert!(inventory.ui_policy_sdn.contains("server_gate_required: true"));
    assert!(inventory.ui_policy_sdn.contains("policy_version_required: true"));
    assert!(inventory.ui_policy_sdn.contains("key: can_show_admin_button"));
    assert!(inventory
        .ui_policy_sdn
        .contains("condition: current_user().has_role(\"admin\")"));
    assert!(inventory.ui_policy_sdn.contains("scope: admin"));
    assert!(inventory.report_md.contains("# Security Report"));
    assert!(inventory.report_md.contains("- Violations: 0"));
}

#[test]
fn renders_permission_snapshot_entries_for_ui_can_observations() {
    let file = SecuritySourceFile {
        path: "src/ui/user/profile/profile_view.spl".to_string(),
        source: "@security_observation\nfn can_edit_profile():\n    return can(UserProfileWrite(self.user_id))\n"
            .to_string(),
    };
    let module = hir::HirModule::new();

    let inventory = build_security_inventory_for_source(&file, &module);
    assert!(inventory.ui_policy_sdn.contains("key: can_edit_profile"));
    assert!(inventory
        .ui_policy_sdn
        .contains("condition: can(UserProfileWrite(self.user_id))"));
    assert!(inventory.ui_policy_sdn.contains("scope: UserProfileWrite(self.user_id"));
    assert!(inventory.ui_policy_sdn.contains("authority: display_only"));
}

#[test]
fn renders_first_class_ui_policy_snapshot_rules() {
    let module = lower(
        r#"ui_policy UserProfileUi:
    show EditProfileButton when can(UserProfileWrite(self.user_id))
    show AdminPanelLink when can(AdminPanelView)
"#,
    );

    assert_eq!(module.ui_policies.len(), 1);
    assert_eq!(module.ui_policies[0].name, "UserProfileUi");

    let inventory = build_security_inventory(&module);
    assert!(inventory.ui_policy_sdn.contains("permission_snapshot:"));
    assert!(inventory.ui_policy_sdn.contains("key: EditProfileButton"));
    assert!(inventory
        .ui_policy_sdn
        .contains("condition: can(UserProfileWrite(self.user_id))"));
    assert!(inventory.ui_policy_sdn.contains("scope: UserProfileWrite(self.user_id"));
    assert!(inventory.ui_policy_sdn.contains("key: AdminPanelLink"));
    assert!(inventory.ui_policy_sdn.contains("server_gate_required: true"));
}

#[test]
fn records_security_rule_configurable_and_final_metadata() {
    let module = lower(
        r#"security AppSecurity:
    allow feature admin -> feature user through AdminUserGate configurable
    deny feature user -> feature admin final
"#,
    );

    let policy = &module.security_policies[0];
    assert!(matches!(
        &policy.items[0],
        HirSecurityItem::Allow {
            configurable: true,
            final_rule: false,
            ..
        }
    ));
    assert!(matches!(
        &policy.items[1],
        HirSecurityItem::Deny {
            configurable: false,
            final_rule: true,
            ..
        }
    ));

    let inventory = build_security_inventory(&module);
    assert!(inventory.access_matrix_sdn.contains("configurable: true"));
    assert!(inventory.access_matrix_sdn.contains("final: true"));
}

#[test]
fn reports_sdn_override_that_weakens_final_source_policy() {
    let module = lower(
        r#"security AppSecurity:
    deny feature user -> feature admin final
"#,
    );
    let config = SecuritySdnConfig {
        path: "config/security.sdn".to_string(),
        source: "security:\n    allow: [{from: {feature: user}, to: {feature: admin}, through: UserAdminGate}]\n"
            .to_string(),
    };

    let violations = security_sdn_merge_violations_sdn(&[module], &[config]);
    assert!(violations.contains("code: SEC601"));
    assert!(violations.contains("final source security policy"));
}

#[test]
fn allows_sdn_override_for_configurable_source_policy() {
    let module = lower(
        r#"security AppSecurity:
    deny feature user -> feature admin configurable
"#,
    );
    let config = SecuritySdnConfig {
        path: "config/security.sdn".to_string(),
        source: "security:\n    allow: [{from: {feature: user}, to: {feature: admin}, through: UserAdminGate}]\n"
            .to_string(),
    };

    let violations = security_sdn_merge_violations_sdn(&[module], &[config]);
    assert!(violations.contains("[]"));
    assert!(!violations.contains("SEC601"));
    assert!(!violations.contains("SEC602"));
}

#[test]
fn reports_sdn_override_that_weakens_non_configurable_source_policy() {
    let module = lower(
        r#"security AppSecurity:
    deny feature user -> feature admin
"#,
    );
    let config = SecuritySdnConfig {
        path: "config/security.sdn".to_string(),
        source: "security:\n    allow: [{from: {feature: user}, to: {feature: admin}, through: UserAdminGate}]\n"
            .to_string(),
    };

    let violations = security_sdn_merge_violations_sdn(&[module], &[config]);
    assert!(violations.contains("code: SEC602"));
    assert!(violations.contains("non-configurable source security policy"));
}

#[test]
fn reports_malformed_security_sdn_merge_config() {
    let module = lower(
        r#"security AppSecurity:
    deny feature user -> feature admin configurable
"#,
    );
    let config = SecuritySdnConfig {
        path: "config/security.sdn".to_string(),
        source: "security:\n    allow: [{from: {feature: user}}]\n".to_string(),
    };

    let violations = security_sdn_merge_violations_sdn(&[module], &[config]);
    assert!(violations.contains("code: SEC603"));
    assert!(violations.contains("invalid security SDN config"));
}

#[test]
fn reports_sec201_for_direct_feature_boundary_import() {
    let files = vec![
        SecuritySourceFile {
            path: "src/feature/user/service/profile.spl".to_string(),
            source: "use feature.admin.infra.admin_user_repo\nclass Profile:\n    fn run():\n        AdminUserRepo.delete(1)\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/feature/admin/infra/admin_user_repo.spl".to_string(),
            source: "class AdminUserRepo:\n    fn delete(id: Int):\n        return\n".to_string(),
        },
    ];

    let violations = source_security_violations_sdn(&files);
    assert!(violations.contains("code: SEC201"));
    assert!(violations.contains("from_feature: user"));
    assert!(violations.contains("to_feature: admin"));
}

#[test]
fn sec201_uses_declared_gate_as_required_crossing() {
    let module = lower(
        r#"security AppSecurity:
    deny feature user -> feature admin except UserAdminGate
"#,
    );
    let files = vec![
        SecuritySourceFile {
            path: "src/feature/user/service/profile.spl".to_string(),
            source: "class Profile:\n    fn run():\n        AdminUserRepo.delete(1)\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/feature/admin/infra/admin_user_repo.spl".to_string(),
            source: "class AdminUserRepo:\n    fn delete(id: Int):\n        return\n".to_string(),
        },
    ];

    let violations = source_security_violations_sdn_with_module(&files, &module);
    assert!(violations.contains("code: SEC201"));
    assert!(violations.contains("edge: call"));
    assert!(violations.contains("required: route through UserAdminGate"));
}

#[test]
fn sec201_allows_cross_feature_port_imports_but_not_direct_calls() {
    let files = vec![
        SecuritySourceFile {
            path: "src/feature/user/service/profile.spl".to_string(),
            source: "use feature.admin.port.admin_user_port\nclass Profile:\n    fn run():\n        AdminUserRepo.delete(1)\n"
                .to_string(),
        },
        SecuritySourceFile {
            path: "src/feature/admin/infra/admin_user_repo.spl".to_string(),
            source: "class AdminUserRepo:\n    fn delete(id: Int):\n        return\n".to_string(),
        },
    ];

    let violations = source_security_violations_sdn(&files);
    assert!(violations.contains("code: SEC201"));
    assert!(violations.contains("edge: call"));
    assert!(!violations.contains("edge: import"));
}

#[test]
fn sec201_uses_hir_resolved_imports_when_modules_are_available() {
    let files = vec![
        SecuritySourceFile {
            path: "src/feature/user/service/profile.spl".to_string(),
            source: "class Profile:\n    pass\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/feature/admin/infra/admin_user_repo.spl".to_string(),
            source: "class AdminUserRepo:\n    pass\n".to_string(),
        },
    ];
    let mut user_module = hir::HirModule::new();
    user_module.imports.push(hir::HirImport {
        from_path: vec![
            "crate".to_string(),
            "feature".to_string(),
            "admin".to_string(),
            "infra".to_string(),
            "admin_user_repo".to_string(),
        ],
        items: vec![],
        is_glob: true,
        is_type_only: false,
        is_lazy: false,
    });
    let admin_module = hir::HirModule::new();

    let violations =
        simple_compiler::security::source_security_violations_sdn_with_modules(&files, &[user_module, admin_module]);
    assert!(violations.contains("code: SEC201"));
    assert!(violations.contains("edge: import"));
    assert!(violations.contains("to_layer: infra"));
}

#[test]
fn sec201_uses_hir_resolved_global_calls_when_modules_are_available() {
    let files = vec![
        SecuritySourceFile {
            path: "src/feature/user/service/profile.spl".to_string(),
            source: "class Profile:\n    pass\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/feature/admin/domain/delete.spl".to_string(),
            source: "fn admin_delete():\n    return\n".to_string(),
        },
    ];
    let mut user_module = hir::HirModule::new();
    user_module.functions.push(hir_function(
        "run",
        vec![hir::HirStmt::Expr(hir::HirExpr {
            kind: hir::HirExprKind::Call {
                func: Box::new(hir::HirExpr {
                    kind: hir::HirExprKind::Global("admin_delete".to_string()),
                    ty: hir::TypeId::I64,
                }),
                args: vec![],
            },
            ty: hir::TypeId::I64,
        })],
    ));
    let mut admin_module = hir::HirModule::new();
    admin_module.functions.push(hir_function("admin_delete", vec![]));

    let violations =
        simple_compiler::security::source_security_violations_sdn_with_modules(&files, &[user_module, admin_module]);
    assert!(violations.contains("code: SEC201"));
    assert!(violations.contains("edge: call"));
    assert!(violations.contains("to_feature: admin"));
}

#[test]
fn sec201_prefers_resolved_hir_graph_when_full_workspace_is_available() {
    let files = vec![
        SecuritySourceFile {
            path: "src/feature/user/service/profile.spl".to_string(),
            source: "class Profile:\n    fn run():\n        AdminUserRepo.delete(1)\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/feature/admin/domain/delete.spl".to_string(),
            source: "fn admin_delete():\n    return\n".to_string(),
        },
    ];
    let mut user_module = hir::HirModule::new();
    user_module.functions.push(hir_function("run", vec![]));
    let mut admin_module = hir::HirModule::new();
    admin_module.functions.push(hir_function("admin_delete", vec![]));

    let violations =
        simple_compiler::security::source_security_violations_sdn_with_modules(&files, &[user_module, admin_module]);
    assert!(!violations.contains("code: SEC201"));
}

#[test]
fn sec201_does_not_treat_type_declarations_as_call_edges() {
    let files = vec![
        SecuritySourceFile {
            path: "src/feature/admin/infra/admin_user_repo.spl".to_string(),
            source: "class AdminUserRepo:\n    fn delete():\n        return\n".to_string(),
        },
        SecuritySourceFile {
            path: "src/feature/user/domain/user.spl".to_string(),
            source: "class User:\n    pass\n".to_string(),
        },
    ];

    let violations = source_security_violations_sdn(&files);
    assert!(!violations.contains("code: SEC201"));
}

#[test]
fn reports_sec301_for_scattered_authorization_outside_security_root() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/user/service/profile.spl".to_string(),
        source: "class Profile:\n    fn delete():\n        if current_user().is_admin:\n            return\n"
            .to_string(),
    }];

    let violations = source_security_violations_sdn(&files);
    assert!(violations.contains("code: SEC301"));
    assert!(violations.contains("authorization predicate"));
}

#[test]
fn sec301_uses_hir_resolved_authorization_calls_when_modules_are_available() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/user/service/profile.spl".to_string(),
        source: "class Profile:\n    pass\n".to_string(),
    }];
    let mut module = hir::HirModule::new();
    module.functions.push(hir_function(
        "run",
        vec![hir::HirStmt::Expr(hir::HirExpr {
            kind: hir::HirExprKind::MethodCall {
                receiver: Box::new(hir::HirExpr {
                    kind: hir::HirExprKind::Global("current_user".to_string()),
                    ty: hir::TypeId::I64,
                }),
                method: "is_admin".to_string(),
                args: vec![],
                dispatch: hir::DispatchMode::Static,
                generic_args: vec![],
            },
            ty: hir::TypeId::BOOL,
        })],
    ));

    let violations = simple_compiler::security::source_security_violations_sdn_with_modules(&files, &[module]);
    assert!(violations.contains("code: SEC301"));
    assert!(violations.contains("message: resolved authorization predicate"));
    assert!(violations.contains("predicate: is_admin"));
    assert!(violations.contains("edge: resolved_call"));
}

#[test]
fn sec301_prefers_resolved_hir_when_full_workspace_is_available() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/user/service/profile.spl".to_string(),
        source: "class Profile:\n    fn show():\n        return current_user().is_admin\n".to_string(),
    }];
    let mut module = hir::HirModule::new();
    module.functions.push(hir_function("show", vec![]));

    let violations = simple_compiler::security::source_security_violations_sdn_with_modules(&files, &[module]);
    assert!(!violations.contains("code: SEC301"));
}

#[test]
fn allows_security_observation_for_ui_only_hints() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/user/service/profile.spl".to_string(),
        source: "@security_observation\nfn can_show_admin_button():\n    return current_user().is_admin\n".to_string(),
    }];

    let violations = source_security_violations_sdn(&files);
    assert!(!violations.contains("code: SEC301"));
}

#[test]
fn sec401_uses_hir_resolved_ambient_authority_calls_when_modules_are_available() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/plugin/sandbox/report.spl".to_string(),
        source: "class ReportPlugin:\n    pass\n".to_string(),
    }];
    let mut module = hir::HirModule::new();
    module.functions.push(hir_function(
        "run",
        vec![hir::HirStmt::Expr(hir::HirExpr {
            kind: hir::HirExprKind::MethodCall {
                receiver: Box::new(hir::HirExpr {
                    kind: hir::HirExprKind::Global("File".to_string()),
                    ty: hir::TypeId::I64,
                }),
                method: "open".to_string(),
                args: vec![],
                dispatch: hir::DispatchMode::Static,
                generic_args: vec![],
            },
            ty: hir::TypeId::I64,
        })],
    ));

    let violations = simple_compiler::security::source_security_violations_sdn_with_modules(&files, &[module]);
    assert!(violations.contains("code: SEC401"));
    assert!(violations.contains("message: resolved raw ambient authority API"));
    assert!(violations.contains("api: File.open"));
    assert!(violations.contains("edge: resolved_call"));
    assert!(violations.contains("trust: plugin"));
    assert!(violations.contains("runtime: sandboxed"));
    assert!(violations.contains("required: inject narrowed capability handle ReadFile or WriteFile"));
    assert!(violations.contains("replacement: ReadFile.read_text or WriteFile.write_text"));
}

#[test]
fn sec401_prefers_resolved_hir_when_full_workspace_is_available() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/plugin/sandbox/report.spl".to_string(),
        source: "class ReportPlugin:\n    fn run():\n        File.open(\"/etc/passwd\")\n".to_string(),
    }];
    let mut module = hir::HirModule::new();
    module.functions.push(hir_function("run", vec![]));

    let violations = simple_compiler::security::source_security_violations_sdn_with_modules(&files, &[module]);
    assert!(!violations.contains("code: SEC401"));
}

#[test]
fn sec401_accepts_hir_resolved_explicit_capability_handles() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/plugin/sandbox/report.spl".to_string(),
        source: "class ReportPlugin:\n    pass\n".to_string(),
    }];
    let mut module = hir::HirModule::new();
    module.functions.push(hir_function_with_params(
        "run",
        vec![capability_param("file", "ReadFile"), capability_param("env", "EnvVar")],
        vec![
            hir::HirStmt::Expr(hir::HirExpr {
                kind: hir::HirExprKind::MethodCall {
                    receiver: Box::new(hir::HirExpr {
                        kind: hir::HirExprKind::Global("File".to_string()),
                        ty: hir::TypeId::I64,
                    }),
                    method: "open".to_string(),
                    args: vec![],
                    dispatch: hir::DispatchMode::Static,
                    generic_args: vec![],
                },
                ty: hir::TypeId::I64,
            }),
            hir::HirStmt::Expr(hir::HirExpr {
                kind: hir::HirExprKind::MethodCall {
                    receiver: Box::new(hir::HirExpr {
                        kind: hir::HirExprKind::Global("Env".to_string()),
                        ty: hir::TypeId::I64,
                    }),
                    method: "get".to_string(),
                    args: vec![],
                    dispatch: hir::DispatchMode::Static,
                    generic_args: vec![],
                },
                ty: hir::TypeId::I64,
            }),
        ],
    ));

    let violations = simple_compiler::security::source_security_violations_sdn_with_modules(&files, &[module]);
    assert!(!violations.contains("code: SEC401"));
}

#[test]
fn reports_sec401_for_raw_ambient_authority_apis() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/plugin/service/report.spl".to_string(),
        source: "class ReportPlugin:\n    fn run():\n        File.open(\"/etc/passwd\")\n        Env.get(\"SECRET\")\n"
            .to_string(),
    }];

    let violations = source_security_violations_sdn(&files);
    assert!(violations.contains("code: SEC401"));
    assert!(violations.contains("File.open"));
    assert!(violations.contains("ReadFile or WriteFile"));
    assert!(violations.contains("ReadFile.read_text or WriteFile.write_text"));
    assert!(violations.contains("EnvVar"));
    assert!(violations.contains("EnvVar.get"));
}

#[test]
fn reports_sec401_for_raw_stdlib_authority_functions_in_source_fallback() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/plugin/service/report.spl".to_string(),
        source: "class ReportPlugin:\n    fn run():\n        file_read_text(\"/etc/passwd\")\n        tcp_stream_connect(\"example.com:80\")\n        process_run(\"sh\", [\"-c\", \"id\"])\n"
            .to_string(),
    }];

    let violations = source_security_violations_sdn(&files);
    assert!(violations.contains("api: file_read_text"));
    assert!(violations.contains("replacement: ReadFile.read_text"));
    assert!(violations.contains("api: tcp_stream_connect"));
    assert!(violations.contains("replacement: NetworkEndpoint.connect"));
    assert!(violations.contains("api: process_run"));
    assert!(violations.contains("replacement: ProcessSpawner.run"));
}

#[test]
fn allows_capability_replacement_methods_in_source_fallback() {
    let files = vec![SecuritySourceFile {
        path: "src/feature/plugin/service/report.spl".to_string(),
        source: "class ReportPlugin:\n    init(file: ReadFile, env: EnvVar):\n        self.file = file\n        self.env = env\n    fn run():\n        self.file.read_text(\"/reports/daily.txt\")\n        self.env.get(\"REPORT_MODE\")\n"
            .to_string(),
    }];

    let violations = source_security_violations_sdn(&files);
    assert!(!violations.contains("code: SEC401"));
}

#[test]
fn lowers_capability_policy_and_renders_manifest() {
    let module = lower(
        r#"capability ReadReports:
    resource Dir
    actions [read]
    scope path starts_with "/reports"

security gate PluginGate:
    from trust app
    to trust plugin
    grant:
        ReadReports
"#,
    );

    assert_eq!(module.capability_policies.len(), 1);
    assert_eq!(module.capability_policies[0].name, "ReadReports");
    assert!(matches!(
        &module.capability_policies[0].items[0],
        HirCapabilityItem::Rule { key, value } if key == "resource" && value == "Dir"
    ));

    let inventory = build_security_inventory(&module);
    assert!(inventory.capability_manifest_sdn.contains("ReadReports"));
    assert!(inventory.capability_manifest_sdn.contains("resource: Dir"));
    assert!(inventory.violations_sdn.contains("[]"));
}

#[test]
fn reports_unknown_gate_capability_grant() {
    let module = lower(
        r#"security gate PluginGate:
    from trust app
    to trust plugin
    grant:
        RootShell
"#,
    );

    let inventory = build_security_inventory(&module);
    assert!(inventory.violations_sdn.contains("SEC_CAPABILITY_UNKNOWN"));
    assert!(inventory.violations_sdn.contains("RootShell"));
}
