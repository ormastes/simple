# Release and Tooling Feature Expert

## Role

Maintain feature-specific process knowledge for Release and Tooling. Use this skill when work touches this feature area and keep it current as the project process produces new artifacts.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Feature Links

- [Release skill](../skill_command/skills/pipe/release/skill.md)
- [Sync skill](../skill_command/skills/pipe/impl/sync/skill.md)
- [Version](../../../VERSION)
- [Changelog](../../../CHANGELOG.md)
- [Windows SDK handover](../../../03_plan/release/1.0.0/windows_sdk_handover_2026-12-25.md): state, evidence and next steps
- `sdk-release.yml` refuses early instead of building for hours: `simple_rc_tag` must be named, the commit must hold every script the workflow runs, the tools release must hold the SDK's tools, and the named compiler must first build two small programs (`scripts/release/compiler-native-smoke.shs`)
- `simple_test_runner` holds no compiler: its source closure has a limit of 350 files (`test_runner_closure_trim_spec.spl`, `.github/workflows/cli-closure-daily.yml`). Compiler work belongs in another program, called as a process. Trace qualification is the example: [simple_trace_runner](../../../10_metrics/tracking/trace_parent_qualification.md)

## Update Rule

After research, requirements, architecture, design, implementation, verification, or release work changes this feature area, add or refresh links here so the next agent can start from the current project state.

Template: [feature_skill.md](../../template/feature_skill.md)
