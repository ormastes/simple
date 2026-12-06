# Split Release Tag Policy (`compiler-v*` / `tools-v*`) & Draft-Verify-Publish State Machine

> Verifies the M6 split GitHub release policy implemented in `src/app/release/split_release_policy_v1.spl`: 1. Strict tag-family parsing and validation for independent `compiler-vX.Y.Z`, `compiler-vX.Y.Z-rc.N`, `tools-vX.Y.Z`, and `tools-vX.Y.Z-rc.N` tags. 2. Tools-to-compiler immutable binding validation enforcing exact compiler digest, runtime ABI compatibility, valid tag family/channel rules, and zero failed required tools. 3. Compiler promotion coupling ensuring a failed downstream tool blocks stable `compiler-vX.Y.Z` promotion (`BLOCKED_BY_FAILED_TOOL`) while RC `compiler-vX.Y.Z-rc.N` records explicit warnings (`ADMITTED_RC_WITH_TOOL_WARNINGS`) without silently hiding the failure. 4. Fail-closed draft-verify-publish state machine supporting clean publication, idempotent retry of an interrupted matching draft, no-op on already-published identical bytes, and hard rejection of draft or published tag digest conflicts. 5. Canonical `simple-split-release-manifest/1` SDN manifest serialization.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Split Release Tag Policy (`compiler-v*` / `tools-v*`) & Draft-Verify-Publish State Machine

Verifies the M6 split GitHub release policy implemented in `src/app/release/split_release_policy_v1.spl`: 1. Strict tag-family parsing and validation for independent `compiler-vX.Y.Z`, `compiler-vX.Y.Z-rc.N`, `tools-vX.Y.Z`, and `tools-vX.Y.Z-rc.N` tags. 2. Tools-to-compiler immutable binding validation enforcing exact compiler digest, runtime ABI compatibility, valid tag family/channel rules, and zero failed required tools. 3. Compiler promotion coupling ensuring a failed downstream tool blocks stable `compiler-vX.Y.Z` promotion (`BLOCKED_BY_FAILED_TOOL`) while RC `compiler-vX.Y.Z-rc.N` records explicit warnings (`ADMITTED_RC_WITH_TOOL_WARNINGS`) without silently hiding the failure. 4. Fail-closed draft-verify-publish state machine supporting clean publication, idempotent retry of an interrupted matching draft, no-op on already-published identical bytes, and hard rejection of draft or published tag digest conflicts. 5. Canonical `simple-split-release-manifest/1` SDN manifest serialization.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #BOOT-M6 |
| Category | Release Engineering & Split Publication Policy |
| Status | Active |
| Requirements | doc/03_plan/infra/bootstrap/bootstrap_redesign_and_github_release_plan_2026-12-06.md |
| Plan | doc/03_plan/infra/bootstrap/bootstrap_redesign_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md |
| Research | N/A |
| Source | `test/03_system/app/release/feature/split_release_tag_policy_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies the M6 split GitHub release policy implemented in
`src/app/release/split_release_policy_v1.spl`:
1. Strict tag-family parsing and validation for independent `compiler-vX.Y.Z`,
   `compiler-vX.Y.Z-rc.N`, `tools-vX.Y.Z`, and `tools-vX.Y.Z-rc.N` tags.
2. Tools-to-compiler immutable binding validation enforcing exact compiler
   digest, runtime ABI compatibility, valid tag family/channel rules, and zero
   failed required tools.
3. Compiler promotion coupling ensuring a failed downstream tool blocks stable
   `compiler-vX.Y.Z` promotion (`BLOCKED_BY_FAILED_TOOL`) while RC
   `compiler-vX.Y.Z-rc.N` records explicit warnings
   (`ADMITTED_RC_WITH_TOOL_WARNINGS`) without silently hiding the failure.
4. Fail-closed draft-verify-publish state machine supporting clean publication,
   idempotent retry of an interrupted matching draft, no-op on already-published
   identical bytes, and hard rejection of draft or published tag digest conflicts.
5. Canonical `simple-split-release-manifest/1` SDN manifest serialization.

## Syntax
```simple
use app.release.split_release_policy_v1.{
    SPLIT_RELEASE_MANIFEST_SCHEMA_V1,
    SplitReleaseTagV1,
    ToolsReleaseBindingV1,
    SplitReleasePublishStateV1,
    SplitReleaseManifestV1,
    parse_split_release_tag_v1,
    validate_tools_compiler_binding_v1,
    evaluate_compiler_promotion_v1,
    evaluate_draft_publish_step_v1,
    render_split_release_manifest_sdn_v1
}
```

## Operator workflow
```bash
SIMPLE_LIB=src bin/simple test test/03_system/app/release/feature/split_release_tag_policy_spec.spl --mode=interpreter
```

## Compatibility and limitations
Evaluates pure-Simple policy transitions and SDN manifest formatting in memory
using disposable test tags (`compiler-v0.0.0-rc.1`, `tools-v0.0.0-rc.1`) without
mutating Git refs or GitHub releases.

## Scenarios

### Split release tag policy and draft-verify-publish state machine

#### compiler-v* and tools-v* tag-family parsing

#### accepts valid stable and RC tags across compiler and tools families

- Parse disposable RC compiler and tools tags
   - Expected: comp_rc.valid is true
   - Expected: comp_rc.family equals `compiler`
   - Expected: comp_rc.channel equals `rc`
   - Expected: comp_rc.major equals `0`
   - Expected: comp_rc.minor equals `0`
   - Expected: comp_rc.patch equals `0`
   - Expected: comp_rc.rc_num equals `1`
   - Expected: comp_rc.reason equals ``
   - Expected: tools_rc.valid is true
   - Expected: tools_rc.family equals `tools`
   - Expected: tools_rc.channel equals `rc`
   - Expected: tools_rc.major equals `0`
   - Expected: tools_rc.minor equals `0`
   - Expected: tools_rc.patch equals `0`
   - Expected: tools_rc.rc_num equals `1`
- Parse stable compiler and tools tags and multi-digit RC tag
   - Expected: comp_stable.valid is true
   - Expected: comp_stable.family equals `compiler`
   - Expected: comp_stable.channel equals `stable`
   - Expected: comp_stable.major equals `1`
   - Expected: comp_stable.minor equals `0`
   - Expected: comp_stable.patch equals `0`
   - Expected: comp_stable.rc_num equals `0`
   - Expected: tools_stable.valid is true
   - Expected: tools_stable.family equals `tools`
   - Expected: tools_stable.channel equals `stable`
   - Expected: tools_stable.major equals `1`
   - Expected: tools_stable.minor equals `2`
   - Expected: tools_stable.patch equals `3`
   - Expected: tools_stable.rc_num equals `0`
   - Expected: comp_rc80.valid is true
   - Expected: comp_rc80.rc_num equals `80`


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse disposable RC compiler and tools tags")
val comp_rc = parse_split_release_tag_v1("compiler-v0.0.0-rc.1")
expect(comp_rc.valid).to_equal(true)
expect(comp_rc.family).to_equal("compiler")
expect(comp_rc.channel).to_equal("rc")
expect(comp_rc.major).to_equal(0)
expect(comp_rc.minor).to_equal(0)
expect(comp_rc.patch).to_equal(0)
expect(comp_rc.rc_num).to_equal(1)
expect(comp_rc.reason).to_equal("")

val tools_rc = parse_split_release_tag_v1("tools-v0.0.0-rc.1")
expect(tools_rc.valid).to_equal(true)
expect(tools_rc.family).to_equal("tools")
expect(tools_rc.channel).to_equal("rc")
expect(tools_rc.major).to_equal(0)
expect(tools_rc.minor).to_equal(0)
expect(tools_rc.patch).to_equal(0)
expect(tools_rc.rc_num).to_equal(1)

step("Parse stable compiler and tools tags and multi-digit RC tag")
val comp_stable = parse_split_release_tag_v1("compiler-v1.0.0")
expect(comp_stable.valid).to_equal(true)
expect(comp_stable.family).to_equal("compiler")
expect(comp_stable.channel).to_equal("stable")
expect(comp_stable.major).to_equal(1)
expect(comp_stable.minor).to_equal(0)
expect(comp_stable.patch).to_equal(0)
expect(comp_stable.rc_num).to_equal(0)

val tools_stable = parse_split_release_tag_v1("tools-v1.2.3")
expect(tools_stable.valid).to_equal(true)
expect(tools_stable.family).to_equal("tools")
expect(tools_stable.channel).to_equal("stable")
expect(tools_stable.major).to_equal(1)
expect(tools_stable.minor).to_equal(2)
expect(tools_stable.patch).to_equal(3)
expect(tools_stable.rc_num).to_equal(0)

val comp_rc80 = parse_split_release_tag_v1("compiler-v1.0.0-rc.80")
expect(comp_rc80.valid).to_equal(true)
expect(comp_rc80.rc_num).to_equal(80)
```

</details>

#### rejects empty, unknown-prefix, non-ASCII-digit, and malformed tags

- Reject empty tag, legacy unprefixed tag, and unknown product prefix
   - Expected: empty_tag.valid is false
   - Expected: legacy_tag.valid is false
   - Expected: unknown_prefix.valid is false
- Reject missing 'v', truncated semver, leading zeros, and non-digit components
   - Expected: parse_split_release_tag_v1("compiler-1.0.0").valid is false
   - Expected: parse_split_release_tag_v1("compiler-v1.0").valid is false
   - Expected: parse_split_release_tag_v1("tools-v1.0.0.1").valid is false
   - Expected: parse_split_release_tag_v1("compiler-v01.0.0").valid is false
   - Expected: parse_split_release_tag_v1("tools-v1.a.0").valid is false
   - Expected: parse_split_release_tag_v1(" compiler-v1.0.0").valid is false
- Reject malformed or unsupported prerelease suffixes
   - Expected: parse_split_release_tag_v1("compiler-v1.0.0-beta.1").valid is false
   - Expected: parse_split_release_tag_v1("compiler-v1.0.0-rc.").valid is false
   - Expected: parse_split_release_tag_v1("compiler-v1.0.0-rc.0").valid is false
   - Expected: parse_split_release_tag_v1("tools-v1.0.0-rc.01").valid is false
   - Expected: parse_split_release_tag_v1("tools-v1.0.0-rc.1-extra").valid is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject empty tag, legacy unprefixed tag, and unknown product prefix")
val empty_tag = parse_split_release_tag_v1("")
expect(empty_tag.valid).to_equal(false)
expect(empty_tag.reason).to_contain("empty")

val legacy_tag = parse_split_release_tag_v1("v1.0.0")
expect(legacy_tag.valid).to_equal(false)

val unknown_prefix = parse_split_release_tag_v1("sdk-v1.0.0")
expect(unknown_prefix.valid).to_equal(false)

step("Reject missing 'v', truncated semver, leading zeros, and non-digit components")
expect(parse_split_release_tag_v1("compiler-1.0.0").valid).to_equal(false)
expect(parse_split_release_tag_v1("compiler-v1.0").valid).to_equal(false)
expect(parse_split_release_tag_v1("tools-v1.0.0.1").valid).to_equal(false)
expect(parse_split_release_tag_v1("compiler-v01.0.0").valid).to_equal(false)
expect(parse_split_release_tag_v1("tools-v1.a.0").valid).to_equal(false)
expect(parse_split_release_tag_v1(" compiler-v1.0.0").valid).to_equal(false)

step("Reject malformed or unsupported prerelease suffixes")
expect(parse_split_release_tag_v1("compiler-v1.0.0-beta.1").valid).to_equal(false)
expect(parse_split_release_tag_v1("compiler-v1.0.0-rc.").valid).to_equal(false)
expect(parse_split_release_tag_v1("compiler-v1.0.0-rc.0").valid).to_equal(false)
expect(parse_split_release_tag_v1("tools-v1.0.0-rc.01").valid).to_equal(false)
expect(parse_split_release_tag_v1("tools-v1.0.0-rc.1-extra").valid).to_equal(false)
```

</details>

#### tools manifest compiler-digest and runtime ABI binding

#### admits exact compiler digest and runtime ABI match and fails closed on mismatch or failed tools

- Admit disposable RC tools binding against exact compiler digest and runtime ABI
   - Expected: rc_decision.admitted is true
   - Expected: rc_decision.code equals `ADMITTED`
   - Expected: rc_decision.reasons.len() equals `0`
- Reject stale compiler digest mismatch fail-closed
   - Expected: stale_decision.admitted is false
   - Expected: stale_decision.code equals `COMPILER_DIGEST_MISMATCH`
- Reject runtime ABI mismatch fail-closed
   - Expected: abi_decision.admitted is false
   - Expected: abi_decision.code equals `RUNTIME_ABI_MISMATCH`
- Reject non-tools tag and stable tools bound to RC compiler
   - Expected: family_decision.admitted is false
   - Expected: family_decision.code equals `INVALID_TAG`
   - Expected: stable_rc_decision.admitted is false
   - Expected: stable_rc_decision.code equals `INVALID_TAG`
- Reject tools release when any required tool failed qualification
   - Expected: fail_decision.admitted is false
   - Expected: fail_decision.code equals `TOOL_QUALIFICATION_FAILED`
   - Expected: fail_decision.failed_tools equals `["simple-lsp-mcp"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 74 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit disposable RC tools binding against exact compiler digest and runtime ABI")
val expected_digest = "sha256:compiler-abc123def456"
val expected_abi = "simple-rt-abi-v1-gnu"
val good_rc = _make_tools_binding(
    "tools-v0.0.0-rc.1",
    "compiler-v0.0.0-rc.1",
    expected_digest,
    expected_abi,
    []
)
val rc_decision = validate_tools_compiler_binding_v1(good_rc, expected_digest, expected_abi)
expect(rc_decision.admitted).to_equal(true)
expect(rc_decision.code).to_equal("ADMITTED")
expect(rc_decision.reasons.len()).to_equal(0)

step("Reject stale compiler digest mismatch fail-closed")
val stale_digest = _make_tools_binding(
    "tools-v0.0.0-rc.1",
    "compiler-v0.0.0-rc.1",
    "sha256:compiler-stale-999",
    expected_abi,
    []
)
val stale_decision = validate_tools_compiler_binding_v1(stale_digest, expected_digest, expected_abi)
expect(stale_decision.admitted).to_equal(false)
expect(stale_decision.code).to_equal("COMPILER_DIGEST_MISMATCH")

step("Reject runtime ABI mismatch fail-closed")
val bad_abi = _make_tools_binding(
    "tools-v0.0.0-rc.1",
    "compiler-v0.0.0-rc.1",
    expected_digest,
    "simple-rt-abi-v0-legacy",
    []
)
val abi_decision = validate_tools_compiler_binding_v1(bad_abi, expected_digest, expected_abi)
expect(abi_decision.admitted).to_equal(false)
expect(abi_decision.code).to_equal("RUNTIME_ABI_MISMATCH")

step("Reject non-tools tag and stable tools bound to RC compiler")
val wrong_family = _make_tools_binding(
    "compiler-v0.0.0-rc.1",
    "compiler-v0.0.0-rc.1",
    expected_digest,
    expected_abi,
    []
)
val family_decision = validate_tools_compiler_binding_v1(wrong_family, expected_digest, expected_abi)
expect(family_decision.admitted).to_equal(false)
expect(family_decision.code).to_equal("INVALID_TAG")

val stable_on_rc = _make_tools_binding(
    "tools-v1.2.0",
    "compiler-v1.0.0-rc.80",
    expected_digest,
    expected_abi,
    []
)
val stable_rc_decision = validate_tools_compiler_binding_v1(stable_on_rc, expected_digest, expected_abi)
expect(stable_rc_decision.admitted).to_equal(false)
expect(stable_rc_decision.code).to_equal("INVALID_TAG")

step("Reject tools release when any required tool failed qualification")
val failed_tool = _make_tools_binding(
    "tools-v0.0.0-rc.1",
    "compiler-v0.0.0-rc.1",
    expected_digest,
    expected_abi,
    ["simple-lsp-mcp"]
)
val fail_decision = validate_tools_compiler_binding_v1(failed_tool, expected_digest, expected_abi)
expect(fail_decision.admitted).to_equal(false)
expect(fail_decision.code).to_equal("TOOL_QUALIFICATION_FAILED")
expect(fail_decision.failed_tools).to_equal(["simple-lsp-mcp"])
```

</details>

#### compiler promotion coupling with downstream tools matrix

#### blocks stable compiler promotion on failed tool while surfacing explicit warnings on RC

- Block stable compiler-v1.0.0 promotion when a downstream tool fails
   - Expected: stable_blocked.admitted is false
   - Expected: stable_blocked.code equals `BLOCKED_BY_FAILED_TOOL`
   - Expected: stable_blocked.failed_tools equals `["simple-lsp-mcp"]`
- Admit RC compiler-v1.0.0-rc.80 with explicit tool warnings and preserved failed_tools list
   - Expected: rc_warn.admitted is true
   - Expected: rc_warn.code equals `ADMITTED_RC_WITH_TOOL_WARNINGS`
   - Expected: rc_warn.failed_tools equals `["simple-lsp-mcp"]`
- Admit stable compiler-v1.0.0 when downstream tools matrix passes cleanly
   - Expected: stable_pass.admitted is true
   - Expected: stable_pass.code equals `ADMITTED`
   - Expected: stable_pass.failed_tools.len() equals `0`
- Reject tools-v* tag or empty compiler digest on compiler promotion gate
   - Expected: wrong_tag.admitted is false
   - Expected: wrong_tag.code equals `INVALID_TAG`
   - Expected: empty_digest.admitted is false
   - Expected: empty_digest.code equals `MISSING_COMPILER_DIGEST`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val digest = "sha256:compiler-release-001"

step("Block stable compiler-v1.0.0 promotion when a downstream tool fails")
val stable_blocked = evaluate_compiler_promotion_v1(
    "compiler-v1.0.0",
    digest,
    false,
    ["simple-lsp-mcp"]
)
expect(stable_blocked.admitted).to_equal(false)
expect(stable_blocked.code).to_equal("BLOCKED_BY_FAILED_TOOL")
expect(stable_blocked.failed_tools).to_equal(["simple-lsp-mcp"])
expect(stable_blocked.reasons.len()).to_be_greater_than(0)

step("Admit RC compiler-v1.0.0-rc.80 with explicit tool warnings and preserved failed_tools list")
val rc_warn = evaluate_compiler_promotion_v1(
    "compiler-v1.0.0-rc.80",
    digest,
    false,
    ["simple-lsp-mcp"]
)
expect(rc_warn.admitted).to_equal(true)
expect(rc_warn.code).to_equal("ADMITTED_RC_WITH_TOOL_WARNINGS")
expect(rc_warn.failed_tools).to_equal(["simple-lsp-mcp"])
expect(rc_warn.warnings.len()).to_be_greater_than(0)
expect(rc_warn.warnings[0]).to_contain("simple-lsp-mcp")

step("Admit stable compiler-v1.0.0 when downstream tools matrix passes cleanly")
val stable_pass = evaluate_compiler_promotion_v1("compiler-v1.0.0", digest, true, [])
expect(stable_pass.admitted).to_equal(true)
expect(stable_pass.code).to_equal("ADMITTED")
expect(stable_pass.failed_tools.len()).to_equal(0)

step("Reject tools-v* tag or empty compiler digest on compiler promotion gate")
val wrong_tag = evaluate_compiler_promotion_v1("tools-v1.0.0", digest, true, [])
expect(wrong_tag.admitted).to_equal(false)
expect(wrong_tag.code).to_equal("INVALID_TAG")

val empty_digest = evaluate_compiler_promotion_v1("compiler-v1.0.0", "", true, [])
expect(empty_digest.admitted).to_equal(false)
expect(empty_digest.code).to_equal("MISSING_COMPILER_DIGEST")
```

</details>

#### draft-verify-publish state machine

#### handles clean publish, draft retry, digest conflicts, and immutable published tags

- Transition clean verified tag from none to CREATE_DRAFT_AND_PUBLISH
   - Expected: clean_pub.admitted is true
   - Expected: clean_pub.code equals `CREATE_DRAFT_AND_PUBLISH`
- Hold unverified candidate in draft via CREATE_DRAFT_ONLY
   - Expected: draft_only.admitted is true
   - Expected: draft_only.code equals `CREATE_DRAFT_ONLY`
- Resume interrupted draft with identical digest via RESUME_DRAFT_AND_PUBLISH
   - Expected: resume_pub.admitted is true
   - Expected: resume_pub.code equals `RESUME_DRAFT_AND_PUBLISH`
- Reject draft overwrite with different digest via TAG_DIGEST_CONFLICT
   - Expected: draft_conflict.admitted is false
   - Expected: draft_conflict.code equals `TAG_DIGEST_CONFLICT`
- Treat already-published identical digest as idempotent ALREADY_PUBLISHED_NOOP
   - Expected: pub_noop.admitted is true
   - Expected: pub_noop.code equals `ALREADY_PUBLISHED_NOOP`
- Reject republishing an existing published tag with different digest via IMMUTABLE_TAG_CONFLICT
   - Expected: pub_conflict.admitted is false
   - Expected: pub_conflict.code equals `IMMUTABLE_TAG_CONFLICT`
- Enforce allow_prerelease_only gate against stable tags
   - Expected: stable_blocked.admitted is false
   - Expected: stable_blocked.code equals `PRERELEASE_CHANNEL_REQUIRED`


<details>
<summary>Executable SSpec</summary>

Runnable source: 93 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val digest_a = "sha256:candidate-digest-aaa"
val digest_b = "sha256:candidate-digest-bbb"

step("Transition clean verified tag from none to CREATE_DRAFT_AND_PUBLISH")
val clean_pub = evaluate_draft_publish_step_v1(SplitReleasePublishStateV1(
    tag: "compiler-v0.0.0-rc.1",
    source_commit: "0644d43c9b3",
    existing_state: "none",
    existing_digest: "",
    candidate_digest: digest_a,
    all_assets_verified: true,
    allow_prerelease_only: true
))
expect(clean_pub.admitted).to_equal(true)
expect(clean_pub.code).to_equal("CREATE_DRAFT_AND_PUBLISH")

step("Hold unverified candidate in draft via CREATE_DRAFT_ONLY")
val draft_only = evaluate_draft_publish_step_v1(SplitReleasePublishStateV1(
    tag: "tools-v0.0.0-rc.1",
    source_commit: "0644d43c9b3",
    existing_state: "none",
    existing_digest: "",
    candidate_digest: digest_a,
    all_assets_verified: false,
    allow_prerelease_only: true
))
expect(draft_only.admitted).to_equal(true)
expect(draft_only.code).to_equal("CREATE_DRAFT_ONLY")

step("Resume interrupted draft with identical digest via RESUME_DRAFT_AND_PUBLISH")
val resume_pub = evaluate_draft_publish_step_v1(SplitReleasePublishStateV1(
    tag: "compiler-v0.0.0-rc.1",
    source_commit: "0644d43c9b3",
    existing_state: "draft",
    existing_digest: digest_a,
    candidate_digest: digest_a,
    all_assets_verified: true,
    allow_prerelease_only: true
))
expect(resume_pub.admitted).to_equal(true)
expect(resume_pub.code).to_equal("RESUME_DRAFT_AND_PUBLISH")

step("Reject draft overwrite with different digest via TAG_DIGEST_CONFLICT")
val draft_conflict = evaluate_draft_publish_step_v1(SplitReleasePublishStateV1(
    tag: "compiler-v0.0.0-rc.1",
    source_commit: "0644d43c9b3",
    existing_state: "draft",
    existing_digest: digest_a,
    candidate_digest: digest_b,
    all_assets_verified: true,
    allow_prerelease_only: true
))
expect(draft_conflict.admitted).to_equal(false)
expect(draft_conflict.code).to_equal("TAG_DIGEST_CONFLICT")

step("Treat already-published identical digest as idempotent ALREADY_PUBLISHED_NOOP")
val pub_noop = evaluate_draft_publish_step_v1(SplitReleasePublishStateV1(
    tag: "compiler-v1.0.0",
    source_commit: "0644d43c9b3",
    existing_state: "published",
    existing_digest: digest_a,
    candidate_digest: digest_a,
    all_assets_verified: true,
    allow_prerelease_only: false
))
expect(pub_noop.admitted).to_equal(true)
expect(pub_noop.code).to_equal("ALREADY_PUBLISHED_NOOP")

step("Reject republishing an existing published tag with different digest via IMMUTABLE_TAG_CONFLICT")
val pub_conflict = evaluate_draft_publish_step_v1(SplitReleasePublishStateV1(
    tag: "compiler-v1.0.0",
    source_commit: "0644d43c9b3",
    existing_state: "published",
    existing_digest: digest_a,
    candidate_digest: digest_b,
    all_assets_verified: true,
    allow_prerelease_only: false
))
expect(pub_conflict.admitted).to_equal(false)
expect(pub_conflict.code).to_equal("IMMUTABLE_TAG_CONFLICT")

step("Enforce allow_prerelease_only gate against stable tags")
val stable_blocked = evaluate_draft_publish_step_v1(SplitReleasePublishStateV1(
    tag: "compiler-v1.0.0",
    source_commit: "0644d43c9b3",
    existing_state: "none",
    existing_digest: "",
    candidate_digest: digest_a,
    all_assets_verified: true,
    allow_prerelease_only: true
))
expect(stable_blocked.admitted).to_equal(false)
expect(stable_blocked.code).to_equal("PRERELEASE_CHANNEL_REQUIRED")
```

</details>

#### canonical SDN manifest rendering

#### renders simple-split-release-manifest/1 SDN with full binding metadata

- Render a canonical split release manifest SDN for tools-v0.0.0-rc.1
- Verify schema header, tag classification, digest bindings, and SDN list encoding


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Render a canonical split release manifest SDN for tools-v0.0.0-rc.1")
val manifest = SplitReleaseManifestV1(
    schema: SPLIT_RELEASE_MANIFEST_SCHEMA_V1,
    tag: "tools-v0.0.0-rc.1",
    source_commit: "0644d43c9b3",
    artifact_digest: "sha256:tools-bundle-111",
    compiler_tag: "compiler-v0.0.0-rc.1",
    compiler_digest: "sha256:compiler-bundle-222",
    runtime_abi: "simple-rt-abi-v1-gnu",
    target_triples: ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"],
    tool_names: ["simple-build", "simple-test"],
    failed_tools: [],
    asset_digests: ["sha256:tools-linux-x64-111"],
    publish_action: DECISION_CREATE_DRAFT_AND_PUBLISH,
    admitted: true
)
val sdn = render_split_release_manifest_sdn_v1(manifest)

step("Verify schema header, tag classification, digest bindings, and SDN list encoding")
expect(sdn).to_contain("schema: simple-split-release-manifest/1")
expect(sdn).to_contain("tag: \"tools-v0.0.0-rc.1\"")
expect(sdn).to_contain("product_family: \"tools\"")
expect(sdn).to_contain("channel: \"rc\"")
expect(sdn).to_contain("compiler_tag: \"compiler-v0.0.0-rc.1\"")
expect(sdn).to_contain("compiler_digest: \"sha256:compiler-bundle-222\"")
expect(sdn).to_contain("runtime_abi: \"simple-rt-abi-v1-gnu\"")
expect(sdn).to_contain("publish_action: \"CREATE_DRAFT_AND_PUBLISH\"")
expect(sdn).to_contain("admitted: true")
expect(sdn).to_contain("failed_tools: []")
expect(sdn).to_contain("- \"x86_64-unknown-linux-gnu\"")
expect(sdn).to_contain("- \"simple-build\"")
expect(sdn).to_contain("- \"sha256:tools-linux-x64-111\"")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/03_plan/infra/bootstrap/bootstrap_redesign_and_github_release_plan_2026-12-06.md`
- **Plan:** `doc/03_plan/infra/bootstrap/bootstrap_redesign_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md`


</details>
