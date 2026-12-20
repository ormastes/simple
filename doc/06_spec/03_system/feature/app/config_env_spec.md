# Configuration and Environment Access

> Read PATH and distinguish absent environment keys from defaults. Load a typed SDN configuration from a fixture.

<!-- sdn-diagram:id=config_env_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=config_env_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

config_env_spec
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=config_env_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Configuration and Environment Access

Read PATH and distinguish absent environment keys from defaults. Load a typed SDN configuration from a fixture.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Implemented |
| Source | `test/03_system/feature/app/config_env_spec.spl` |
| Updated | 2026-12-14 |
| Evidence | Compiler-library interpreter |

## Overview

Read PATH and distinguish absent environment keys from defaults. Load a typed SDN configuration from a fixture.

Run from the repository root with PATH set and SIMPLE_CONFIG_ENV_SPEC_ABSENT_0B5A8E unset.
The SDN fixture supplies a text profile and an integer worker count.

## Scenarios

```simple
use std.spec.*
use std.io_runtime.{env_get, env_get_opt, env_get_or, file_read}
use std.sdn.{parse}

describe "Configuration and Environment Access":
    context "Environment variables":
        it "reads environment variables":
            val path = env_get("PATH")
            expect(path.len()).to_be_greater_than(0)
            expect(env_get_or("PATH", "unused")).to_equal(path)

    context "SDN configuration files":
        it "parses SDN configuration format":
            val source = file_read("test/fixtures/config_env/application.sdn")
            match parse(source):
                case Ok(config):
                    expect(config.get("profile").unwrap().as_str().unwrap()).to_equal("offline")
                    expect(config.get("workers").unwrap().as_i64().unwrap()).to_equal(7)
                case Err(error):
                    fail("Configuration parse failed: {error}")

    context "Missing configuration":
        it "handles missing environment variables gracefully":
            val key = "SIMPLE_CONFIG_ENV_SPEC_ABSENT_0B5A8E"
            expect(env_get_opt(key)).to_be_nil()
            expect(env_get(key)).to_equal("")

    context "Configuration defaults":
        it "provides default values for missing settings":
            val key = "SIMPLE_CONFIG_ENV_SPEC_ABSENT_0B5A8E"
            expect(env_get_or(key, "local")).to_equal("local")
            expect(env_get_or(key, "remote")).to_equal("remote")
```

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
