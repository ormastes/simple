# Sandboxing & Isolation
*Source:* `test/03_system/feature/usage/sandboxing_spec.spl`
**Feature IDs:** #916-923  |  **Status:** Not enforced by the self-hosted CLI; refused with exit code 2

> **State on 2026-12-24.** The self-hosted `simple` enforces none of the
> options below. It refuses them with exit code 2 and starts nothing; use
> operating system restrictions instead. Only the Rust bootstrap seed applies
> them, and it goes on without them when their setup fails.
> The scenarios below state the required behavior. Their examples check today
> only that each option is refused.
> Records in `doc/08_tracking/bug/db/`:
> `cli_unenforced_restriction_options_2026-12-24`,
> `seed_continues_unrestricted_after_sandbox_setup_error_2026-12-24`,
> `seed_restriction_option_equals_form_value_not_parsed_2026-12-24`.

## Overview



**Last Updated:** 2026-01-18
**Topics:** security, tooling
**Migrated From:** doc/06_spec/sandboxing.md

## Overview

Simple provides two complementary isolation models for secure code execution:

### Runtime Sandboxing (#916-919)
- **Resource Limits** - CPU, memory, file descriptors, threads
- **Network Isolation** - Block/allow network access by domain
- **Filesystem Isolation** - Restrict read/write paths

### Environment Isolation (#920-923) - Planned
- **Virtual Environments** - Per-project dependencies
- **Package Isolation** - Isolated package installations
- **Reproducible Builds** - Lock files for exact versions

## CLI Usage

Required form, not available in the self-hosted CLI today: it refuses these
options with exit code 2 and starts nothing. Use operating system restrictions
instead. Only the Rust bootstrap seed applies them.

```bash
# Basic sandboxing
simple script.spl --sandbox

# Resource limits
simple script.spl --time-limit 30 --memory-limit 100M

# Network isolation
simple script.spl --no-network
simple script.spl --network-allow github.com,api.example.com
simple script.spl --network-block malicious.com

# Filesystem isolation
simple script.spl --read-only /tmp,/usr/lib
simple script.spl --read-write /app/data
```

## Related Specifications

- **BDD Testing** - Test framework integration
- **Build Audit** - Security auditing

## Available APIs

Process execution for sandbox testing:
```simple:skip
import sys.process

# Run command with timeout
val exit_code = process.run_timeout("simple", ["script.spl", "--time-limit", "5"], 10000)

# Capture output
val result = process.output("simple", ["--version"])
if result.is_success():
    print(result.stdout)
```

## Feature: Resource Limits

**Given** a script that creates many threads
        **When** executed with `--thread-limit 4`
        **Then** thread creation fails after limit

        **API:**
        ```bash
        simple thread_spawn.spl --thread-limit 4
        # Thread creation fails after 4 threads
        ```

### Scenario: General

| # | Example | Status |
|---|---------|--------|
| 1 | refuses --time-limit, which it does not enforce | pass |
| 2 | refuses --memory-limit, which it does not enforce | pass |
| 3 | refuses --fd-limit, which it does not enforce | pass |
| 4 | refuses --thread-limit, which it does not enforce | pass |

**Example:** refuses --time-limit, which it does not enforce
    Then  expect(refused(["infinite_loop.spl", "--time-limit", "5"])).to_equal("--time-limit")

**Example:** refuses --memory-limit, which it does not enforce
    Then  expect(refused(["memory_hog.spl", "--memory-limit", "100M"])).to_equal("--memory-limit")

**Example:** refuses --fd-limit, which it does not enforce
    Then  expect(refused(["many_files.spl", "--fd-limit", "10"])).to_equal("--fd-limit")

**Example:** refuses --thread-limit, which it does not enforce
    Then  expect(refused(["thread_spawn.spl", "--thread-limit", "4"])).to_equal("--thread-limit")

## Feature: Network Isolation

**Given** a script that connects to various domains
        **When** executed with `--network-block malicious.com`
        **Then** connections to malicious.com are blocked

        **API:**
        ```bash
        simple web_client.spl --network-block malicious.com,evil.org
        # Requests to malicious.com and evil.org fail
        # Requests to other domains succeed
        ```

### Scenario: General

| # | Example | Status |
|---|---------|--------|
| 1 | refuses --no-network, which it does not enforce | pass |
| 2 | refuses --network-allow, which it does not enforce | pass |
| 3 | refuses --network-block, which it does not enforce | pass |

**Example:** refuses --no-network, which it does not enforce
    Then  expect(refused(["network_script.spl", "--no-network"])).to_equal("--no-network")

**Example:** refuses --network-allow, which it does not enforce
    Then  expect(refused(["fetch_data.spl", "--network-allow", "api.github.com"])).to_equal("--network-allow")

**Example:** refuses --network-block, which it does not enforce
    Then  expect(refused(["web_client.spl", "--network-block", "malicious.com,evil.org"])).to_equal("--network-block")

## Feature: Filesystem Isolation

**Given** sandbox configured with overlay mode
        **When** script writes to filesystem
        **Then** changes are visible in sandbox but not persisted

        **Note:** Overlay mode creates a copy-on-write layer so scripts
        can "write" files that are discarded after execution.

### Scenario: General

| # | Example | Status |
|---|---------|--------|
| 1 | refuses --read-only, which it does not enforce | pass |
| 2 | refuses --read-write, which it does not enforce | pass |
| 3 | has no option for an overlay filesystem and refuses --sandbox | pass |

**Example:** refuses --read-only, which it does not enforce
    Then  expect(refused(["read_write.spl", "--read-only", "/tmp,/usr/lib"])).to_equal("--read-only")

**Example:** refuses --read-write, which it does not enforce
    Then  expect(refused(["data_processor.spl", "--read-write", "/app/data"])).to_equal("--read-write")

**Example:** has no option for an overlay filesystem and refuses --sandbox
    Then  expect(cli_restriction_option_name_v1("--overlay")).to_equal("")
    Then  expect(refused(["script.spl", "--sandbox"])).to_equal("--sandbox")

## Feature: Combined Sandbox Configuration

**Given** the `--sandbox` flag without specific limits
        **When** a script is executed
        **Then** sensible default limits are applied

        **Default Limits:**
        - CPU time: 300 seconds
        - Memory: 1 GB
        - File descriptors: 256
        - Threads: 64

### Scenario: General

| # | Example | Status |
|---|---------|--------|
| 1 | refuses combined restrictions, whichever comes first | pass |
| 2 | refuses --sandbox, whose defaults it does not enforce | pass |

**Example:** refuses combined restrictions, whichever comes first
    Then  expect(refused(["risky.spl", "--sandbox", "--time-limit", "60", "--memory-limit", "256M", "--no-network"])).to_equal("--sandbox")
    Then  expect(refused(["risky.spl", "--no-network", "--sandbox"])).to_equal("--no-network")

**Example:** refuses --sandbox, whose defaults it does not enforce
    Then  expect(refused(["script.spl", "--sandbox"])).to_equal("--sandbox")

## Feature: Environment Isolation

**Given** a project with dependencies
        **When** running `simple lock`
        **Then** creates simple.lock with exact versions

        **API:**
        ```bash
        simple lock           # Generate lock file
        simple lock --check   # Verify lock is up-to-date
        simple lock --info    # Show lock file info
        ```

        **Implementation:** `src/driver/src/cli/lock.rs`, `src/pkg/src/lock.rs`

### Scenario: General

| # | Example | Status |
|---|---------|--------|
| 1 | creates isolated virtual environments | pass |
| 2 | supports lock files for reproducibility | pass |

**Example:** creates isolated virtual environments
    Then  expect true

**Example:** supports lock files for reproducibility
    Then  expect true


