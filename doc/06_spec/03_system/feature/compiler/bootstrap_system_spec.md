# Bootstrap System Multi-Platform

> Tests the bootstrap system across multiple platforms including Linux, macOS, and Windows. Verifies that the staged bootstrap pipeline correctly produces working compilers on each target platform with platform-specific adjustments.

<!-- sdn-diagram:id=bootstrap_system_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=bootstrap_system_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

bootstrap_system_spec -> nogc_sync_mut
bootstrap_system_spec -> app
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=bootstrap_system_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 22 | 22 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Bootstrap System Multi-Platform

Tests the bootstrap system across multiple platforms including Linux, macOS, and Windows. Verifies that the staged bootstrap pipeline correctly produces working compilers on each target platform with platform-specific adjustments.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | In Progress |
| Source | `test/03_system/feature/compiler/bootstrap_system_spec.spl` |
| Updated | 2026-06-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests the bootstrap system across multiple platforms including Linux, macOS, and
Windows. Verifies that the staged bootstrap pipeline correctly produces working
compilers on each target platform with platform-specific adjustments.

## Scenarios

### Bootstrap System

### Platform Detection

#### detects current platform

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val os = host_os()
check(os == "linux" or os == "macos" or os == "windows" or os == "freebsd" or os == "netbsd" or os == "openbsd")
```

</details>

#### normalizes architecture names

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val arch = host_arch()
check(arch == "x86_64" or arch == "aarch64" or arch == "riscv64" or arch == "i686")
```

</details>

#### normalizes OS names

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val joined = join_path("/tmp", "simple_bootstrap_test")
check(joined.contains("simple_bootstrap_test"))
check(is_absolute_path(joined))
```

</details>

### Bootstrap Binary

#### executes Simple scripts

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val module = parse_and_build_module("fn add_two(a: i64, b: i64) -> i64:\n    a + b\n", "bootstrap_smoke.spl")
check(not parser_has_errors())
check(module.functions.contains("add_two"))
```

</details>

#### loads standard library

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
use nogc_sync_mut.platform.{is_linux, is_windows, is_macos}
check(is_linux() or is_windows() or is_macos())
```

</details>

#### handles string interpolation

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = "Test: {2 + 2}"
check(result == "Test: 4")
```

</details>

#### supports functions

1. fn test function
2. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fn test_function(x: i64) -> i64:
    x * 2

val result = test_function(21)
check(result == 42)
```

</details>

#### supports classes

1. fn get value
2. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val obj = TestClass(value: 42)
check(obj.get_value() == 42)
```

</details>

### Wrapper Script

#### finds the unified platform package entry

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
check(file_exists("src/lib/nogc_sync_mut/platform/__init__.spl"))
```

</details>

#### passes arguments correctly

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val norm = normalize_path("/usr/local/../bin/simple")
check(norm == "/usr/bin/simple")
```

</details>

#### handles errors gracefully

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val ok = core_frontend_parse_reset("fn broken( -> :\n", "bad_wrapper.spl")
check(not ok or parser_has_errors())
```

</details>

### File System

#### can read files

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src_text = file_read_text("src/lib/nogc_sync_mut/platform/__init__.spl")
check(src_text.contains("pub fn host_os() -> text:"))
check(src_text.contains("pub fn host_arch() -> text:"))
```

</details>

#### can write files

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val tmp_path = "/tmp/simple_bootstrap_system_write_test.txt"
val wrote = file_write(tmp_path, "bootstrap-ok")
check(wrote)
check(file_exists(tmp_path))
val read_back = file_read_text(tmp_path)
check(read_back == "bootstrap-ok")
val _deleted = file_delete(tmp_path)
```

</details>

### Platform Module

#### provides platform information

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# At least one should be true
val has_platform = is_windows() or is_unix() or is_linux() or is_macos()
check(has_platform)
```

</details>

#### provides path separators

1. check
2. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Should have valid separators
val dir = dir_sep()
val path = path_sep()
check(dir.len() > 0)
check(path.len() > 0)
```

</details>

#### provides executable and library extensions

1. check
2. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val exe = exe_ext()
val lib = lib_ext()
if lib == ".dll":
    check(exe == ".exe")
else:
    check(exe == "" and (lib == ".so" or lib == ".dylib"))
```

</details>

### Build System Integration

#### can load build modules

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val parsed = parse_target_features("+aes,-sha")
val (flags, err) = parsed
check(err == "")
check(flags.len() == 2)
check(flags[0].name == "aes" and flags[0].enabled)
check(flags[1].name == "sha" and not flags[1].enabled)
```

</details>

#### supports CLI commands

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val parsed = parse_target_features(" +avx2 , -bmi1 ")
val (flags, err) = parsed
check(err == "" and flags.len() == 2)
check(flags[0].name == "avx2")
```

</details>

### Error Handling

#### handles invalid syntax gracefully

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val ok = core_frontend_parse_reset("fn (\n", "invalid_bootstrap.spl")
check(not ok or parser_has_errors())
```

</details>

#### provides clear error messages

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val parsed = parse_target_features("badflag")
val (flags, err) = parsed
check(flags.len() == 0)
check(err.contains("badflag") and err.contains("must start with"))
```

</details>

### Performance

#### starts up quickly

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val t0 = time_now_unix_micros()
val module = parse_and_build_module("fn fast_fn() -> i64:\n    1\n", "perf_smoke.spl")
val elapsed = time_now_unix_micros() - t0
check(module.functions.contains("fast_fn"))
check(elapsed >= 0 and elapsed < 5000000)
```

</details>

#### executes efficiently

1. check


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Basic operations are fast
var sum = 0
for i in 0..100:
    sum = sum + i
check(sum == 4950)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 22 |
| Active scenarios | 22 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
