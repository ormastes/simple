# coff_link_spec

> Evidence class: host-fixture. These scenarios call the owned linker and inspect actual PE images. Execution requires a source-matched admitted CLI. The weak fallback cases distinguish relocation records that reach live symbols from ABSOLUTE padding and verify both GC and non-GC paths.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 46 | 46 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# coff_link_spec

Evidence class: host-fixture. These scenarios call the owned linker and inspect actual PE images. Execution requires a source-matched admitted CLI. The weak fallback cases distinguish relocation records that reach live symbols from ABSOLUTE padding and verify both GC and non-GC paths.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/sys_test/package_qualification_fullcli.md |
| Design | doc/05_design/compiler/linker/linker_configured_dispatch.md |
| Research | N/A |
| Source | `test/01_unit/compiler/backend/linker/coff_link_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Evidence class: host-fixture. These scenarios call the owned linker and
inspect actual PE images. Execution requires a source-matched admitted CLI.
The weak fallback cases distinguish relocation records that reach live
symbols from ABSOLUTE padding and verify both GC and non-GC paths.

## Examples

Run the focused native AOT fixture and retain actual executed case counts
and diagnostics. Generated documentation is not a passing execution receipt.

**Requirements:** N/A
**Plan:** doc/03_plan/sys_test/package_qualification_fullcli.md
**Design:** doc/05_design/compiler/linker/linker_configured_dispatch.md
**Research:** N/A

## Scenarios

### internal freestanding Windows linker

#### removes unreachable COMDATs under OPT REF

<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val request = CoffLinkRequest(objects: [
    _cl_comdat_object("_start", 0xc3),
    _cl_comdat_object("dead", 0xcc)], archives: [], entry: "_start")
val kept = coff_link_amd64_retained_image_policy_gc(
    request, [], PeImagePolicy.default(), 0x140000000, false).unwrap()
val collected = coff_link_amd64_retained_image_policy_gc(
    request, [], PeImagePolicy.default(), 0x140000000, true).unwrap()
val explicitly_retained = coff_link_amd64_retained_image_policy_gc(
    request, ["dead"], PeImagePolicy.default(), 0x140000000, true).unwrap()
expect(_cl_read_u32(kept, 0x190)).to_equal(2)
expect(_cl_read_u32(collected, 0x190)).to_equal(1)
expect(_cl_read_u32(explicitly_retained, 0x190)).to_equal(2)
expect(collected[0x200] as i64).to_equal(0xc3)

val dead_reference = CoffLinkRequest(objects: [
    _cl_comdat_object("_start", 0xc3),
    _cl_comdat_reference_object("dead", "missing")],
    archives: [], entry: "_start")
expect(coff_link_amd64_retained_image_policy_gc(
    dead_reference, [], PeImagePolicy.default(),
    0x140000000, false).is_err()).to_equal(true)
expect(coff_link_amd64_retained_image_policy_gc(
    dead_reference, [], PeImagePolicy.default(),
    0x140000000, true).is_ok()).to_equal(true)

val reachable_reference = CoffLinkRequest(objects: [
    _cl_comdat_reference_object("_start", "helper"),
    _cl_comdat_object("helper", 0xc3)], archives: [], entry: "_start")
val reachable = coff_link_amd64_retained_image_policy_gc(
    reachable_reference, [], PeImagePolicy.default(),
    0x140000000, true).unwrap()
expect(_cl_read_u32(reachable, 0x190)).to_equal(5)
```

</details>

#### folds byte- and relocation-identical COMDATs under OPT ICF

<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val plain_request = CoffLinkRequest(objects: [
    _cl_comdat_object("_start", 0xc3),
    _cl_comdat_object("twin", 0xc3)], archives: [], entry: "_start")
val plain = coff_link_amd64_retained_image_policy_opt(
    plain_request, [], PeImagePolicy.default(), 0x140000000,
    false, false).unwrap()
val folded = coff_link_amd64_retained_image_policy_opt(
    plain_request, [], PeImagePolicy.default(), 0x140000000,
    false, true).unwrap()
expect(_cl_read_u32(plain, 0x190)).to_equal(2)
expect(_cl_read_u32(folded, 0x190)).to_equal(1)

val relocated_request = CoffLinkRequest(objects: [
    _cl_comdat_reference_object("_start", "helper"),
    _cl_comdat_reference_object("twin", "helper"),
    _cl_comdat_object("helper", 0xc3)], archives: [], entry: "_start")
val relocated_plain = coff_link_amd64_retained_image_policy_opt(
    relocated_request, [], PeImagePolicy.default(), 0x140000000,
    false, false).unwrap()
val relocated_folded = coff_link_amd64_retained_image_policy_opt(
    relocated_request, [], PeImagePolicy.default(), 0x140000000,
    false, true).unwrap()
expect(_cl_read_u32(relocated_plain, 0x190)).to_equal(9)
expect(_cl_read_u32(relocated_folded, 0x190)).to_equal(5)
```

</details>

#### resolves a reference to a SELECT_ANY COMDAT defined in several objects

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# The losing copy's external symbol must not count as a second
# definition (lld-link keeps only the selected leader's symbol).
val request = CoffLinkRequest(objects: [
    _cl_comdat_reference_object("_start", "helper"),
    _cl_comdat_object("helper", 0xc3),
    _cl_comdat_object("helper", 0xc3)], archives: [], entry: "_start")
val linked = coff_link_amd64_retained_image_policy_opt(
    request, [], PeImagePolicy.default(), 0x140000000, false, false)
expect(linked.is_ok()).to_equal(true)
expect(_cl_read_u32(linked.unwrap(), 0x190)).to_equal(5)
```

</details>

#### writes typed optional-header and alignment policy into PE32+

<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val policy = PeImagePolicy(
    subsystem: PE_SUBSYSTEM_WINDOWS,
    stack_reserve: 0x200000, stack_commit: 0x2000,
    heap_reserve: 0x300000, heap_commit: 0x3000,
    dynamic_base: false, high_entropy_va: false,
    nx_compat: false, large_address_aware: false,
    terminal_server_aware: false, fixed_image: true,
    section_alignment: 0x2000, file_alignment: 0x400,
    os_version_major: 10, os_version_minor: 1,
    image_version_major: 2, image_version_minor: 3,
    subsystem_version_major: 6, subsystem_version_minor: 2)
val image = coff_link_amd64_retained_image_policy(CoffLinkRequest(
    objects: [_cl_object("_start", 1)], archives: [], entry: "_start"),
    [], policy, 0x180000000).unwrap()
expect(_cl_read_u64(image, 0xb0)).to_equal(0x180000000)
expect(image[0xdc] as i64).to_equal(PE_SUBSYSTEM_WINDOWS)
expect(_cl_read_u64(image, 0xe0)).to_equal(0x200000)
expect(_cl_read_u64(image, 0xe8)).to_equal(0x2000)
expect(_cl_read_u64(image, 0xf0)).to_equal(0x300000)
expect(_cl_read_u64(image, 0xf8)).to_equal(0x3000)
expect(_cl_read_u32(image, 0xa8)).to_equal(0x2000)
expect(_cl_read_u32(image, 0xb8)).to_equal(0x2000)
expect(_cl_read_u32(image, 0xbc)).to_equal(0x400)
expect(image[0xc0] as i64).to_equal(10)
expect(image[0xc2] as i64).to_equal(1)
expect(image[0xc4] as i64).to_equal(2)
expect(image[0xc6] as i64).to_equal(3)
expect(image[0xc8] as i64).to_equal(6)
expect(image[0xca] as i64).to_equal(2)
expect(_cl_read_u32(image, 0x19c)).to_equal(0x400)
expect(image[0x400] as i64).to_equal(0xc3)
expect(image[0x96] as i64).to_equal(0x03)
expect(image[0xde] as i64).to_equal(0x00)
expect(image[0xdf] as i64).to_equal(0x00)

var compact = PeImagePolicy.default()
compact.section_alignment = 0x200
compact.file_alignment = 0x200
val compact_image = coff_link_amd64_retained_policy(CoffLinkRequest(
    objects: [_cl_object("_start", 1)], archives: [], entry: "_start"),
    [], compact).unwrap()
expect(_cl_read_u32(compact_image, 0xa8)).to_equal(0x200)
expect(_cl_read_u32(compact_image, 0xb8)).to_equal(0x200)
expect(_cl_read_u32(compact_image, 0xbc)).to_equal(0x200)
expect(compact_image[0x200] as i64).to_equal(0xc3)
```

</details>

#### rejects invalid PE reserve and commit policy

<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val invalid = PeImagePolicy(
    subsystem: PE_SUBSYSTEM_WINDOWS,
    stack_reserve: 0x1000, stack_commit: 0x2000,
    heap_reserve: 0x100000, heap_commit: 0x1000,
    dynamic_base: true, high_entropy_va: true,
    nx_compat: true, large_address_aware: true,
    terminal_server_aware: true, fixed_image: false,
    section_alignment: 0x1000, file_alignment: 0x200,
    os_version_major: 6, os_version_minor: 0,
    image_version_major: 0, image_version_minor: 0,
    subsystem_version_major: 6, subsystem_version_minor: 0)
val linked = coff_link_amd64_retained_policy(CoffLinkRequest(
    objects: [_cl_object("_start", 1)], archives: [], entry: "_start"),
    [], invalid)
expect(linked.is_err()).to_equal(true)
expect(linked.unwrap_err()).to_contain("stack commit")

val bad_base = coff_link_amd64_retained_image_policy(CoffLinkRequest(
    objects: [_cl_object("_start", 1)], archives: [], entry: "_start"),
    [], PeImagePolicy.default(), 0x180001000)
expect(bad_base.is_err()).to_equal(true)
expect(bad_base.unwrap_err()).to_contain("image base")

var bad_alignment = PeImagePolicy.default()
bad_alignment.file_alignment = 0x300
val bad_aligned = coff_link_amd64_retained_policy(CoffLinkRequest(
    objects: [_cl_object("_start", 1)], archives: [], entry: "_start"),
    [], bad_alignment)
expect(bad_aligned.is_err()).to_equal(true)
expect(bad_aligned.unwrap_err()).to_contain("file alignment")

var inconsistent = PeImagePolicy.default()
inconsistent.dynamic_base = false
val bad_aslr = coff_link_amd64_retained_policy(CoffLinkRequest(
    objects: [_cl_object("_start", 1)], archives: [], entry: "_start"),
    [], inconsistent)
expect(bad_aslr.is_err()).to_equal(true)
expect(bad_aslr.unwrap_err()).to_contain("high-entropy")
```

</details>

#### attaches TLS metadata only to a complete file-backed directory

<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var directory: [u8] = []
while directory.len() < 48: directory = directory.push(0)
val sections = [PeImageSection(name: ".rdata", virtual_address: 0x2000,
    virtual_size: 48, data: directory, characteristics: 0x40000040)]
val attached = coff_attach_amd64_tls_directory(sections, 0x2008).unwrap()
expect(attached[0].tls_directory_offset).to_equal(8)
expect(attached[0].tls_directory_size).to_equal(40)
expect(coff_attach_amd64_tls_directory(sections, 0x2010).is_err()).to_equal(true)

val missing_directory = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object("_start", 1),
    _cl_set_section_name(_cl_object("tlsdata", 1), ".tls$A")],
    archives: [], entry: "_start"))
expect(missing_directory.is_err()).to_equal(true)
expect(missing_directory.unwrap_err()).to_contain("_tls_used")

directory[8] = 40
val config_sections = [PeImageSection(name: ".rdata",
    virtual_address: 0x2000, virtual_size: 48, data: directory,
    characteristics: 0x40000040)]
val load_config = coff_attach_amd64_load_config(
    config_sections, 0x2008).unwrap()
expect(load_config[0].load_config_offset).to_equal(8)
expect(load_config[0].load_config_size).to_equal(40)
directory[8] = 64
val oversized = [PeImageSection(name: ".rdata", virtual_address: 0x2000,
    virtual_size: 48, data: directory, characteristics: 0x40000040)]
expect(coff_attach_amd64_load_config(
    oversized, 0x2008).is_err()).to_equal(true)
```

</details>

#### sorts and validates AMD64 runtime-function records

<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var records: [u8] = []
records = _cl_u32(records, 0x3000)
records = _cl_u32(records, 0x3020)
records = _cl_u32(records, 0x5000)
records = _cl_u32(records, 0x1000)
records = _cl_u32(records, 0x1010)
records = _cl_u32(records, 0x4000)
val pdata = PeImageSection(name: ".pdata", virtual_address: 0x2000,
    virtual_size: 24, data: records, characteristics: 0x40000040)
val sorted = coff_sort_amd64_exception_table([pdata]).unwrap()
expect(sorted[0].data[0] as i64).to_equal(0)
expect(sorted[0].data[1] as i64).to_equal(0x10)
expect(sorted[0].data[12] as i64).to_equal(0)
expect(sorted[0].data[13] as i64).to_equal(0x30)

var malformed = records
malformed = malformed.push(0)
val bad = PeImageSection(name: ".pdata", virtual_address: 0x2000,
    virtual_size: 25, data: malformed, characteristics: 0x40000040)
expect(coff_sort_amd64_exception_table([bad]).is_err()).to_equal(true)
var reversed: [u8] = []
reversed = _cl_u32(reversed, 0x2020)
reversed = _cl_u32(reversed, 0x2010)
reversed = _cl_u32(reversed, 0x4000)
val invalid = PeImageSection(name: ".pdata", virtual_address: 0x2000,
    virtual_size: 12, data: reversed, characteristics: 0x40000040)
expect(coff_sort_amd64_exception_table(
    [invalid]).unwrap_err()).to_contain("BeginAddress")
```

</details>

#### sorts and validates ARM64 runtime-function records

<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var records: [u8] = []
records = _cl_u32(records, 0x3000)
records = _cl_u32(records, 0x25)
records = _cl_u32(records, 0x1000)
records = _cl_u32(records, 0x49)
val pdata = PeImageSection(name: ".pdata", virtual_address: 0x2000,
    virtual_size: 16, data: records, characteristics: 0x40000040)
val sorted = coff_sort_arm64_exception_table([pdata]).unwrap()
expect(sorted[0].data[0] as i64).to_equal(0)
expect(sorted[0].data[1] as i64).to_equal(0x10)
expect(sorted[0].data[8] as i64).to_equal(0)
expect(sorted[0].data[9] as i64).to_equal(0x30)

val malformed = PeImageSection(name: ".pdata", virtual_address: 0x2000,
    virtual_size: 9, data: records.push(0), characteristics: 0x40000040)
expect(coff_sort_arm64_exception_table([malformed]).is_err()).to_equal(true)
var unaligned: [u8] = []
unaligned = _cl_u32(unaligned, 0x1002)
unaligned = _cl_u32(unaligned, 0x25)
val invalid = PeImageSection(name: ".pdata", virtual_address: 0x2000,
    virtual_size: 8, data: unaligned, characteristics: 0x40000040)
expect(coff_sort_arm64_exception_table(
    [invalid]).unwrap_err()).to_contain("instruction-aligned")
```

</details>

#### sorts multi-entry AMD64 and ARM64 .pdata tables across O(N log N) merge passes

<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var amd64_records: [u8] = []
var k: i64 = 19
while k >= 0:
    val begin = 0x1000 + k * 0x100
    amd64_records = _cl_u32(amd64_records, begin)
    amd64_records = _cl_u32(amd64_records, begin + 0x40)
    amd64_records = _cl_u32(amd64_records, 0x4000 + k)
    k = k - 1
val amd64_pdata = PeImageSection(name: ".pdata", virtual_address: 0x2000,
    virtual_size: 240, data: amd64_records, characteristics: 0x40000040)
val amd64_sorted = coff_sort_amd64_exception_table([amd64_pdata]).unwrap()
var idx: i64 = 0
while idx < 20:
    val off = idx * 12
    val got_begin = (amd64_sorted[0].data[off] as i64) |
        ((amd64_sorted[0].data[off + 1] as i64) << 8) |
        ((amd64_sorted[0].data[off + 2] as i64) << 16) |
        ((amd64_sorted[0].data[off + 3] as i64) << 24)
    expect(got_begin).to_equal(0x1000 + idx * 0x100)
    idx = idx + 1

var arm64_records: [u8] = []
var m: i64 = 17
while m >= 0:
    val begin = 0x2000 + m * 0x80
    arm64_records = _cl_u32(arm64_records, begin)
    arm64_records = _cl_u32(arm64_records, 0x25)
    m = m - 1
val arm64_pdata = PeImageSection(name: ".pdata", virtual_address: 0x3000,
    virtual_size: 144, data: arm64_records, characteristics: 0x40000040)
val arm64_sorted = coff_sort_arm64_exception_table([arm64_pdata]).unwrap()
var j: i64 = 0
while j < 18:
    val off = j * 8
    val got_begin = (arm64_sorted[0].data[off] as i64) |
        ((arm64_sorted[0].data[off + 1] as i64) << 8) |
        ((arm64_sorted[0].data[off + 2] as i64) << 16) |
        ((arm64_sorted[0].data[off + 3] as i64) << 24)
    expect(got_begin).to_equal(0x2000 + j * 0x80)
    j = j + 1
```

</details>

#### validates the file-backed PE resource tree

<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var resource: [u8] = []
resource = _cl_u32(resource, 0)
resource = _cl_u32(resource, 0)
resource = _cl_u16(resource, 0)
resource = _cl_u16(resource, 0)
resource = _cl_u16(resource, 0)
resource = _cl_u16(resource, 1)
resource = _cl_u32(resource, 1)
resource = _cl_u32(resource, 24)
resource = _cl_u32(resource, 0x2028)
resource = _cl_u32(resource, 4)
resource = _cl_u32(resource, 0)
resource = _cl_u32(resource, 0)
resource = resource.push(1).push(2).push(3).push(4)
val section = PeImageSection(name: ".rsrc", virtual_address: 0x2000,
    virtual_size: 44, data: resource, characteristics: 0x40000040)
expect(coff_validate_resource_sections([section]).unwrap()).to_equal(true)
val truncated = PeImageSection(name: ".rsrc", virtual_address: 0x2000,
    virtual_size: 1, data: [0 as u8], characteristics: 0x40000040)
expect(coff_validate_resource_sections([truncated]).is_err()).to_equal(true)

var cyclic: [u8] = []
while cyclic.len() < 24: cyclic = cyclic.push(0)
cyclic[14] = 1
cyclic[20] = 0
cyclic[21] = 0
cyclic[22] = 0
cyclic[23] = 0x80
val cycle = PeImageSection(name: ".rsrc", virtual_address: 0x2000,
    virtual_size: 24, data: cyclic, characteristics: 0x40000040)
expect(coff_validate_resource_sections(
    [cycle]).unwrap_err()).to_contain("cycle")
```

</details>

#### validates file-backed PE export tables and ordinals

<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var exports: [u8] = []
exports = _cl_u32(exports, 0)
exports = _cl_u32(exports, 0)
exports = _cl_u16(exports, 0)
exports = _cl_u16(exports, 0)
exports = _cl_u32(exports, 0x2028)
exports = _cl_u32(exports, 1)
exports = _cl_u32(exports, 1)
exports = _cl_u32(exports, 1)
exports = _cl_u32(exports, 0x2030)
exports = _cl_u32(exports, 0x2034)
exports = _cl_u32(exports, 0x2038)
exports = exports.push(116).push(0)
while exports.len() < 48: exports = exports.push(0)
exports = _cl_u32(exports, 0x1000)
exports = _cl_u32(exports, 0x203a)
exports = _cl_u16(exports, 0)
exports = exports.push(120).push(0)
val section = PeImageSection(name: ".edata", virtual_address: 0x2000,
    virtual_size: exports.len(), data: exports, characteristics: 0x40000040)
expect(coff_validate_export_sections([section]).unwrap()).to_equal(true)
var invalid = exports
invalid[56] = 1
val bad = PeImageSection(name: ".edata", virtual_address: 0x2000,
    virtual_size: invalid.len(), data: invalid, characteristics: 0x40000040)
expect(coff_validate_export_sections(
    [bad]).unwrap_err()).to_contain("ordinal")
```

</details>

#### uses .drectve INCLUDE symbols as archive closure roots

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val linked = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object("_start", 1), _cl_directive_object(" /INCLUDE:forced")],
    archives: [_cl_archive(_cl_object("forced", 1))], entry: "_start"))
expect(linked.is_ok()).to_equal(true)
expect(pe_inspect(linked.unwrap()).unwrap().sections[0].virtual_size).to_equal(2)

val missing = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object("_start", 1), _cl_directive_object(" /INCLUDE:missing")],
    archives: [], entry: "_start"))
expect(missing.is_err()).to_equal(true)
expect(missing.unwrap_err()).to_contain("retained COFF symbol not found")
```

</details>

#### synthesizes loader-visible exports from .drectve EXPORT rows

<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val linked = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object_with_directive("_start", " /EXPORT:api=_start,@7")],
    archives: [], entry: "_start")).unwrap()
val inspected = pe_inspect(linked).unwrap()
expect(inspected.sections[1].name).to_equal(".edata")
expect(inspected.data_directories[0].rva).to_equal(
    inspected.sections[1].virtual_address)
expect(inspected.data_directories[0].size).to_be_greater_than(40)

val command_linked = coff_link_amd64_retained_image_policy_full(
    CoffLinkRequest(objects: [_cl_object("_start", 1)],
        archives: [], entry: "_start"), [], PeImagePolicy.default(),
    0x140000000, false, false, false, [CoffExportDirective(
        public_name: "api", internal_name: "_start", ordinal: 7,
        noname: false, data: false, private_export: false)]).unwrap()
val command_inspected = pe_inspect(command_linked).unwrap()
expect(command_inspected.sections[1].name).to_equal(".edata")
expect(command_inspected.data_directories[0].size).to_be_greater_than(40)

val conflicting = coff_link_amd64_retained_image_policy_full(
    CoffLinkRequest(objects: [
        _cl_object_with_directive("_start", " /EXPORT:api=_start")],
        archives: [], entry: "_start"), [], PeImagePolicy.default(),
    0x140000000, false, false, false, [CoffExportDirective(
        public_name: "api", internal_name: "_start", ordinal: 7,
        noname: false, data: false, private_export: false)])
expect(conflicting.is_err()).to_equal(true)
expect(conflicting.unwrap_err()).to_contain("conflicting COFF /EXPORT")

val missing = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object_with_directive("_start", " /EXPORT:missing")],
    archives: [], entry: "_start"))
expect(missing.unwrap_err()).to_contain("retained COFF symbol not found")
```

</details>

#### reports DEFAULTLIB directives from selected archive members only

<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val reference = _cl_set_second_symbol_name(_cl_importing_object(), "forced")
val selected = _cl_object_with_directive(
    "forced", " /DEFAULTLIB:selected.lib")
val dependencies = coff_link_default_libraries(CoffLinkRequest(
    objects: [reference], archives: [_cl_archive(selected)], entry: "_start"), [])
expect(dependencies.is_ok()).to_equal(true)
expect(dependencies.unwrap()).to_equal(["selected.lib"])

val unused = coff_link_default_libraries(CoffLinkRequest(
    objects: [_cl_object("_start", 1)],
    archives: [_cl_archive(selected)], entry: "_start"), [])
expect(unused.unwrap().len()).to_equal(0)

val suppressed_member = _cl_object_with_directive(
    "forced", " /DEFAULTLIB:selected.lib /NODEFAULTLIB:selected")
val suppressed = coff_link_default_libraries(CoffLinkRequest(
    objects: [reference], archives: [_cl_archive(suppressed_member)],
    entry: "_start"), [])
expect(suppressed.unwrap().len()).to_equal(0)
```

</details>

#### enforces FAILIFMISMATCH for roots and selected archive members

<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val compatible = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object("_start", 1),
    _cl_directive_object(" /FAILIFMISMATCH:RuntimeLibrary=MT"),
    _cl_directive_object(" /FAILIFMISMATCH:RuntimeLibrary=MT")],
    archives: [], entry: "_start"))
expect(compatible.is_ok()).to_equal(true)

val root_conflict = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object("_start", 1),
    _cl_directive_object(" /FAILIFMISMATCH:RuntimeLibrary=MD"),
    _cl_directive_object(" /FAILIFMISMATCH:RuntimeLibrary=MT")],
    archives: [], entry: "_start"))
expect(root_conflict.is_err()).to_equal(true)
expect(root_conflict.unwrap_err()).to_contain("FAILIFMISMATCH")

val reference = _cl_set_second_symbol_name(_cl_importing_object(), "forced")
val selected_conflict = coff_link_amd64(CoffLinkRequest(objects: [
    reference, _cl_directive_object(" /FAILIFMISMATCH:RuntimeLibrary=MD")],
    archives: [_cl_archive(_cl_object_with_directive(
        "forced", " /FAILIFMISMATCH:RuntimeLibrary=MT"))], entry: "_start"))
expect(selected_conflict.is_err()).to_equal(true)
expect(selected_conflict.unwrap_err()).to_contain("FAILIFMISMATCH")

val unused_conflict = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object("_start", 1),
    _cl_directive_object(" /FAILIFMISMATCH:RuntimeLibrary=MD")],
    archives: [_cl_archive(_cl_object_with_directive(
        "unused", " /FAILIFMISMATCH:RuntimeLibrary=MT"))], entry: "_start"))
expect(unused_conflict.is_ok()).to_equal(true)
```

</details>

#### uses .drectve ALTERNATENAME fallbacks for archive closure and relocation

<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val reference = _cl_set_second_symbol_name(_cl_importing_object(), "weak")
val directive = _cl_directive_object(" /ALTERNATENAME:weak=strong")
val fallback = coff_link_amd64(CoffLinkRequest(objects: [reference, directive],
    archives: [_cl_archive(_cl_object("strong", 1))], entry: "_start"))
expect(fallback.is_ok()).to_equal(true)
expect(pe_inspect(fallback.unwrap()).unwrap().sections[0].virtual_size).to_equal(7)

val primary = coff_link_amd64(CoffLinkRequest(objects: [
    reference, directive, _cl_object("weak", 1)],
    archives: [_cl_archive(_cl_object("strong", 1))], entry: "_start"))
expect(primary.is_ok()).to_equal(true)
expect(pe_inspect(primary.unwrap()).unwrap().sections[0].virtual_size).to_equal(7)

val cycle = coff_link_amd64(CoffLinkRequest(objects: [
    reference, _cl_directive_object(
        " /ALTERNATENAME:weak=other /ALTERNATENAME:other=weak")],
    archives: [], entry: "_start"))
expect(cycle.is_err()).to_equal(true)
expect(cycle.unwrap_err()).to_contain("ALTERNATENAME cycle")
```

</details>

#### retained symbols pull otherwise-unreferenced library members

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val request = CoffLinkRequest(objects: [_cl_object("_start", 1)],
    archives: [_cl_archive(_cl_object("kept_fn", 1))], entry: "_start")
val linked = coff_link_amd64_retained(request, ["kept_fn"])
expect(linked.is_ok()).to_equal(true)
val inspected = pe_inspect(linked.unwrap()).unwrap()
expect(inspected.sections[0].virtual_size).to_equal(2)
```

</details>

#### missing retained COFF symbols fail by name

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val request = CoffLinkRequest(objects: [_cl_object("_start", 1)], archives: [], entry: "_start")
val linked = coff_link_amd64_retained(request, ["missing_kept_fn"])
expect(linked.is_err()).to_equal(true)
expect(linked.unwrap_err()).to_contain("retained COFF symbol not found")
```

</details>

#### links a raw AMD64 object into a PE32+ executable

- Resolve _start, retain its code section, and emit PE headers
   - Expected: linked.is_ok() is true
   - Expected: inspected.is_ok() is true
   - Expected: inspected.unwrap().header.entry_point_rva equals `0x1000`
   - Expected: inspected.unwrap().sections[0].name equals `.text`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve _start, retain its code section, and emit PE headers")
val linked = coff_link_amd64(CoffLinkRequest(objects: [_cl_object("_start", 1)], archives: [], entry: "_start"))
expect(linked.is_ok()).to_equal(true)
val inspected = pe_inspect(linked.unwrap())
expect(inspected.is_ok()).to_equal(true)
expect(inspected.unwrap().header.entry_point_rva).to_equal(0x1000)
expect(inspected.unwrap().sections[0].name).to_equal(".text")
```

</details>

#### links a raw ARM64 object into a PE32+ executable

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val linked = coff_link_arm64(CoffLinkRequest(
    objects: [_cl_arm64_object("_start")], archives: [], entry: "_start"))
expect(linked.is_ok()).to_equal(true)
val inspected = pe_inspect(linked.unwrap()).unwrap()
expect(inspected.header.machine).to_equal(IMAGE_FILE_MACHINE_ARM64)
expect(inspected.header.entry_point_rva).to_equal(0x1000)
expect(inspected.sections[0].name).to_equal(".text")
```

</details>

#### applies extended ARM64 relocations through PE emission

<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val cases = [
    _cl_arm64_relocation_object(0x000f, 0x54000000, 4),
    _cl_arm64_relocation_object(0x0010, 0x37000001, 4),
    _cl_arm64_relocation_object(0x0011, 0, 4),
    _cl_arm64_relocation_object(0x000d, 0, 4),
    _cl_arm64_relocation_object(0x0008, 0, 4),
    _cl_arm64_relocation_object(0x0009, 0x91000000, 4)
]
val expected_offsets = [4, 4, 4, 4, 4, 5]
val expected = [0x80, 0x81, 0x0c, 0x01, 0x14, 0x50]
var i: i64 = 0
while i < cases.len():
    val image = coff_link_arm64(CoffLinkRequest(
        objects: [cases[i]], archives: [], entry: "_start")).unwrap()
    val text = pe_inspect(image).unwrap().sections[0]
    expect(image[text.raw_pointer + expected_offsets[i]] as i64).to_equal(expected[i])
    i = i + 1
```

</details>

#### publishes ARM64 ADDR64 sites in the PE base-relocation directory

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val image = coff_link_arm64(CoffLinkRequest(objects: [
    _cl_arm64_relocation_object(0x000e, 0, 8)
], archives: [], entry: "_start")).unwrap()
val inspected = pe_inspect(image).unwrap()
val text = inspected.sections[0]
expect(image[text.raw_pointer + 4] as i64).to_equal(0x14)
expect(inspected.data_directories[5].size).to_be_greater_than(0)
expect(image[0x96] as i64).to_equal(0x22)
expect(image[0xde] as i64).to_equal(0x60)
expect(image[0xdf] as i64).to_equal(0x81)
```

</details>

#### strips base relocations from an explicitly fixed image

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var policy = PeImagePolicy.default()
policy.fixed_image = true
policy.dynamic_base = false
policy.high_entropy_va = false
val image = coff_link_arm64_retained_policy(CoffLinkRequest(objects: [
    _cl_arm64_relocation_object(0x000e, 0, 8)
], archives: [], entry: "_start"), [], policy).unwrap()
val inspected = pe_inspect(image).unwrap()
expect(inspected.data_directories[5].size).to_equal(0)
expect(image[0x96] as i64).to_equal(0x23)
expect(image[0xde] as i64).to_equal(0x00)
expect(image[0xdf] as i64).to_equal(0x81)
```

</details>

#### links the compiler-generated Windows corpus with unwind metadata

<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val linked = coff_link_amd64(CoffLinkRequest(objects: [
    file_read_bytes("{COFF_FIX}/windows_corpus_main.obj"),
    file_read_bytes("{COFF_FIX}/windows_corpus_provider.obj")
], archives: [], entry: "_start"))
expect(linked.is_ok()).to_equal(true)
val bytes = linked.unwrap()
val inspected = pe_inspect(bytes).unwrap()
expect(inspected.header.entry_point_rva).to_equal(0x1000)
expect(inspected.data_directories[3].size).to_equal(12)
var saw_text = false
var saw_xdata = false
var saw_pdata = false
var saw_value = false
for section in inspected.sections:
    if section.name == ".text": saw_text = true
    if section.name == ".xdata": saw_xdata = true
    if section.name == ".pdata": saw_pdata = true
    if section.name == ".data":
        saw_value = bytes[section.raw_pointer] == 41
expect(saw_text).to_equal(true)
expect(saw_xdata).to_equal(true)
expect(saw_pdata).to_equal(true)
expect(saw_value).to_equal(true)
```

</details>

#### fails closed when the entry symbol is unresolved

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val linked = coff_link_amd64(CoffLinkRequest(objects: [_cl_object("_start", 0)], archives: [], entry: "_start"))
expect(linked.is_err()).to_equal(true)
expect(linked.unwrap_err()).to_contain("unresolved external")
```

</details>

#### rejects unreferenced unresolved externals and duplicate definitions

<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var unresolved = _cl_importing_object()
unresolved[52] = 0
unresolved[53] = 0
val missing = coff_link_amd64(CoffLinkRequest(objects: [unresolved],
    archives: [], entry: "_start"))
expect(missing.is_err()).to_equal(true)
expect(missing.unwrap_err()).to_contain("unresolved external COFF symbol 'ExitProcess'")

val duplicate = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object("_start", 1), _cl_object("helper", 1),
    _cl_object("helper", 1)], archives: [], entry: "_start"))
expect(duplicate.is_err()).to_equal(true)
expect(duplicate.unwrap_err()).to_contain("duplicate external COFF symbol 'helper'")

val forced = coff_link_amd64_retained_image_policy_options(
    CoffLinkRequest(objects: [
        _cl_object("_start", 1), _cl_object("helper", 1),
        _cl_object("helper", 2)], archives: [], entry: "_start"),
    [], PeImagePolicy.default(), 0x140000000, false, false, true)
expect(forced.is_ok()).to_equal(true)
```

</details>

#### resolves weak aliases and prefers a primary weak-name definition

- Link a relocation through its strong fallback
   - Expected: fallback.is_ok() is true
- Provide the weak name directly without its fallback
   - Expected: primary.is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Link a relocation through its strong fallback")
val fallback = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_weak_calling_object(), _cl_object("strong", 1)],
    archives: [], entry: "_start"))
expect(fallback.is_ok()).to_equal(true)
step("Provide the weak name directly without its fallback")
val primary = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_weak_calling_object(), _cl_object("weak", 1)],
    archives: [], entry: "_start"))
expect(primary.is_ok()).to_equal(true)
```

</details>

#### writes the selected weak or fallback target RVA into the emitted PE call

- Give the primary and default distinct named executable sections
- Link each valid definition set under both GC modes and decode the actual REL32 call operand
   - Expected: entry equals `section.virtual_address`
   - Expected: image[entry_offset] as i64 equals `0xe8`
   - Expected: image[entry_offset + 5] as i64 equals `0xc3`
- Require the relocated call to land at the chosen definition
   - Expected: entry + 5 + displacement equals `wanted_rva`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Give the primary and default distinct named executable sections")
val caller = _cl_weak_calling_object()
val weak_def = _cl_set_section_name(_cl_object("weak", 1), ".weak")
val strong_def = _cl_set_section_name(_cl_object("strong", 1), ".strong")
step("Link each valid definition set under both GC modes and decode the actual REL32 call operand")
for gc in [false, true]:
    val cases = [[caller, strong_def], [caller, weak_def], [caller, strong_def, weak_def]]
    val expected = [".strong", ".weak", ".weak"]
    var i: i64 = 0
    while i < cases.len():
        val image = coff_link_amd64_retained_image_policy_gc(
            CoffLinkRequest(objects: cases[i], archives: [], entry: "_start"),
            [], PeImagePolicy.default(), 0x140000000, gc).unwrap()
        val pe = pe_inspect(image).unwrap()
        val entry = pe.header.entry_point_rva
        var entry_offset: i64 = -1
        var wanted_rva: i64 = -1
        for section in pe.sections:
            if section.name == ".text":
                expect(entry).to_equal(section.virtual_address)
                entry_offset = section.raw_pointer
            if section.name == expected[i]:
                wanted_rva = section.virtual_address
        expect(entry_offset).to_be_greater_than(0)
        expect(wanted_rva).to_be_greater_than(0)
        expect(image[entry_offset] as i64).to_equal(0xe8)
        expect(image[entry_offset + 5] as i64).to_equal(0xc3)
        val displacement = _cl_read_u32(image, entry_offset + 1)
        # Both target sections are ordered after .text, so REL32 is positive.
        step("Require the relocated call to land at the chosen definition")
        expect(entry + 5 + displacement).to_equal(wanted_rva)
        i = i + 1
```

</details>

#### ignores weak fallback padding during archive selection and non-GC validation

- Resolve a live REL32 fallback reference and select its default library
   - Expected: coff_link_default_libraries(referenced, []).unwrap() equals `["fallback.lib"]`
- Change the same relocation to ABSOLUTE and omit the fallback library
   - Expected: coff_link_default_libraries(padded, []).unwrap().len() equals `0`
- Link without the fallback archive with section GC both disabled and enabled
   - Expected: entry_section.name equals `.text`
   - Expected: pe.header.entry_point_rva equals `entry_section.virtual_address`
   - Expected: _cl_read_u32(image, entry_section.raw_pointer + 1) equals `0`
- Require a real unresolved REL32 reference to fail in the GC link
   - Expected: direct_gc.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve a live REL32 fallback reference and select its default library")
val primary = _cl_object("weak", 1)
val archive = _cl_archive(_cl_object_with_directive("strong", " /DEFAULTLIB:fallback.lib"))
var caller = _cl_weak_calling_object()
caller[70] = 3  # Point the REL32 record directly at the strong fallback.
val referenced = CoffLinkRequest(objects: [caller, primary], archives: [archive], entry: "_start")
expect(coff_link_default_libraries(referenced, []).unwrap()).to_equal(["fallback.lib"])

step("Change the same relocation to ABSOLUTE and omit the fallback library")
caller[74] = 0  # Keep symbol index 3 but change the relocation to ABSOLUTE.
val padded = CoffLinkRequest(objects: [caller, primary], archives: [archive], entry: "_start")
expect(coff_link_default_libraries(padded, []).unwrap().len()).to_equal(0)
step("Link without the fallback archive with section GC both disabled and enabled")
val without_archive = CoffLinkRequest(objects: [caller, primary], archives: [], entry: "_start")
for gc in [false, true]:
    val image = coff_link_amd64_retained_image_policy_gc(
        without_archive, [], PeImagePolicy.default(), 0x140000000, gc).unwrap()
    val pe = pe_inspect(image).unwrap()
    val entry_section = pe.sections[0]
    expect(entry_section.name).to_equal(".text")
    expect(pe.header.entry_point_rva).to_equal(entry_section.virtual_address)
    # The synthetic padding record does not modify its original four bytes.
    expect(_cl_read_u32(image, entry_section.raw_pointer + 1)).to_equal(0)

step("Require a real unresolved REL32 reference to fail in the GC link")
var direct = _cl_weak_calling_object()
direct[70] = 3
val direct_missing = CoffLinkRequest(objects: [direct, primary], archives: [], entry: "_start")
val direct_gc = coff_link_amd64_retained_image_policy_gc(
    direct_missing, [], PeImagePolicy.default(), 0x140000000, true)
expect(direct_gc.is_err()).to_equal(true)
expect(direct_gc.unwrap_err()).to_contain("unresolved external COFF symbol 'strong'")
```

</details>

#### prunes guarded weak fallback imports when weak primary resolves and fallback only has ABSOLUTE padding

- Resolve the weak primary through a required archive member
- Link ABSOLUTE padding without an import section
   - Expected: pruned.is_ok() is true
   - Expected: pe_inspect(pruned.unwrap()).unwrap().sections.len() equals `1`
- Replace the padding with REL32 and retain the fallback import section
   - Expected: kept.is_ok() is true
   - Expected: kept_sections.len() equals `2`
   - Expected: kept_sections[1].name equals `.idata`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the weak primary through a required archive member")
val helper_ref = _cl_comdat_reference_object("keep_ref", "helper")
val archives = [
    _cl_archive(_cl_two_symbol_object("helper", "weak")),
    _cl_archive(_cl_short_import_for("strong"))
]
var padded_caller = _cl_weak_calling_object()
step("Link ABSOLUTE padding without an import section")
padded_caller[70] = 3  # Point at fallback symbol `strong`.
padded_caller[74] = 0  # Change relocation to ABSOLUTE padding.
val pruned = coff_link_amd64(CoffLinkRequest(
    objects: [padded_caller, helper_ref], archives: archives, entry: "_start"))
expect(pruned.is_ok()).to_equal(true)
expect(pe_inspect(pruned.unwrap()).unwrap().sections.len()).to_equal(1)

step("Replace the padding with REL32 and retain the fallback import section")
var real_caller = _cl_weak_calling_object()
real_caller[70] = 3  # Direct REL32 reference to `strong` keeps the import live.
val kept = coff_link_amd64(CoffLinkRequest(
    objects: [real_caller, helper_ref], archives: archives, entry: "_start"))
expect(kept.is_ok()).to_equal(true)
val kept_sections = pe_inspect(kept.unwrap()).unwrap().sections
expect(kept_sections.len()).to_equal(2)
expect(kept_sections[1].name).to_equal(".idata")
```

</details>

#### rejects an empty request

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(coff_link_amd64(CoffLinkRequest(objects: [], archives: [], entry: "_start")).is_err()).to_equal(true)
```

</details>

#### links a selected short import through .idata and an AMD64 thunk

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val linked = coff_link_amd64(CoffLinkRequest(objects: [_cl_importing_object()],
    archives: [_cl_archive(_cl_short_import())], entry: "_start"))
expect(linked.is_ok()).to_equal(true)
val inspected = pe_inspect(linked.unwrap()).unwrap()
expect(inspected.sections.len()).to_equal(2)
expect(inspected.sections[0].name).to_equal(".text")
expect(inspected.sections[1].name).to_equal(".idata")
```

</details>

#### omits a DLL referenced exclusively by collected sections and honors import roots

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val caller = _cl_set_section_name(_cl_importing_object(), ".text$x")
val request = CoffLinkRequest(objects: [_cl_comdat_object("main", 0xc3), caller],
    archives: [_cl_archive(_cl_short_import())], entry: "main")
val policy = PeImagePolicy.default()
val collected = coff_link_amd64_retained_image_policy_gc(
    request, [], policy, 0x140000000, true).unwrap()
expect(pe_inspect(collected).unwrap().sections.len()).to_equal(1)
for root in ["_start", "ExitProcess", "__imp_ExitProcess"]:
    val retained = coff_link_amd64_retained_image_policy_gc(
        request, [root], policy, 0x140000000, true).unwrap()
    expect(pe_inspect(retained).unwrap().sections[1].name).to_equal(".idata")
    expect(retained.len()).to_be_greater_than(collected.len())
```

</details>

#### ignores ABSOLUTE padding when tracing short imports and their callers

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val archive = _cl_archive(_cl_short_import())
var direct = _cl_importing_object()
direct[74] = 0  # IMAGE_REL_AMD64_ABSOLUTE at relocation offset 66 + 8.
val direct_request = CoffLinkRequest(objects: [direct], archives: [archive], entry: "_start")
val direct_image = coff_link_amd64_retained_image_policy_gc(
    direct_request, [], PeImagePolicy.default(), 0x140000000, true).unwrap()
expect(pe_inspect(direct_image).unwrap().sections.len()).to_equal(1)

var caller = _cl_comdat_reference_object("main", "_start")
caller[72] = 0  # Padding at relocation offset 64 + 8.
val importing = _cl_set_section_name(_cl_importing_object(), ".text$x")
val indirect_request = CoffLinkRequest(objects: [caller, importing], archives: [archive], entry: "main")
val indirect_image = coff_link_amd64_retained_image_policy_gc(
    indirect_request, [], PeImagePolicy.default(), 0x140000000, true).unwrap()
expect(pe_inspect(indirect_image).unwrap().sections.len()).to_equal(1)
```

</details>

#### uses an alternate import only when the live primary is unresolved

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val caller = _cl_comdat_reference_object("main", "win")
val unused = _cl_comdat_reference_object("dead", "fallback")
val redirects = _cl_directive_object("/alternatename:win=ExitProcess /alternatename:fallback=ExitProcess")
val archive = _cl_archive(_cl_short_import())
val bound = CoffLinkRequest(objects: [caller, unused, redirects,
    _cl_comdat_object("win", 0xc3)], archives: [archive], entry: "main")
val fallback = CoffLinkRequest(objects: [caller, unused, redirects],
    archives: [archive], entry: "main")
val policy = PeImagePolicy.default()
val local = coff_link_amd64_retained_image_policy_gc(bound, [], policy, 0x140000000, true).unwrap()
val imported = coff_link_amd64_retained_image_policy_gc(fallback, [], policy, 0x140000000, true).unwrap()
expect(pe_inspect(local).unwrap().sections.len()).to_equal(1)
expect(pe_inspect(imported).unwrap().sections[1].name).to_equal(".idata")
```

</details>

#### keeps the import fallback of SEARCH_LIBRARY only when its primary loses

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var caller = _cl_weak_calling_object()
caller[116] = 2  # Weak auxiliary record Characteristics = SEARCH_LIBRARY.
val unused = _cl_comdat_reference_object("dead", "fallback")
val redirects = _cl_directive_object("/alternatename:strong=ExitProcess /alternatename:fallback=ExitProcess")
val archive = _cl_archive(_cl_short_import())
val bound = CoffLinkRequest(objects: [caller, unused, redirects,
    _cl_comdat_object("weak", 0xc3)], archives: [archive], entry: "_start")
val fallback = CoffLinkRequest(objects: [caller, unused, redirects],
    archives: [archive], entry: "_start")
val policy = PeImagePolicy.default()
val local = coff_link_amd64_retained_image_policy_gc(bound, [], policy, 0x140000000, true).unwrap()
val imported = coff_link_amd64_retained_image_policy_gc(fallback, [], policy, 0x140000000, true).unwrap()
expect(pe_inspect(local).unwrap().sections.len()).to_equal(1)
expect(pe_inspect(imported).unwrap().sections[1].name).to_equal(".idata")
```

</details>

#### allocates unresolved nonzero common symbols in zero-file-byte BSS

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var object = _cl_importing_object()
object[74] = 3
object[102] = 8
val linked = coff_link_amd64(CoffLinkRequest(objects: [object],
    archives: [], entry: "_start"))
expect(linked.is_ok()).to_equal(true)
val inspected = pe_inspect(linked.unwrap()).unwrap()
expect(inspected.sections.len()).to_equal(2)
expect(inspected.sections[1].name).to_equal(".bss")
expect(inspected.sections[1].virtual_size).to_equal(8)
expect(inspected.sections[1].raw_size).to_equal(0)
```

</details>

#### applies SECTION and SECREL debug relocations

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var section_object = _cl_importing_object()
section_object[74] = 0x0a
section_object[106] = 1
val section_image = coff_link_amd64(CoffLinkRequest(objects: [section_object],
    archives: [], entry: "_start")).unwrap()
expect(section_image[0x201] as i64).to_equal(1)
expect(section_image[0x202] as i64).to_equal(0)

var secrel_object = _cl_importing_object()
secrel_object[74] = 0x0b
secrel_object[102] = 4
secrel_object[106] = 1
val secrel_image = coff_link_amd64(CoffLinkRequest(objects: [secrel_object],
    archives: [], entry: "_start")).unwrap()
expect(secrel_image[0x201] as i64).to_equal(4)
expect(secrel_image[0x202] as i64).to_equal(0)
```

</details>

#### uses absolute COFF symbol values without image-base adjustment

<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var object = _cl_importing_object()
object[74] = 0x02
object[102] = 0x78
object[103] = 0x56
object[104] = 0x34
object[105] = 0x12
object[106] = 0xff
object[107] = 0xff
object[110] = 3
val image = coff_link_amd64(CoffLinkRequest(objects: [object],
    archives: [], entry: "_start")).unwrap()

expect(image[0x201] as i64).to_equal(0x78)
expect(image[0x202] as i64).to_equal(0x56)
expect(image[0x203] as i64).to_equal(0x34)
expect(image[0x204] as i64).to_equal(0x12)

object[74] = 0x0a
val invalid = coff_link_amd64(CoffLinkRequest(objects: [object],
    archives: [], entry: "_start"))
expect(invalid.is_err()).to_equal(true)
expect(invalid.unwrap_err()).to_contain("cannot target absolute COFF symbol")
```

</details>

#### resolves an external reference to an absolute definition in another object

<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var reference = _cl_set_second_symbol_name(_cl_importing_object(), "constant")
reference[74] = 0x02
var definition = _cl_object("constant", -1)
definition[69] = 0x78
definition[70] = 0x56
definition[71] = 0x34
definition[72] = 0x12
val image = coff_link_amd64(CoffLinkRequest(
    objects: [reference, definition], archives: [], entry: "_start")).unwrap()

expect(image[0x201] as i64).to_equal(0x78)
expect(image[0x202] as i64).to_equal(0x56)
expect(image[0x203] as i64).to_equal(0x34)
expect(image[0x204] as i64).to_equal(0x12)

reference[74] = 0x0a
val invalid = coff_link_amd64(CoffLinkRequest(
    objects: [reference, definition], archives: [], entry: "_start"))
expect(invalid.is_err()).to_equal(true)
expect(invalid.unwrap_err()).to_contain("cannot target absolute COFF symbol")
```

</details>

#### applies SECREL7 and rejects offsets outside seven bits

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var object = _cl_importing_object()
object[74] = 0x0c
object[61] = 0x80
object[102] = 5
object[106] = 1
val image = coff_link_amd64(CoffLinkRequest(objects: [object],
    archives: [], entry: "_start")).unwrap()
expect(image[0x201] as i64).to_equal(0x85)

object[61] = 0
object[102] = 128
val overflow = coff_link_amd64(CoffLinkRequest(objects: [object],
    archives: [], entry: "_start"))
expect(overflow.is_err()).to_equal(true)
expect(overflow.unwrap_err()).to_contain("SECREL7 out of 7-bit range")
```

</details>

#### sorts dollar subsections and merges them into one PE section

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var z_section = _cl_set_section_name(_cl_object("_start", 1), ".text$z")
var a_section = _cl_set_section_name(_cl_object("helper", 1), ".text$a")
z_section[60] = 0x5a
a_section[60] = 0x41
val linked = coff_link_amd64(CoffLinkRequest(objects: [z_section, a_section],
    archives: [], entry: "_start")).unwrap()
val inspected = pe_inspect(linked).unwrap()
expect(inspected.sections.len()).to_equal(1)
expect(inspected.sections[0].name).to_equal(".text")
expect(inspected.header.entry_point_rva).to_equal(0x1001)
expect(linked[0x200] as i64).to_equal(0x41)
expect(linked[0x201] as i64).to_equal(0x5a)
```

</details>

#### preserves input alignment while merging dollar subsections

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var first = _cl_set_section_name(_cl_object("helper", 1), ".text$a")
var aligned = _cl_set_section_name(_cl_object("_start", 1), ".text$z")
aligned[58] = 0x50
val linked = coff_link_amd64(CoffLinkRequest(objects: [first, aligned],
    archives: [], entry: "_start")).unwrap()
val inspected = pe_inspect(linked).unwrap()
expect(inspected.header.entry_point_rva).to_equal(0x1010)
expect(inspected.sections[0].virtual_size).to_equal(17)
expect(linked[0x200] as i64).to_equal(0xc3)
expect(linked[0x20f] as i64).to_equal(0)
expect(linked[0x210] as i64).to_equal(0xc3)
```

</details>

#### rejects the reserved COFF section alignment encoding

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var object = _cl_object("_start", 1)
object[58] = 0xf0
val linked = coff_link_amd64(CoffLinkRequest(objects: [object],
    archives: [], entry: "_start"))
expect(linked.is_err()).to_equal(true)
expect(linked.unwrap_err()).to_contain("reserved alignment encoding 15")
```

</details>

#### aligns the first contribution against its absolute image address

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var object = _cl_object("_start", 1)
object[58] = 0xe0
val linked = coff_link_amd64(CoffLinkRequest(objects: [object],
    archives: [], entry: "_start")).unwrap()
val inspected = pe_inspect(linked).unwrap()
expect(inspected.header.entry_point_rva).to_equal(0x2000)
expect(inspected.sections[0].virtual_address).to_equal(0x2000)
expect(linked[0x200] as i64).to_equal(0xc3)
```

</details>

#### discards object-only CodeView streams from PE output

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val debug = _cl_set_section_name(
    _cl_object("debug_record", 1), ".debug$S")
val linked = coff_link_amd64(CoffLinkRequest(objects: [
    _cl_object("_start", 1), debug], archives: [], entry: "_start")).unwrap()
val inspected = pe_inspect(linked).unwrap()
expect(inspected.sections.len()).to_equal(1)
expect(inspected.sections[0].name).to_equal(".text")
expect(inspected.sections[0].virtual_size).to_equal(1)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 46 |
| Active scenarios | 46 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/sys_test/package_qualification_fullcli.md`
- **Design:** `doc/05_design/compiler/linker/linker_configured_dispatch.md`


</details>
