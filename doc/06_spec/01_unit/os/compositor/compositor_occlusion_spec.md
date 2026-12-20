# Compositor Occlusion Specification

> Tests covering WS-D6 compositor occlusion culling.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Compositor Occlusion Specification

## Verification

Compositor maintainers can run the following command from the repository root.

```sh
bin/simple test test/01_unit/os/compositor/compositor_occlusion_spec.spl --no-cache --no-cover-check --timeout 7200
```

Each layout is rendered twice on independent headless backends. The first
frame uses a full redraw. The second enables culling. The spec checks the
number of skipped windows and compares every pixel, including shadows.
Both frames must have the full display area.
For pixel surfaces, both frames must show the top window’s assigned color
at the client origin. Two blank frames would fail this check.

Windows are at least 160 by 120. Most layouts use a 200 by 150 display.
The disjoint pair needs a 340 by 150 display. The one-pixel boundary
case covers 165 by 125 of a 165 by 126 painted footprint.

If geometry assertions fail, check the window manager minimum dimensions
and display bounds. If attachment fails, check that the client size excludes
8 horizontal and 36 vertical pixels of chrome. Investigate pixel mismatches
only after confirming both render paths received the intended surfaces.

## Scenarios

### WS-D6 compositor occlusion culling

#### whole-framebuffer equivalence, chrome-only windows
_Every layout renders identically with and without culling._

#### two identical rects — NOT culled, the lower shadow still shows

- two identical rects — NOT culled, the lower shadow still shows
- the chrome drop shadow reaches past the covering rect


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("two identical rects — NOT culled, the lower shadow still shows")
step("the chrome drop shadow reaches past the covering rect")
_assert_identical([20, 16, 160, 120, 20, 16, 160, 120], false, 0)
```

</details>

#### strictly contained window — the cull case

- strictly contained window — the cull case
- upper window clears the lower one's shadow band too


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("strictly contained window — the cull case")
step("upper window clears the lower one's shadow band too")
_assert_identical([20, 14, 160, 120, 10, 8, 180, 136], false, 1)
```

</details>

#### covered by the UNION of two windows, by neither alone

- covered by the UNION of two windows, by neither alone
- exact region subtraction, not a bounding-box guess


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("covered by the UNION of two windows, by neither alone")
step("exact region subtraction, not a bounding-box guess")
_assert_identical([16, 12, 160, 120, 0, 6, 160, 136, 36, 6, 160, 136], false, 1)
```

</details>

#### partial overlap — must NOT be culled

- partial overlap — must NOT be culled
- a false cull here shows up as missing pixels


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("partial overlap — must NOT be culled")
step("a false cull here shows up as missing pixels")
_assert_identical([5, 5, 160, 120, 35, 25, 160, 120], false, 0)
```

</details>

#### disjoint windows — nothing culled

- disjoint windows — nothing culled


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("disjoint windows — nothing culled")
_assert_identical([5, 5, 160, 120, 175, 15, 160, 120], false, 0, 340)
```

</details>

#### occluder one pixel short of covering — must NOT be culled

- occluder one pixel short of covering — must NOT be culled
- off-by-one in the coverage test is caught whole-buffer


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("occluder one pixel short of covering — must NOT be culled")
step("off-by-one in the coverage test is caught whole-buffer")
_assert_identical([12, 10, 160, 120, 12, 10, 165, 125], false, 0)
```

</details>

#### single window and empty desktop

- single window and empty desktop


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("single window and empty desktop")
_assert_identical([20, 20, 160, 120], false, 0)
_assert_identical([], false, 0)
```

</details>

#### whole-framebuffer equivalence, content-bearing windows
_PIXEL_SURFACE windows are the expensive path culling skips._

#### occluded pixel-surface window — the expensive cull

- occluded pixel-surface window — the expensive cull
- its per-pixel put_pixel blit is skipped entirely


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("occluded pixel-surface window — the expensive cull")
step("its per-pixel put_pixel blit is skipped entirely")
_assert_identical([20, 14, 160, 120, 10, 8, 180, 136], true, 1)
```

</details>

#### two stacked pixel-surface windows — NOT culled

- two stacked pixel-surface windows — NOT culled


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("two stacked pixel-surface windows — NOT culled")
_assert_identical([20, 16, 160, 120, 20, 16, 160, 120], true, 0)
```

</details>

#### pixel-surface window partially overlapping another

- pixel-surface window partially overlapping another


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-OS
step("pixel-surface window partially overlapping another")
_assert_identical([5, 5, 160, 120, 35, 25, 160, 120], true, 0)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Hardware & OS |
| Status | Active |
| Source | `test/01_unit/os/compositor/compositor_occlusion_spec.spl` |
| Updated | 2026-12-14 |
| Runner | Headless compositor |

## Overview

Tests covering WS-D6 compositor occlusion culling.
- WS-D6 compositor occlusion culling

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-OS`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `75948abaf83063887658dfa50f89a647629627ac9680cbe9a425a6e6e9d7654a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Previous generated source SHA-256: `75948abaf83063887658dfa50f89a647629627ac9680cbe9a425a6e6e9d7654a`.
<!-- sspec-maintain:provenance:end -->
