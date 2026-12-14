# TUI & CLI Receipt Design — Simple Browser Agent `run-steps`

```text
+----------------------------------------------------------------------+
| simple browser run-steps <script.sdn> [--format=sdn|json]            |
|                         [--headless-render=none|cpu|vulkan]          |
|                         [--capture=<path.png>] [--theme=<id>]        |
+----------------------------------------------------------------------+
| verdict: "PASS" | "PRODUCT_FAIL" | "EXTERNAL_BLOCK" | "LAB_ERROR"    |
| presentation_mode: "headless_offscreen"                              |
| counts_toward_window_release: false                                  |
| backend_label: "none" | "cpu" | "vulkan"                             |
| vulkan_tier: "none" | "software" | "gpu_paint_diag_readback"         |
| steps |step_no, verb, target, status, detail|                        |
|   1, "open", "https://kr.twin.test/search", "PASS", "opened"         |
|   2, "ime_commit", "q", "PASS", "value=한국어"                       |
|   3, "type", "pw", "PASS", "value=[REDACTED]"                        |
+----------------------------------------------------------------------+
```

- Output is **SDN by default**; `--format=json` exports strict single-line JSON for non-Simple agents.
- Every sensitive password input, token query param, cookie header, and Bearer string renders as `[REDACTED]`.
- Challenge DOMs emit status `EXTERNAL_BLOCK` and exit cleanly without executing trailing steps.
