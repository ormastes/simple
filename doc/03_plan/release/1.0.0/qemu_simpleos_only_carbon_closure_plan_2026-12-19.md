# `release/1.0.0` Wave 2 Carbon Closure Plan — QEMU & SimpleOS-Only Bugs & TODOs (2026-12-19)

**Base SHA (`W2_BASE_SHA`):** `afa0698bcd442632fe577ec702a3fc22719b98d9` (immediately after merged Wave 1 PR `#18618`)  
**Host:** `thor` (`linux_aarch64_thor`)  
**Coordinator Worktree:** `/home/yoon/dev/simple-wt-qs-coord` (`work/rel100-qemu-simpleos-carbon-closures-20261219`)  

## Host Capability Gate (`thor`)
- **Available:** `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple` (SHA-256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`), `/home/yoon/.cargo/bin/cargo` + `rustc`, `/usr/lib/llvm-23/bin/clang` + `ld.lld`, `/usr/bin/gcc`, `/usr/bin/aarch64-linux-gnu-gcc`, `/usr/share/AAVMF`, `sh`, `python3`, `git` (2.43.0), `gh`.
- **Unavailable (excluded from closures):** `qemu-system-x86_64`, `qemu-system-aarch64`, `qemu-system-riscv64` (not installed; no passwordless sudo), `OVMF`, `OpenSBI`, Vulkan ICD, CUDA runtime (`cuInit=100`), physical boards, and Stage-2/3/4 pure-Simple bootstrap.

## Parallel Disjoint Lanes

| Lane | Worktree | Scope |
|------|----------|-------|
| `Q1-simpleos-software` | `/home/yoon/dev/simple-wt-qs-Q1` | 5 bugs (`simpleos_http_ssh_capability_manifest_unwired_2026-08-21`, `simpleos_target_struct_receiver_valid_missing_2026-08-11`, `simpleos_ssp_codegen_feature_lag_2026-06-28`, `aes_gcm_encrypt_length_unchecked_and_rewound_hardening_2026-11-13`, `native_jit_crypto_tls13_pbkdf2_no_extern_c_implementation`) + read-only audit of TODOs `#1184, #1189, #1159, #1359` |
| `Q2-baremetal-riscv` | `/home/yoon/dev/simple-wt-qs-Q2` | 6 bugs (`optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31`, `riscv_gen2_stateful_retire_lineage_contract_2026-08-12`, `f27_manual_continuation_riscv_formal_overlay_workaround_2026-11-22`, `linux_riscv32_hosted_unsupported_2026-11-20`, `riscv_gen2_qualification_receipt_authority_2026-08-12`, `starfive_dtb_policy_rv64_object_link_2026-08-20`) + read-only audit of TODOs `#1367, #1203, #1196, #1198` |
| `Q3-qemu-simpleos-audit-and-todos` | `/home/yoon/dev/simple-wt-qs-Q3` | 6 bugs (`shim_init_keepalive_function_ptr_cast_breaks_interpreter_2026-08-06`, `char_code_at_quadratic_scan_and_core_string_ascii_probe_2026-07-30`, `sfnt_fvar_option_match_nil_baremetal_2026-08-04`, `native_tuple_spill_clobber_across_call_2026-07-19`, `simpleos_freestanding_kernel_elf32_wrap_and_weak_gate_overbroad_2026-08-06`, `boot_layout_a9_board_blocked_2026-09-19`) + read-only audit of TODOs `#1190, #1277, #1467, #1444, #1471, #1162, #1243, #1194, #0` |

## Mandatory Rules (Tracking v2 §9 + CU-015)
- Workers NEVER edit `doc/08_tracking/todo/todo_db.sdn` or `doc/08_tracking/bug/bug_db.sdn`.
- Every `closed` bug MUST include `close_evidence reproducer=<path>_spec.spl prevention=<path>_spec.spl` in `bug_investigation_logs` pointing to **two distinct existing passing `_spec.spl` files**, and pass both `sh scripts/check/check-bug-close-evidence.shs afa0698bcd442632fe577ec702a3fc22719b98d9..HEAD` and `sh scripts/check/check-bug-status-consistency.shs`.
- Any item strictly requiring `qemu-system-*`, OVMF, OpenSBI, physical board, or Stage-4 bootstrap stays `HELD` (`verification_pending` or `open`) with fresh `linux_aarch64_thor` sub-gate receipts and concrete `bug_blockers` (e.g., `blk_qemu_system_not_installed_on_thor`).
- Reseal every edited `.sdn` shard via `sh scripts/check/reseal-sdn-crc32.shs <file.sdn>` and verify the old `.xxh3_*.csm` is deleted and replaced cleanly by the single new `.csm`.
