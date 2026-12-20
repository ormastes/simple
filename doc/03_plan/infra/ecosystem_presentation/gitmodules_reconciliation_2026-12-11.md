# .gitmodules vs tree reconciliation (2026-12-11)

Branch: `work/gitmodules-recon-20261211`
Base / recon HEAD: `2a71dcb4d98d` (`origin/release/1.0.0`)
Method: `git config -f .gitmodules` for each `path` and `url`; `git ls-tree HEAD -- <path>` for the tree mode. File count = `git ls-tree -r --name-only HEAD -- <path> | wc -l` for ordinary directories only.

## Summary

| Bucket | Count |
|---|---|
| Entries in `.gitmodules` | 19 |
| Gitlink (`160000 commit`) | 3 |
| Ordinary directory (`040000 tree`) | 10 |
| Absent from HEAD tree | 6 |

Files under the 10 ordinary directories: 755 total.

## Entries

| path | url (as in .gitmodules) | ls-tree mode | type | file count |
|---|---|---|---|---|
| .spipe/spipe | ../Spipe.git | 160000 | commit | - |
| examples/06_io/restaurant_webapp | ../simple-restaurant.git | 040000 | tree | 39 |
| examples/07_ml/simple_deeplearning_study | ../simple_deeplearning_study.git | 040000 | tree | 21 |
| examples/07_ml/svllm | ../svllm.git | 040000 | tree | 5 |
| examples/08_gpu/simple_cuda_example | ../simple_cuda_example.git | 160000 | commit | - |
| examples/09_embedded/baremetal | ../simple-baremetal.git | ABSENT | - | - |
| examples/09_embedded/fpga_riscv | ../simple-riscv.git | 040000 | tree | 40 |
| examples/09_embedded/mllvm_qemu_rtl | ../simple-mllvm-qemu-rtl.git | ABSENT | - | - |
| examples/09_embedded/qemu | ../simple-qemu.git | ABSENT | - | - |
| examples/09_embedded/simple_os | ../simple-os.git | 040000 | tree | 323 |
| examples/10_tooling/korean_stock_mcp | ../korean_stock_mcp.git | 040000 | tree | 13 |
| examples/10_tooling/llm_cli_tools | ../simple-llm-cli-tools.git | 040000 | tree | 37 |
| examples/10_tooling/obsidian-search | ../simple_obsidian_tools.git | 040000 | tree | 67 |
| examples/10_tooling/simple_ide | ../simple-ide.git | ABSENT | - | - |
| examples/10_tooling/trace32_tools | ../trace32_tools.git | 040000 | tree | 178 |
| examples/11_advanced/browser | ../simple-browser.git | ABSENT | - | - |
| examples/11_advanced/simple_db | ../simple-spostgre.git | ABSENT | - | - |
| registry | https://github.com/ormastes/simple_registry.git | 160000 | commit | - |
| src/lib/nogc_async_mut/payment | ../simple-payment.git | 040000 | tree | 32 |
