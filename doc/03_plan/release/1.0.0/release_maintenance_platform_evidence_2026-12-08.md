# Release maintenance platform evidence, 2026-12-08

**Release 1.0.0 remains NOT READY.** TODO961 remains blocked on independent FreeBSD qualification. TODO962 remains blocked on SimpleOS guest and toolchain qualification. All 461 deferred per-item platform TODO intents remain inactive. These observations supply no new platform admission or tracker closure.

## Source-pinned workflow observations

GitHub job and step states were observed on 2026-12-07 UTC. Each row describes the listed commit and jobs.

| Workflow run | Source commit | Job evidence |
|---|---|---|
| [Windows MSVC rung 1](https://github.com/ormastes/simple/actions/runs/47833123523) | `7ecbae6ceb7fe61baaeab85c8cfbec5b68ce3b6e` | Job `146676930784` failed. Its supervised run timed out with exit 124 and zero handoff bytes. Darwin ARM64 `146676930835` and x86-64 `146676930861` completed their selection checks and skipped the climb step. |
| [Linux ARM64 and FreeBSD rung 1](https://github.com/ormastes/simple/actions/runs/47840742849) | `eb61c873261fb3eb2aa39d93cfa6565856abdf8f` | Linux ARM64 `146703428200` was running its climb. FreeBSD x86-64 `146703427242` was running its climb in the VM. Both jobs were in progress. |
| [SimpleOS build and QEMU smoke](https://github.com/ormastes/simple/actions/runs/47853618455) | `5f73795f3a2d23a1d1004661daa98f08f63fcf42` | ARM64 Phase 1 `146748591732` succeeded with a seed-built EFI hello. The x86-64 QEMU smoke `146748592416` failed its protected prerequisite. Three-architecture Phase 2 `146748592417` failed during strict Stage 2 host compilation. Full x86-64 bootstrap `146879171158` was skipped and the summary `146905540747` was queued. |
| [Darwin rung 1 dispatch](https://github.com/ormastes/simple/actions/runs/47879747306) | `c12ecb744a8fc7325af41450996c73602618aa2a` | Darwin x86-64 `146840950976` and ARM64 `146840951479` were both in progress at the climb step. |
| [Linux x86-64 rung 1 dispatch](https://github.com/ormastes/simple/actions/runs/47891277631) | `79ac921c14a90254ef1ae3b00f9930344c6d3c52` | The workflow dispatch was recorded. Linux x86-64 job `146881914050` was queued. |

The strict-host failure has an open, untriaged audit proposal pending owner identity review. The external audit fixture `C:/dev/wt/release-maintenance-audit-20261207/typed_receiver_map_type_5f73795f.spl` is unrun. Its SHA-256 is `b628696d11752cd477a7ddd2b2aaa778ded5d15d6e197f204586796ff1dd679e`.

## Tools and compiler RC76

The tools manifest at `dce36aacffef2fc602e8a20fcb75c04fecd620ba` records a top-level `ready` status and one qualified platform. Its Windows x86-64 MSVC entry is `partial`, with one of three tools successful and no MCP archive. The top-level count does not establish full Windows CLI admission. The separate compiler RC76 manifest remains at `7f9f9bc1d5a4fffc69c61d0f775f72b6f231f214`, with six qualified platforms and Windows MSVC listed as missing. [Compiler RC76 release](https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.76)

## Evidence hashes

The archive column hashes the original file bytes. The committed column hashes the LF text stored by Git.

| Evidence input | Archive SHA-256 | Committed LF SHA-256 |
|---|---|---|
| [simpleos_47853618455_failure_disposition_v2.sdn](inputs_2026-12-07/simpleos_47853618455_failure_disposition_v2.sdn) | `875132f0f33167a3d5f2fec3647520fc459fea9d16df1ca6b5928d55dded14c7` | `374df3fee918996590d3712306bd2fb58cb7f2abd8a6057ca5939eb3e791d7d4` |
| [msvc_47833123523_simpleos_arm_47853618455_disposition.sdn](inputs_2026-12-07/msvc_47833123523_simpleos_arm_47853618455_disposition.sdn) | `7a839f1c73a49ed4bd4c241894e76e6afa605d40368b0c55ee5193ab4dad0ebb` | `dc817be69642bfbf504e621b2a1d459dd7b4a4d43a515c03966959f86e98804f` |
| [simpleos_host_stage2_get_operand_type_ref_5f73795f.proposal.sdn](inputs_2026-12-07/simpleos_host_stage2_get_operand_type_ref_5f73795f.proposal.sdn) | `321330b05f1f1060fd8dd8dc7fe0ea9aa13bfdba833ca7fdef55014d831123d3` | `d40823f5ca0d2be06c1f8b150d3a745a3cce350de3ba2054ef84fa799a20a776` |
| [tools_rc76_platform_manifest_dce36aac.sdn](inputs_2026-12-07/tools_rc76_platform_manifest_dce36aac.sdn) | `bc58d59de8b119ae9cae15bf372d8a510c9601ed48f6d8f3ff4bcd87f9d2ac9d` | `bc58d59de8b119ae9cae15bf372d8a510c9601ed48f6d8f3ff4bcd87f9d2ac9d` |
