# Agent Tasks — `orchestrator_netboot`

- **Lane:** C (`orchestrator_netboot`)
- **Worktree:** `/home/yoon/dev/simple-wt-rel100-lane-c-orch-netboot`
- **Branch:** `work/rel100-orch-netboot-provisioning-20261227`
- **Sidecar lanes:** `N/A`
- **Merge owner:** Wave 2 Coordinator
- **Final reviewer:** Wave 2 Coordinator (PR exact-head review)

## Deliverables
1. 4 pure contract modules under `src/lib/common/contracts/orchestration/netboot_*.spl`
2. 3 runtime/store/server/command modules under `src/lib/nogc_sync_mut/orchestration/netboot_*.spl`
3. Non-frozen CLI hook in `src/app/cli/orchestrator_entry_v1.spl`
4. SPipe documentation suite + user guide
5. 6 executable specs (4 unit, 1 integration, 1 system) + `doc/06_spec` manual
