# Simple Orchestrator Network Boot Guide (`netboot-*`)

All `netboot-*` commands run through `src/app/cli/orchestrator_entry_v1.spl` and emit canonical SDN (`orchestration.simple/v1`).

## Quickstart
```sh
orchestrator netboot-help
orchestrator netboot-init --root=/srv/netboot
orchestrator netboot-host-bind --root=/srv/netboot --host-id=lab-guest-a --label=xeon-64 --arch=x86_64_uefi --mac=52:54:00:12:34:56 --ip=192.0.2.21 --uefi=true
orchestrator netboot-profile-add --root=/srv/netboot --name=lab-diskless-a --mode=diskless_image --image=lab-linux-r1 --server=lab-boot --state-vol=state-a --policy=deny_all_local_writes
orchestrator netboot-plan --root=/srv/netboot --host-id=lab-guest-a --profile=lab-diskless-a
orchestrator netboot-ipxe-script --root=/srv/netboot --profile=lab-diskless-a --base-url=https://192.0.2.10/boot --kernel=linux/vmlinuz --initrd=linux/initrd
orchestrator netboot-wol --mac=52:54:00:12:34:56 --dry-run=true
orchestrator netboot-volume-lease --root=/srv/netboot --volume-id=state-a --host-id=lab-guest-a --epoch=1
orchestrator netboot-cache-inspect --root=/srv/netboot --cache-id=cache-b
orchestrator netboot-autoinstall-render --os=ubuntu --instance-id=inst-1 --hostname=lab-c --disk=wwn-0x5000c50011223344 --enroll-url=https://192.0.2.10/enroll
```

## Safety Guarantees
- Diskless profiles reject `target_disk_ref`; cached profiles require an explicit `cache_profile_ref`.
- TFTP rejects `WRQ` (opcode 2) and any path traversal (`..`, `/`, `\`, control chars).
- HTTP range fetching requires `206` with exact `Content-Range`, pinned `ETag`, and SHA-256 verification.
- Single-writer host volumes enforce monotonic `fencing_epoch` before writer handoff.
- Corrupted disposable cache entries are quarantined and refetched cleanly from origin.
- Physical bare-metal PXE, Redfish BMC, Windows WinPE, FreeBSD VM, and SimpleOS hardware provisioning require separate target qualification.
