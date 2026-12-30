# riscv64: a command over SSH runs with the authority of the kernel

Status: open in ormastes/simple-os, fixed there on work/sshd-sec-20261222 by
86d0d3f (not landed). Not fixed here.

`src/os/apps/sshd/sshd.spl:273` (release/1.0.0 at 377737dd4f1) starts the program that a client
names in an `exec` request with `riscv64_fs_exec_spawn_capture(resolved, argv,
envp)`, implemented at `src/os/kernel/loader/riscv64_fs_exec_spawn.spl:205`. The call
takes a path and no account.

- The client must be logged in: this is not a way in without a login.
- Any logged-in account can start any program of the disk, and the program runs
  with the authority of the kernel, not with rights of the account. No role is
  asked for.

In this repository the call is in the history of `src/os/apps/sshd/sshd.spl`
since 323a1d713be (2026-08-14); its parent does not have the call. 34740e42a93
(2026-07-18) and 1d6c39a87e8 (2026-07-19) were named before; neither has it.
Whether an older riscv64 image started programs in another way was not checked,
so treat the date as the latest possible start, not as certain.

The SimpleOS sources moved to ormastes/simple-os on 2026-12-16; `src/os` here is
frozen and keeps the defect. Do not build a riscv64 image from it for a machine
that others can log in to.

Fix: a session starts programs only through `SshDaemon.program_launcher` and only
for accounts with the role `ssh-exec` or `ssh-shell`; no launcher is
plugged in, so every such request ends with 126. The lane that writes the
launcher must start programs with the rights of the account.
