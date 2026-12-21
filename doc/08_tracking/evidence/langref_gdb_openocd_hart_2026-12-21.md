# GDB hardware-step replay through OpenOCD and GHDL, 2026-12-21

The changed stock runner was tested once from candidate
`bed0e10466f8fe3d64e126720ac1da1b9facb82f`, tree
`ba46b7f6bef1fbd5fc42b98a1108bc4f82d60b65`, on protected parent
`ec6a4ec9ed5211cc3f071fe88a7277561625caa6`. It sets the
GDB remote endpoint to `127.0.0.1:3333`. Ten other source inputs
match the first stock run at release `941f11bc56697938409922001af1bf1b3ae734ab`.

Both runs used Ubuntu GDB 15.1-1ubuntu1~24.04.1, OpenOCD
0.12.0-1build2, GHDL 5.1.1 mcode and Clang 18.1.3 on WSL2
Linux x86-64. Fifteen APT packages were initially requested.
Thirteen downloaded and matched their signed-index hashes.
Two stale package URLs returned 404. A private signed Noble
index supplied updated elfutils package records, and four
replacement or dependency packages brought the verified private
tool set to 17. Neither run installed system packages. The
stock clients ran with separate loopback-only network and
PID namespaces. The changed run left no listeners or matching
OpenOCD process.

| Boundary | First stock run | Changed stock run |
| --- | --- | --- |
| OpenOCD | Connected to GHDL over remote_bitbang, read IDCODE `0x15350067`, examined one hart and opened port 3333. | Connected, returned the same IDCODE and accepted a real GDB client. |
| GDB attach | `target extended-remote :3333` stopped on name resolution. | Reached the target and reported `PC_ATTACH=0x0`. OpenOCD reported DCSR cause 0 and said the target needed reset. |
| Hardware step and registers | No result. | The first hardware-monitor step landed at `0x80000004` and changed x10 from 0 to 42. The second advanced PC to `0x80000008`. The abstract register path returned x1 = 7 and GDB printed the register file. |
| Native RSP single-step and detach | No result. | Breakpoint insertion failed at `0x8000000a`, and GDB exited 1. The log reported the inferior detached. The scripted `E2E_DONE` marker was absent. |
| Stock verdict | Exit 1, 21.10 s, 464,136 KiB peak RSS. | Exit 0, `GDB_HART: ALL PASS`, 22.23 s, 464,048 KiB peak RSS. |

The stock verdict checks hardware DCSR stepping and register
readback. The stricter evidence wrapper required an affirmative
attach marker and returned 1 on the zero initial PC. The stock
runner reported native RSP single-step as blocked. This receipt
covers the tested hardware-monitor operation and register readback
using the real clients against the simulated hart. Initial reset
PC, a general clean GDB session, native RSP single-step, physical
boards and firmware remain separate claims.

## Replay

Use the exact package pins and hashes in the retained
`selected-apt-pins.tsv` and `selected-debs.sha256`, and extract
the verified packages into a private Linux sysroot. Use the pinned
GHDL distribution and verify it against the binary and library
inventory in `client-provenance.txt` and `client-ghdl-library.sha256`.
Run from a Git checkout containing the tested source object.

```sh
set -eu
: "${CLIENT_SYSROOT:?Set the privately extracted GDB/OpenOCD sysroot}"
: "${GHDL_ROOT:?Set the validated GHDL distribution root}"
rev=bed0e10466f8fe3d64e126720ac1da1b9facb82f
run=$(mktemp -d /dev/shm/langref-gdb-hart.XXXXXX)
mkdir "$run/source" "$run/tmp" "$run/fixture"
debug=src/lib/hardware/debug
set -- "$debug/run_native_gdb_hart.shs" "$debug/openocd_riscv_sim.cfg" \
    "$debug/openocd_bitbang_glue.c" examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd
for unit in jtag_tap riscv_dtm dmi_bus debug_registers riscv_debug_module sba_test_mem hart_core_glue
do
    set -- "$@" "$debug/$unit.vhd"
done
git archive "$rev" -- "$@" >"$run/source.tar"
tar -xf "$run/source.tar" -C "$run/source"
timeout -k 10 620 unshare --user --map-root-user --net --pid --fork --mount-proc \
    --kill-child=SIGKILL sh -eu -c '
        run=$1
        sysroot=$2
        ghdl_root=$3
        ip link set dev lo up
        test "$(ip -o link show | wc -l)" -eq 1
        test -z "$(ss -H -lnt)"
        export LC_ALL=C TMPDIR="$run/tmp" DEBUGINFOD_URLS= CC=/usr/bin/clang-18
        export PATH="$sysroot/usr/bin:$ghdl_root/bin:/usr/bin:/bin"
        export LD_LIBRARY_PATH="$sysroot/usr/lib/x86_64-linux-gnu:$sysroot/lib/x86_64-linux-gnu"
        /usr/bin/time -v -o "$run/stock.time" sh \
            "$run/source/src/lib/hardware/debug/run_native_gdb_hart.shs" "$run/fixture"
    ' replay "$run" "$CLIENT_SYSROOT" "$GHDL_ROOT"
```

## Strict native RSP replay

The monitor-only invocation above retains its existing scope. To qualify native
RSP stepping, use the same pinned clients and isolated replay with
`rev=aecf8cc059ddc38fe24ced22c7a5ad136ed1de19`. Replace the runner command
inside the isolated namespace with the invocation below. Leave
`$run/native-fixture` absent so strict mode can create it exclusively.

```sh
/usr/bin/time -v -o "$run/stock.time" sh \
  "$run/source/src/lib/hardware/debug/run_native_gdb_hart.shs" \
  --require-native "$run/native-fixture"
```

The strict gate requires an exact reset PC of `0x80000000`, zero GDB exit
without watchdog interruption, an ordered `stepi` return at `0x8000000c`
after the 32-bit NOP at `0x80000008`, and the marker printed after the
scripted detach. An implicit disconnect supplies no detach evidence. This
gate measures one native instruction step. Breakpoint patch and restore and
compressed stepping require separate tests.

On WSL2 with the same GDB 15.1, OpenOCD 0.12.0, GHDL 5.1.1 mcode and
Clang 18.1.3, the strict invocation returned 1 and recorded raw GDB exit 1
without watchdog intervention. GDB attached with PC zero. Both monitor steps
and register reads succeeded. The native `stepi` failed inserting a breakpoint
at `0x8000000a`, and the explicit detach marker was absent. The run took
22.55 s and 459,128 KiB peak RSS. Native RSP success remains blocked.

`C:/dev/wt/langref-probes/astra-native-rsp-ed84ed37` retains the replay,
pinned source and tool digests, raw transcripts, and GDB and wrapper statuses.
The raw GDB transcript SHA-256 is
`ec06773c70e3905b96570c367f2d1e91e8c334c2c42a88fdfdafb035eb5bcdd5`,
the receipt SHA-256 is
`654d2a4b99bd65b3b2df818763a07a8bea10d56ac32819d5f600f27a74a1b77a`,
and the artifact manifest SHA-256 is
`9adae0757bce22f72dcebb1cdc9c164e7192f739b3288ffea3f97b76f2cad797`.


## Recorded identifiers

The first attempt is retained under
`C:/dev/wt/langref-probes/gdb-openocd-hart-941f11bc`. The changed
attempt is retained under
`C:/dev/wt/langref-probes/gdb-openocd-loopback-bed0e104`. Both
directories include the source archive, package pins, launcher,
logs and terminal receipts.

| Artifact | SHA-256 |
| --- | --- |
| First raw manifest | `f4c7b9b14aff298e65b375cac313b53fad5d67d80ce842d542dd47446667304d` |
| First GDB log | `70a0b3525e7238bced7510b50df3866d5bdfac9653ebc32b99a41f3172ba337d` |
| First OpenOCD log | `ee3f162311d7ca36edd58023a60c14919f1dce66029f3bd6541e4b74a98c14d1` |
| Changed `source.tar` | `646f575fa7ea850b80ba94e9226d2d2b8e708cb5739d28f103fe6b34abda74f4` |
| Changed `stock-source-change.patch` | `700a8a966ee0be65ca021f8b70e2dd98e0feb78f429a735ac6852ba5a704bb50` |
| Changed `selected-debs.sha256` | `4e35d2307263f8a103f98fe024fb5a8515841ee0a7d246621d3c7bd2562b8438` |
| Changed `fixture/gdb.log` | `04962b3d229737f16ab7325e86b1ecaa763e32de36cc12b41ff93ad5724fb36a` |
| Changed `fixture/openocd.log` | `36a5247168a2f1089d70579ed9b76ff5da0b28cbf1de49de981ff357eec21a15` |
| Changed `stock.time` | `0243f99b7142c5796338cb7541c6b60a3fe5501fcd78ae64e0e488736789d492` |
| Changed `receipt.sdn` | `9bbb2a74a62fb45926641988417951996f39870e68f94f5b8149f0d6821dc3dd` |
| Changed `raw.sha256` | `b0b1911fb8e702a6fc0548bf80aa70bc62d366c408d5b91a237b27c0b50dd6da` |
