# RV32 BSCANE2 tunnel RTL simulation, 2026-12-21

The stock gate passed at release commit
`6d38d5c2f1835695f4c2a88571928c8a16939172`, tree
`3b2fd82dab8604afde4b1522a12544fd6e957958`, using 13 Git inputs.
GHDL 5.1.1 mcode (GNAT 13.3.0) ran on WSL2 Linux 6.18.58.1,
x86-64. The fixture targets the RV32 debug bridge in VHDL-08.

The testbench drove the simulated BSCANE2 USER port, including
the serial framing. The stock `bscane2_tap_bridge` decoded the
frames and drove the real inner TAP through the packaged debug
chain. The test asserted equality of the full 32-bit returned
IDCODE to `0x15350067` and emitted its single pass marker at
simulated 23,820 ns. GHDL finished at that timestamp. Four
IEEE `numeric_std` warnings reported metavalues at time zero.
There were no assertion errors, and the gate exited 0.

The wrapper set a 20 ms simulated stop time and ran inside a
60 s wall-clock timeout. GNU time measured 4.63 s elapsed and
464,708 KiB peak RSS for analysis, elaboration and simulation.
This receipt covers the bridge and inner TAP, with a simulated
primitive at the boundary. The test does not exercise DMI or halt
and step via the tunnel. Physical board, Vivado, OpenOCD and
firmware execution are outside this receipt.

## Replay

Use the pinned GHDL 5.1.1 mcode distribution and a fresh writable
Linux scratch directory. Run from a Git checkout with the tested
release object. The wrapper clears its output path, so pass only
the fresh run directory shown below.

```sh
set -eu
: "${GHDL_ROOT:?Set GHDL_ROOT to the pinned GHDL mcode distribution root}"
rev=6d38d5c2f1835695f4c2a88571928c8a16939172
run=$(mktemp -d /dev/shm/langref-bscane2.XXXXXX)
mkdir "$run/source" "$run/tmp"
export TMPDIR="$run/tmp" LC_ALL=C PATH="$GHDL_ROOT/bin:/usr/bin:/bin"
unset GHDL_PREFIX LD_PRELOAD LD_LIBRARY_PATH
wrapper=scripts/fpga/ghdl_validate_bscan_tunnel.shs
set -- "$wrapper" examples/09_embedded/fpga_riscv/rtl/rv32_exec_core.vhd
for unit in jtag_tap dmi_bus debug_registers riscv_dtm riscv_debug_module \
    sba_test_mem hart_core_glue jtag_debug_chain bscane2_stub \
    bscane2_tap_bridge tb_bscane2_bridge
do
    set -- "$@" "src/lib/hardware/debug/$unit.vhd"
done
git archive "$rev" -- "$@" >"$run/source.tar"
tar -xf "$run/source.tar" -C "$run/source"
test "$(sha256sum "$GHDL_ROOT/bin/ghdl" | cut -d ' ' -f 1)" = \
    64424554ed3736fb81ff5cebfb33971ca3689d9706450f93c7401048c45f2921
(
    cd "$GHDL_ROOT/lib/ghdl"
    test -z "$(find . ! -type d ! -type f -print -quit)"
    find . -type f -print0 | sort -z | xargs -0 sha256sum |
        awk '{ print substr($0, 69) "\t" substr($0, 1, 64) }' | sort
) >"$run/ghdl-library.sha256"
test "$(sha256sum "$run/ghdl-library.sha256" | cut -d ' ' -f 1)" = \
    09dc1b280b21252e65b4fa679d7c50905873db7f68c81587e4b1aae9b96871e0
test ! -e "$run/simulation" && test ! -L "$run/simulation"
BSCAN_RUN_DIR="$run/simulation" timeout -k 5 60 /usr/bin/time -v \
    -o "$run/stock.time" sh "$run/source/$wrapper"
grep -F 'BSCANE2 TUNNEL SELF-CONSISTENT PASS: IDCODE 0x15350067' \
    "$run/simulation/tb_bscane2_bridge.log"
```

## Recorded identifiers

Retained inputs, simulation outputs, memory initialization files
and the GHDL analysis index are under
`C:/dev/wt/langref-probes/bscane2-rtl-6d38d5c2`.

| Artifact | SHA-256 |
| --- | --- |
| `source.tar` | `1e6c34e7171ece061654ae48d0dfd4e4a8995dea8428f4d2aa8173f1988425d9` |
| `source-blobs.txt` | `b7dc786afaabd7577ba7284564ebfcbaeb70c07e47690eb6af4633aae2f1ec17` |
| `ghdl-library.sha256` | `09dc1b280b21252e65b4fa679d7c50905873db7f68c81587e4b1aae9b96871e0` |
| `tb_bscane2_bridge.log` | `c74f694c69fa4ed142804f028b902cf6835594f187ba4f9fbb36cecd39bcf0c6` |
| `stock.stdout.log` | `6d17775b1883d6a31e02ad3e047ad7ea4bcbcd0bbf8a763f75a8c18d8c3b12b9` |
| `stock.time` | `32866779f455c262ccacc2e980ee19ad124c31d8c9cb7e03e0b390d3e3f8d41f` |
| `run-once.sh` | `a342c7ebb23a345eb12f3d381c4ac605a5c5b292a39c061ea16dbfe010494356` |
| `raw.sha256` | `8821c02c06332b4f32b52fde3a4144c4e72f8978f4a44cec3cbed37f5874f151` |
