# RISC-V debug System Bus Access RTL simulation, 2026-12-21

The stock Stage 5 testbench `tb_sba` passed once at release commit
`941f11bc56697938409922001af1bf1b3ae734ab`, tree
`a3032d9d62ea1d6f9001af088c28c5cf0f607cb5`. GHDL 5.1.1 mcode
with GNAT 13.3.0 ran VHDL-08 on WSL2 Linux 6.18.58.1, x86-64.
The fixture drove production DMI and debug-module RTL against modeled
SBA memory. A preliminary check confirmed that unadmitted access
was refused.

| Check | Observed behavior |
| --- | --- |
| 1 | SBCS `0x2004080C` advertised 32-bit and 64-bit access and a 64-bit address. |
| 2 | A 64-bit read-on-address at `0x10` returned `0xA5A50000_00020002`. |
| 3 | A 32-bit write of `0xCAFEBABE` at `0x24` preserved the neighboring word. |
| 4 | Read-on-data streamed the expected words and three increments advanced SBADDRESS0 to `0x20`. |
| 5 | Invalid address and unsupported size set sticky errors 2 and 4. A pending error blocked another access, and write-one-to-clear reset both errors. |
| 6 | The fixture observed a busy window, dropped the busy write and cleared the sticky busy error. The in-flight read and modeled memory were unchanged. |

GHDL reported six ordered SBA checkpoints and one `JTAG STAGE5 PASS`
at simulated 2,675 ns. The simulator exited zero with empty stderr
and no assertion errors. A 30 s wall-clock guard covered analysis,
elaboration and simulation. GNU time recorded 1.88 s wall and
12,308 KiB peak RSS across all phases. Simulation alone took 0.47 s
wall and 12,308 KiB peak RSS.

The stimulus enters the DMI bus directly. Serial TAP framing,
debugger-client behavior, physical boards and firmware are
separate qualification gates.

## Replay

Use the pinned GHDL 5.1.1 mcode distribution on Linux. From a Git
checkout with the tested release object, stage the five committed
VHDL inputs in a fresh work directory. The retained evidence-side
`phase-commands.sh` records the ordinal GHDL commands. The commands
below execute the same committed testbench under the same bounds.

```sh
set -eu
: "${GHDL_ROOT:?Set GHDL_ROOT to the pinned GHDL mcode distribution root}"
rev=941f11bc56697938409922001af1bf1b3ae734ab
run=$(mktemp -d /dev/shm/langref-sba.XXXXXX)
mkdir "$run/source" "$run/tmp" "$run/work"
export TMPDIR="$run/tmp" LC_ALL=C PATH="$GHDL_ROOT/bin:/usr/bin:/bin"
unset GHDL_PREFIX LD_PRELOAD LD_LIBRARY_PATH
set --
for unit in dmi_bus debug_registers riscv_debug_module sba_test_mem tb_sba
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
        awk '{print substr($0, 69) "\t" substr($0, 1, 64)}' | sort
) >"$run/ghdl-library.sha256"
test "$(sha256sum "$run/ghdl-library.sha256" | cut -d ' ' -f 1)" = \
    09dc1b280b21252e65b4fa679d7c50905873db7f68c81587e4b1aae9b96871e0
timeout -k 5 30 /usr/bin/time -v -o "$run/stock.time" sh -eu -c '
    run=$1
    shift
    for src do
        ghdl -a --std=08 --workdir="$run/work" "$run/source/$src"
    done
    ghdl -e --std=08 --workdir="$run/work" tb_sba
    /usr/bin/time -v -o "$run/simulation.time" \
        ghdl -r --std=08 --workdir="$run/work" tb_sba --assert-level=error
' replay "$run" "$@" >"$run/simulation.stdout.log" 2>"$run/simulation.stderr.log"
grep -E 'CHECK[1-6] PASS|JTAG STAGE5 PASS|simulation finished' "$run/simulation.stdout.log"
```

## Recorded identifiers

The archive, five Git blob IDs, ordered commands, GHDL analysis
index, checkpoints, timing and raw output are retained under
`C:/dev/wt/langref-probes/rv32-sba-stage5-941f11bc`.

| Item | SHA-256 |
| --- | --- |
| `source.tar` | `add8c9dd8c8cc3a40ae15654fea19f3d03faab599dd903f22b98e5f49c289b25` |
| `source-blobs.txt` | `bd42ccce78a1d722a6f9acaf091d350915a05fff9cc5c156a33b1abd71869a57` |
| `ghdl-library.sha256` | `09dc1b280b21252e65b4fa679d7c50905873db7f68c81587e4b1aae9b96871e0` |
| `phase-commands.sh` | `3abee7c5c773c7b31291efa69e77ac6ec6518dd0a8e3beaf8d307869464a58be` |
| `build.log` | `6a30bce5209f5f1d2f81ceb7c30584b030f5fb26477c800b98a0753fa5f8fe3e` |
| `simulation.stdout.log` | `c2e6f18bc922a40c93cfddba711d6b3fbe2f0a2b4bac0c81b9d22aa4a2a7a6ab` |
| `stock.time` | `89eedebed42c2f988a75e6b55b60a3a509d3743a319644b5f57af151f65d0595` |
| `simulation.time` | `74815395387a7cabd09468592c850db79af2eb973ab2565dd39115c0ac60ef95` |
| `raw.sha256` | `47ef4a33d1068dea1bc44ff108eb603fdb2f8fe0e16d1a9b5e6812499a490f08` |
