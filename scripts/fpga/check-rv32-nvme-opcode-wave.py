#!/usr/bin/env python3
"""Observe a focused state/opcode variation in the GHDL RV32 NVMe endpoint."""

import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
from itertools import groupby


UNIT = "tb_rv32_nvme_host_axi_mmio"
DUT = f"/{UNIT}/dut"
MAILBOX = "s_mailbox"
COMPLETE = [MAILBOX, *(["s_cqe_aw_w", "s_cqe_b"] * 4)]


class IncompleteTrace(ValueError):
    """A trace stopped before the expected two completed commands."""


def run(argv, directory, log_name):
    with (directory / log_name).open("wb") as output:
        subprocess.run(argv, cwd=directory, stdout=output, stderr=subprocess.STDOUT, check=True)


def signal_ids(hierarchy, name, width):
    path = re.escape(f"{DUT}/{name}")
    matches = re.findall(rf"^signal {path}: [^\r\n]+: #(\d+)(?:-#(\d+))?$", hierarchy, re.M)
    if len(matches) != 1:
        raise ValueError(f"expected one waveform signal at {DUT}/{name}")
    first, last = matches[0]
    ids = range(int(first), 1 + int(last or first))
    if len(ids) != width:
        raise ValueError(f"unexpected width for {DUT}/{name}: {len(ids)}")
    return ids


def observations(dump, state_id, word_ids, queue_id, index_ids, second_word, cutoff_fs):
    values = {}
    state = None
    active = None
    completed = []
    time = None
    changes = []
    for line in dump.splitlines():
        tick = re.fullmatch(r"Time is (\d+) fs", line)
        if tick:
            time = int(tick.group(1))
        update = re.fullmatch(r"#(\d+): ('[^']'|s_\w+) \(\d+\)", line)
        if time is not None and update:
            changes.append((time, int(update.group(1)), update.group(2).strip("'")))
    if time != cutoff_fs or not any(
        signal == state_id and value == "s_fetch_r" for _, signal, value in changes
    ):
        raise ValueError("waveform does not show the expected capture limit and RTL fetch")
    for time, updates in groupby(changes, key=lambda update: update[0]):
        values.update((signal, value) for _, signal, value in updates)
        next_state = values.get(state_id)
        if next_state == state:
            continue
        if next_state == MAILBOX:
            index = int("".join(values[i] for i in index_ids), 2)
            if state != "s_fetch_r" or index != 15 or values[queue_id] != "0" or active:
                raise ValueError(f"unqualified mailbox entry at {time} fs")
            word = int("".join(values[i] for i in word_ids), 2)
            active = (word, [])
        if active and next_state in COMPLETE:
            active[1].append((next_state, time))
        if active and next_state in {"s_idle", "s_fetch_ar"}:
            completed.append(active)
            active = None
        state = next_state
    if active or len(completed) != 2:
        raise IncompleteTrace("expected two completed SQEs")
    if [word for word, _ in completed] != [0x12340006, second_word]:
        raise ValueError("unexpected SQE command words")
    for word, sequence in completed:
        if [state for state, _ in sequence] != COMPLETE:
            raise ValueError(f"incorrect CQE state sequence for {word:08x}")
        yield from ((f"0x{word:08x}", f"0x{word & 0xff:02x}", state, time)
                    for state, time in sequence)


def simulate(ghdl, dump, rtl, directory, opcode_option, stop_time, complete):
    directory.mkdir()
    if complete:
        for command, log_name in (
            ([ghdl, "-a", "--std=08", rtl / "rv32_nvme_axi.vhd", rtl / f"{UNIT}.vhd"], "analysis.log"),
            ([ghdl, "-e", "--std=08", UNIT], "elaboration.log"),
        ):
            run(command, directory, log_name)
        workdir = "."
    else:
        workdir = "../variant"
    run([ghdl, "-r", "--std=08", f"--workdir={workdir}", UNIT, *opcode_option,
         "--assert-level=error", f"--stop-time={stop_time}", "--wave=sim.ghw"], directory, "sim.log")
    marker_count = len(re.findall(r": RV32_NVME_HOST_AXI_PASS\s*$",
                                  (directory / "sim.log").read_text(encoding="utf-8"), re.M))
    if marker_count != int(complete):
        raise ValueError(f"unexpected fixture completion status in {directory}")
    run([dump, "-H", "sim.ghw"], directory, "hierarchy.txt")
    hierarchy = (directory / "hierarchy.txt").read_text(encoding="utf-8")
    state, word, queue, index = (
        signal_ids(hierarchy, name, width)
        for name, width in (("state_q", 1), ("sqe_q", 512), ("qid_q", 1), ("fetch_index_q", 5))
    )
    word = word[:32]
    selection = ",".join(f"{ids.start}-{ids.stop - 1}" if len(ids) > 1 else str(ids.start)
                         for ids in (state, word, queue, index))
    run([dump, "-s", "-f", selection, "sim.ghw"], directory, "signals.txt")
    return ((directory / "signals.txt").read_text(encoding="utf-8"),
            state.start, word, queue.start, index)


def tool(name):
    path = shutil.which(name)
    if not path:
        raise ValueError(f"tool not found: {name}")
    return Path(path).resolve()


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog=("Use GHDL and ghwdump from the same installation. "
                "The new output directory retains baseline, variant and truncated waves, "
                "the state/opcode CSV and the source-bound SDN receipt. "
                "The gate observes modeled firmware and does not establish firmware opcode semantics."),
    )
    parser.add_argument("--output", type=Path, required=True, help="new directory for raw waves and receipt")
    parser.add_argument("--ghdl", default="ghdl")
    parser.add_argument("--ghwdump", default="ghwdump")
    args = parser.parse_args()
    output = args.output.resolve()
    gate = Path(__file__).resolve()
    repo = gate.parents[2]
    rtl = repo / "examples/09_embedded/fpga_riscv/rtl"
    try:
        ghdl, dump = tool(args.ghdl), tool(args.ghwdump)
        static_inputs = {"ghdl": ghdl, "ghwdump": dump, "gate": gate,
                         "endpoint": rtl / "rv32_nvme_axi.vhd", "testbench": rtl / f"{UNIT}.vhd"}
        input_digests = {name: file_digest(path) for name, path in static_inputs.items()}
        git_head = ["git", "-C", repo, "rev-parse", "--verify", "HEAD"]
        checkout_head = subprocess.check_output(git_head, text=True).strip()
        output.mkdir()
        run([ghdl, "--version"], output, "ghdl-version.txt")
        rows = []
        pair_counts = []
        for lane, options, second in (
            ("baseline", [], 0x56780006),
            ("variant", ["-gSECOND_OPCODE=2"], 0x56780002),
        ):
            trace = simulate(ghdl, dump, rtl, output / lane, options, "2us", complete=True)
            seen = list(observations(*trace, second, 2_000_000_000))
            rows.extend((lane, *row) for row in seen)
            pair_counts.append(len({(opcode, state) for _, opcode, state, _ in seen}))
        if pair_counts != [3, 6]:
            raise ValueError(f"unexpected distinct pair counts: {pair_counts}")
        trace = simulate(ghdl, dump, rtl, output / "truncated", ["-gSECOND_OPCODE=2"], "700ns", complete=False)
        try:
            list(observations(*trace, 0x56780002, 700_000_000))
        except IncompleteTrace:
            pass
        else:
            raise ValueError("truncated waveform was accepted")
        table = io.StringIO()
        writer = csv.writer(table, lineterminator="\n")
        writer.writerow(("lane", "sqe_dw0", "opcode", "rtl_state", "time_fs"))
        writer.writerows(rows)
        (output / "observed-state-opcode.csv").write_text(table.getvalue(), encoding="utf-8")
        if input_digests != {name: file_digest(path) for name, path in static_inputs.items()}:
            raise ValueError("source or simulator changed during waveform capture")
        if subprocess.check_output(git_head, text=True).strip() != checkout_head:
            raise ValueError("checkout HEAD changed during waveform capture")
        artifact_digests = {
            path.relative_to(output).as_posix(): file_digest(path)
            for lane in ("baseline", "variant", "truncated")
            for path in sorted((output / lane).iterdir())
            if path.suffix in {".log", ".ghw", ".txt"}
        }
        for name in ("ghdl-version.txt", "observed-state-opcode.csv"):
            artifact_digests[name] = file_digest(output / name)
        digests = ",\n".join(f'  {{ name: {json.dumps(name)}, sha256: "{digest}" }}'
                             for name, digest in (input_digests | artifact_digests).items())
        (output / "receipt.sdn").write_text(
            'schema: "simple.language-reference-j08-wave-evidence/v1"\n'
            f'checkout_head: {json.dumps(checkout_head)}\n'
            'target: "rv32-nvme-axi-h1-endpoint"\nfirmware: "testbench_model"\n'
            'baseline_distinct_pairs: 3\nvariant_distinct_pairs: 6\ntruncated_wave: "refused"\n'
            f"artifacts: [\n{digests}\n]\n", encoding="utf-8"
        )
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"FAIL RV32 NVMe waveform gate: {error}\n")
    print("PASS RV32 NVMe modeled-firmware waveform: 3 baseline pairs, 6 variant pairs, truncated refused")


if __name__ == "__main__":
    main()
