#!/usr/bin/env python3
"""Observe a focused state/opcode variation in the GHDL RV32 NVMe endpoint."""

import argparse
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from itertools import groupby


UNIT = "tb_rv32_nvme_host_axi_mmio"
DUT = f"/{UNIT}/dut"
MAILBOX = "s_mailbox"
COMPLETE = [MAILBOX, *(["s_cqe_aw_w", "s_cqe_b"] * 4)]
COVERAGE_COMMANDS = ("0x06", "0x02")
COVERAGE_STATES = (MAILBOX, "s_cqe_aw_w", "s_cqe_b")
COVERAGE_NOTE = "Modeled firmware; only opcodes 0x06 and 0x02 and mailbox/CQE completion states"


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


def coverage_counts(observations):
    pairs = {(opcode, state) for _, opcode, state, _ in observations}
    if not pairs or any(opcode not in COVERAGE_COMMANDS or state not in COVERAGE_STATES
                        for opcode, state in pairs):
        raise ValueError("empty or out-of-domain coverage observations")
    return (len({opcode for opcode, _ in pairs}),
            len({state for _, state in pairs}), len(pairs))


def render_coverage_spec(caret_spec, template, revision, counts):
    header, sep, _ = caret_spec.partition('\ndescribe "Caret Traceability View system journeys":')
    if not sep:
        raise ValueError("Caret coverage fixture has no shared test preamble")
    replacements = {
        "REVISION": json.dumps(revision), "NOTE": json.dumps(COVERAGE_NOTE),
        "CMD_BITS": str(len(COVERAGE_COMMANDS).bit_length() - 1),
        "TOTAL_STATES": str(len(COVERAGE_STATES)),
    }
    for lane, prefix in (("baseline", "BASE"), ("variant", "VAR")):
        for field, value in zip(("VALUES", "STATES", "PAIRS"), counts[lane], strict=True):
            replacements[f"{prefix}_{field}"] = str(value)
    if set(re.findall(r"@([A-Z_]+)@", template)) != replacements.keys():
        raise ValueError("unexpected Caret coverage template fields")
    case = re.sub(r"@([A-Z_]+)@", lambda match: replacements[match[1]], template)
    return header + '\ndescribe "Source-bound Caret RV32 waveform coverage":\n' + case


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
        git = tool("git")
        checker = repo / "scripts/check/git_input_verifier.py"
        static_inputs = {"git": git, "ghdl": ghdl, "ghwdump": dump, "gate": gate,
                         "git_input_verifier": checker, "endpoint": rtl / "rv32_nvme_axi.vhd",
                         "testbench": rtl / f"{UNIT}.vhd",
                         "caret_spec": repo / "test/03_system/app/llm_caret/feature/caret_traceability_view_spec.spl",
                         "caret_case": repo / "test/fixtures/traceability/j08_rv32_wave_case.spl"}
        input_digests = {name: file_digest(path) for name, path in static_inputs.items()}
        git_head = [git, "--no-replace-objects", "-C", repo, "rev-parse", "--verify", "HEAD"]
        git_env = {key: value for key, value in os.environ.items() if not key.upper().startswith("GIT_")}
        checkout_head = subprocess.check_output(git_head, env=git_env, text=True).strip()
        helper_source = subprocess.check_output(
            [git, "--no-replace-objects", "-C", repo, "show", f"{checkout_head}:scripts/check/git_input_verifier.py"],
            env=git_env,
        )
        if helper_source != checker.read_bytes():
            raise ValueError("Git input verifier differs from the checkout commit")
        helper = {}
        exec(compile(helper_source, str(checker), "exec"), helper)
        verify_git_inputs = helper["verify_git_inputs"]

        inventory = [static_inputs[name].relative_to(repo).as_posix()
                     for name in ("gate", "git_input_verifier", "endpoint", "testbench", "caret_spec", "caret_case")]
        verify_git_inputs(repo, checkout_head, repo, inventory, git, input_digests["git"], require_head=True)
        output.mkdir()
        run([ghdl, "--version"], output, "ghdl-version.txt")
        rows = []
        counts = {}
        for lane, options, second in (
            ("baseline", [], 0x56780006),
            ("variant", ["-gSECOND_OPCODE=2"], 0x56780002),
        ):
            trace = simulate(ghdl, dump, rtl, output / lane, options, "2us", complete=True)
            seen = list(observations(*trace, second, 2_000_000_000))
            rows.extend((lane, *row) for row in seen)
            counts[lane] = coverage_counts(seen)
        if counts != {"baseline": (1, 3, 3), "variant": (2, 3, 6)}:
            raise ValueError(f"unexpected coverage counts: {counts}")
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
        spec = render_coverage_spec(static_inputs["caret_spec"].read_text(encoding="utf-8"),
                                    static_inputs["caret_case"].read_text(encoding="utf-8"), checkout_head, counts)
        (output / "caret_rv32_wave_spec.spl").write_text(spec, encoding="utf-8", newline="\n")
        if input_digests != {name: file_digest(path) for name, path in static_inputs.items()}:
            raise ValueError("source or simulator changed during waveform capture")
        verify_git_inputs(repo, checkout_head, repo, inventory, git, input_digests["git"], require_head=True)
        artifact_digests = {
            path.relative_to(output).as_posix(): file_digest(path)
            for lane in ("baseline", "variant", "truncated")
            for path in sorted((output / lane).iterdir())
            if path.suffix in {".log", ".ghw", ".txt"}
        }
        for name in ("ghdl-version.txt", "observed-state-opcode.csv", "caret_rv32_wave_spec.spl"):
            artifact_digests[name] = file_digest(output / name)
        digests = ",\n".join(f'  {{ name: {json.dumps(name)}, sha256: "{digest}" }}'
                             for name, digest in (input_digests | artifact_digests).items())
        coverage = "".join(f"{lane}_{metric}: {value}\n" for lane, values in counts.items()
                           for metric, value in zip(("input_values", "fsm_states", "distinct_pairs"), values, strict=True))
        (output / "receipt.sdn").write_text(
            'schema: "simple.language-reference-j08-wave-evidence/v2"\n'
            f'checkout_head: {json.dumps(checkout_head)}\n'
            'target: "rv32-nvme-axi-h1-endpoint"\nfirmware: "testbench_model"\n'
            f'reduced_domain_note: {json.dumps(COVERAGE_NOTE)}\n'
            f'command_values: {json.dumps(COVERAGE_COMMANDS)}\n'
            f'fsm_states: {json.dumps(COVERAGE_STATES)}\n'
            f'{coverage}truncated_wave: "refused"\n'
            f"artifacts: [\n{digests}\n]\n", encoding="utf-8"
        )
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"FAIL RV32 NVMe waveform gate: {error}\n")
    print("PASS RV32 NVMe modeled-firmware waveform: 3 baseline pairs, 6 variant pairs, truncated refused")


if __name__ == "__main__":
    main()
