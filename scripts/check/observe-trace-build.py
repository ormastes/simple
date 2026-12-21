#!/usr/bin/env python3
"""Observe J13 process and file-open metadata on Linux.

Use a separate uninstrumented run for wall time and RSS. This observes named
process executions and successful read-capable Markdown opens, not file
contents, mmap/read activity, shell sourcing, or a performance verdict.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys


GATE = "trace-enforce-gate.shs"
SHELLS = {"sh", "bash", "dash", "ash", "ksh", "zsh", "busybox"}
CALLS = "execve,execveat,open,openat,openat2,creat,clone,clone3,fork,vfork,exit,exit_group"
CALL_NAMES = frozenset(CALLS.split(","))
QUOTED = r'"(?:[^"\\]|\\.)*"'
RETURN = re.compile(r"\) += (?:(\d+)(?:<(.+)>)?|(-1) [A-Z][A-Z0-9_]+ \([^()\n]*\))$")
TERMINAL = re.compile(r"\+\+\+ (?:exited with (\d+)|killed by (SIG[A-Z0-9]+)(?: \(core dumped\))?) \+\+\+")
RESUMED = re.compile(r"<\.\.\. (\w+) resumed>(.*)")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def gate_exec(name, line):
    if name == "execve":
        start = re.match(r"execve\((" + QUOTED + r"), \[", line)
    else:
        start = re.match(r"execveat\([^,]+, (" + QUOTED + r"), \[", line)
    require(start is not None, "unparsed execution")
    executable = start[1][1:-1].rsplit("/", 1)[-1]
    if name == "execveat" and not executable:
        descriptor = re.match(r"execveat\(\d+<([^<>]+)>,", line)
        require(descriptor is not None, "unresolved execveat descriptor")
        executable = descriptor[1].rsplit("/", 1)[-1]
    if executable == GATE:
        return True
    if executable not in SHELLS:
        return False
    argv = re.match(r"(" + QUOTED + r"(?:, " + QUOTED + r")*)(, \.\.\.)?\], ", line[start.end():])
    require(argv is not None, "unparsed shell arguments")
    args = [arg[1:-1] for arg in re.findall(QUOTED, argv[1])][1:]
    if executable == "busybox":
        if not args or args[0] not in SHELLS - {"busybox"}:
            return False
        args.pop(0)
    while args and args[0].startswith(("-", "+")):
        flags = args.pop(0)
        if flags == "--":
            break
        if flags.startswith("--"):
            require(flags in {"--noprofile", "--norc", "--posix", "--restricted"},
                    "unrecognized long shell option")
            continue
        if flags.startswith("-") and "c" in flags[1:]:
            return False  # A later direct exec is separately captured.
        if "s" in flags[1:]:
            return False  # The shell reads its script from stdin.
        if flags in {"-o", "+o", "-O", "+O"} and args:
            args.pop(0)
        elif flags not in {"-o", "+o", "-O", "+O"}:
            require("o" not in flags[1:] and "O" not in flags[1:],
                    "ambiguous combined shell option")
    if not args:
        require(argv[2] is None, "truncated shell script operand")
        return False
    require("\\" not in args[0], "ambiguous escaped shell script path")
    return args[0].rsplit("/", 1)[-1] == GATE


def scan(path):
    data = path.read_bytes()
    require(data.endswith(b"\n"), f"empty or truncated capture: {path.name}")
    lines = data.decode("utf-8").splitlines()
    terminal = TERMINAL.fullmatch(lines.pop())
    require(terminal is not None, f"missing exit marker: {path.name}")
    children = []
    execs = opens = 0
    initial_exec = None
    pending = None
    for line in lines:
        if line.startswith("--- "):
            require(line.endswith(" ---"), f"truncated signal: {path.name}")
            continue
        if line.endswith("<unfinished ...>"):
            require(pending is None, f"nested unfinished call: {path.name}")
            pending = line[:-len("<unfinished ...>")]
            continue
        if pending is not None:
            resume = RESUMED.fullmatch(line)
            require(resume is not None and pending.startswith(resume[1] + "("),
                    f"unmatched syscall resumption: {path.name}")
            line, pending = pending + resume[2], None
        name, separator, _ = line.partition("(")
        require(bool(separator) and name in CALL_NAMES, f"unparsed event: {path.name}")
        if name in {"exit", "exit_group"}:
            require(line.endswith("= ?"), f"malformed exit: {path.name}")
            continue
        masked = re.sub(QUOTED, lambda m: '"' + " " * (len(m[0]) - 2) + '"', line)
        result = RETURN.search(masked)
        require(result is not None, f"unknown syscall outcome: {path.name}")
        value = int(result[1] if result[1] is not None else result[3])
        if value < 0:
            continue
        if name in {"clone", "clone3", "fork", "vfork"}:
            require(value > 0, f"invalid child id: {path.name}")
            children.append(value)
        elif name in {"execve", "execveat"}:
            execs += gate_exec(name, line)
            if initial_exec is None and name == "execve":
                initial_exec = re.match(r"execve\((" + QUOTED + r"),", line)[1][1:-1]
        elif name != "creat":
            head = masked[:result.start()]
            if name == "open":
                flag_match = re.match(r'open\(" *",\s*([A-Za-z0-9_|]+)', head)
            else:
                flag_match = re.match(
                    r'openat2?\((?:\d+<[^<>]+>|AT_FDCWD(?:<[^<>]+>)?|[^,()]+),\s*" *",\s*(?:\{flags=)?([A-Za-z0-9_|]+)',
                    head,
                )
            require(flag_match is not None, f"ambiguous open flags: {path.name}")
            flag_parts = set(flag_match[1].split("|"))
            access = flag_parts & {"O_RDONLY", "O_RDWR", "O_WRONLY"}
            require(len(access) == 1 or ("O_PATH" in flag_parts and len(access) <= 1),
                    f"ambiguous open flags: {path.name}")
            if "O_PATH" not in flag_parts and access <= {"O_RDONLY", "O_RDWR"}:
                fd = line[result.start(2):result.end(2)] if result[2] is not None else None
                require(fd is not None, f"unresolved open descriptor: {path.name}")
                require("\\" not in fd, f"ambiguous escaped open descriptor: {path.name}")
                opens += fd.endswith((".md", ".markdown", ".md (deleted)", ".markdown (deleted)"))
    require(pending is None, f"unterminated syscall: {path.name}")
    if terminal[1] is not None:
        status = int(terminal[1])
    else:
        require(terminal[2] in signal.Signals.__members__, f"unknown signal: {path.name}")
        status = -signal.Signals[terminal[2]].value
    return children, execs, opens, status, initial_exec


def capture_summary(output, command_status, command=None):
    traces = {}
    for file in sorted(output.glob("task.*")):
        require(file.suffix[1:].isdigit(), "invalid task capture name")
        traces[int(file.suffix[1:])] = scan(file)
    children = [pid for found, *_ in traces.values() for pid in found]
    require(set(children) <= set(traces) and len(children) == len(set(children)),
            "missing or duplicate descendant trace")
    roots = set(traces) - set(children)
    require(len(roots) == 1, "expected one trace root")
    root = roots.pop()
    initial_exec = traces[root][4]
    require(initial_exec is not None, "missing initial root execution")
    if command is not None:
        require(initial_exec == command or ("/" not in command and initial_exec.rsplit("/", 1)[-1] == command),
                "root execution does not match requested command")
    reachable = {root}
    frontier = [root]
    while frontier:
        for child in traces[frontier.pop()][0]:
            require(child not in reachable, "invalid trace ancestry")
            reachable.add(child)
            frontier.append(child)
    require(reachable == set(traces), "disconnected trace tasks")
    status = traces[root][3]
    require(command_status == status or (status < 0 and command_status == 128 - status),
            "trace root status does not match command")
    return sum(row[1] for row in traces.values()), sum(row[2] for row in traces.values())


def verify_source(expected, checkout):
    # Only the provenance probes use the measured checkout's Git context.
    # The command under observation keeps its caller-supplied environment.
    git_env = {name: value for name, value in os.environ.items() if not name.upper().startswith("GIT_")}

    def run(*args):
        return subprocess.run(["git", "--no-replace-objects", *args], cwd=checkout, env=git_env,
                              check=True, capture_output=True, text=True)

    require(run("rev-parse", "HEAD").stdout.strip() == expected, "Git HEAD differs from requested source")
    require(not run("status", "--porcelain", "--untracked-files=no").stdout,
            "tracked source checkout is dirty")


def write_receipt(output, args, strace, status, fields):
    quote = json.dumps
    with strace.open("rb") as stream:
        strace_digest = hashlib.file_digest(stream, "sha256").hexdigest()
    receipt = [
        'schema: "simple.trace-host-observation/v1"',
        f"source_revision: {quote(args.source)}",
        f"strace_sha256: {quote(strace_digest)}",
        f"command_status: {status}",
        *fields,
        "raw_artifacts: [",
    ]
    for path in sorted(output.iterdir()):
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        receipt.append(f"  {{ file: {quote(path.name)}, sha256: {quote(digest)} }},")
    receipt.append("]")
    (output / "observation.sdn").write_text("\n".join(receipt) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__, epilog=(
        "Run from a clean tracked checkout with trusted Linux strace. Raw trace logs "
        "contain command arguments and paths. Do not trace a command carrying credentials. "
        "Counts cover named explicit trace-gate execs and lowercase .md/.markdown opens."
    ))
    parser.add_argument("--strace", type=Path, required=True)
    parser.add_argument("--source", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    require(bool(re.fullmatch(r"[0-9a-f]{40}", args.source)), "expected full Git commit SHA")
    require(args.command[:1] == ["--"] and len(args.command) > 1, "expected -- <command...>")
    checkout = Path.cwd()
    verify_source(args.source, checkout)
    strace = args.strace.resolve(strict=True)
    output = args.output.resolve()
    output.mkdir()
    with (output / "command.log").open("wb") as log:
        run = subprocess.run([
            strace, "-ff", "-yy", "-s", "65535", "-e", f"trace={CALLS}",
            "-o", output / "task", "--", *args.command[1:],
        ], cwd=checkout, stdout=log, stderr=subprocess.STDOUT)
    try:
        verify_source(args.source, checkout)
        execs, opens = capture_summary(output, run.returncode, args.command[1])
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        write_receipt(output, args, strace, run.returncode, [
            'status: "observation_unavailable"', f"detail: {json.dumps(str(error))}",
        ])
        return 2
    status = "observed" if run.returncode == 0 else "command_failed"
    write_receipt(output, args, strace, run.returncode, [
        f"status: {json.dumps(status)}",
        f"trace_gate_execs: {execs}", f"markdown_read_capable_opens: {opens}",
    ])
    return 0 if status == "observed" else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"observation unavailable: {exc}", file=sys.stderr)
        sys.exit(2)
