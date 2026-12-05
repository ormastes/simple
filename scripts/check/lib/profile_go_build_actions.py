"""Record Go's actual Hello compile and link actions on a private cache."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


def quote(value):
    return json.dumps(str(value), ensure_ascii=False)


def go_arg(value):
    value = str(value)
    for delimiter in ('"', "'"):
        if delimiter not in value:
            return delimiter + value + delimiter
    raise ValueError(f"Cannot quote Go tool wrapper argument {value!r}")


def record(tool, args):
    kind = Path(tool).stem.lower()
    if kind not in ("compile", "link") or "-V=full" in args:
        os.execv(tool, [tool, *args])

    inputs = {Path(a) for a in args if Path(a).suffix in (".go", ".a") and Path(a).is_file()}
    for index, arg in enumerate(args[:-1]):
        if arg == "-importcfg":
            config = Path(args[index + 1])
            inputs.add(config)
            for line in config.read_text(encoding="utf-8").splitlines():
                if line.startswith("packagefile "):
                    inputs.add(Path(line.split("=", 1)[1]))
    sizes = {p: p.stat().st_size for p in sorted(inputs)}
    start = time.perf_counter_ns()
    status = subprocess.run([tool, *args], check=False).returncode
    stop = time.perf_counter_ns()
    receipt = [
        "schema: go-build-action-v1",
        f"tool: {quote(tool)}",
        f"working_directory: {quote(os.getcwd())}",
        f"import_path: {quote(os.environ.get('TOOLEXEC_IMPORTPATH', ''))}",
        f"start_ns: {start}",
        f"end_ns: {stop}",
        f"exit_status: {status}",
    ]
    if "-o" in args:
        output = Path(args[args.index("-o") + 1])
        if output.is_file():
            receipt.append(f"output_bytes: {output.stat().st_size}")
    receipt += ["", "arguments |index, value|"]
    receipt.extend(f"    {i}, {quote(arg)}" for i, arg in enumerate(args))
    receipt += ["", "inputs |path, bytes|"]
    receipt.extend(f"    {quote(path)}, {size}" for path, size in sizes.items())
    trace = Path(os.environ["GO_HELLO_ACTION_DIR"]) / f"{os.getpid()}.{kind}.sdn"
    trace.write_text("\n".join(receipt) + "\n", encoding="utf-8")
    return status


def tracked_root(path):
    if path.suffix != ".go" or not path.is_file():
        raise ValueError(f"Expected a Go source file at {path}")
    root = Path(subprocess.check_output(
        ["git", "-C", str(path.parent), "rev-parse", "--show-toplevel"], text=True
    ).strip()).resolve()
    subprocess.run(
        ["git", "-C", str(root), "ls-files", "--error-unmatch", "--", path.relative_to(root).as_posix()],
        check=True, stdout=subprocess.DEVNULL,
    )
    return root


def profile(go_command, directory, seed, target):
    go = shutil.which(go_command)
    if not go:
        raise ValueError(f"Go executable unavailable at {go_command}")
    go = Path(go).resolve()
    seed, target = Path(seed).resolve(), Path(target).resolve()
    checkout = tracked_root(target)
    if seed == target or tracked_root(seed) != checkout:
        raise ValueError("Seed and target must be distinct tracked files in the same checkout")

    output = Path(directory).resolve()
    output.mkdir(parents=True)
    cache = output / "cache"
    scratch = output / "tmp"
    scratch.mkdir()
    timer = Path(__file__).resolve().with_name("profile_build_process.py")
    wrapper = f"{go_arg(sys.executable)} {go_arg(Path(__file__).resolve())} --record"
    env = dict(os.environ, GOCACHE=str(cache), TMPDIR=str(scratch), TMP=str(scratch), TEMP=str(scratch),
               GOENV="off", GOFLAGS="", CGO_ENABLED="0", GO111MODULE="off", GOTOOLCHAIN="local",
               GOMAXPROCS="2")
    metadata = [
        "schema: go-hello-action-profile-v1",
        f"go_binary: {quote(go)}",
        f"go_version: {quote(subprocess.check_output([go, 'version'], text=True, env=env).strip())}",
        f"go_sha256: {hashlib.sha256(go.read_bytes()).hexdigest()}",
        f"source_revision: {subprocess.check_output(['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip()}",
        f"seed: {quote(seed)}",
        f"seed_sha256: {hashlib.sha256(seed.read_bytes()).hexdigest()}",
        f"target: {quote(target)}",
        f"target_sha256: {hashlib.sha256(target.read_bytes()).hexdigest()}",
        "gomaxprocs: 2",
        "cgo: false",
        "module_mode: off",
        "",
        "builds |scenario, wall_us, peak_rss_kib, compile_actions, link_actions|",
    ]
    suffix = ".exe" if os.name == "nt" else ""
    seed_exe, hello_exe = output / f"seed{suffix}", output / f"hello{suffix}"
    for scenario, source, executable, expected in (
        ("warmup", seed, seed_exe, "Warm dependency seed\n"),
        ("cold", target, hello_exe, "Hello, world!\n"),
        ("repeat", target, hello_exe, "Hello, world!\n"),
    ):
        trace = output / scenario
        trace.mkdir()
        log = output / f"{scenario}.log"
        env["GO_HELLO_ACTION_DIR"] = str(trace)
        outcome = subprocess.check_output(
            [sys.executable, timer, log, go, "build", "-work", "-toolexec", wrapper,
             "-o", executable, source],
            cwd=checkout, env=env, text=True,
        )
        wall, rss, status = outcome.split()
        if status != "0":
            raise ValueError(f"Go {scenario} build failed with exit {status}. See {log}")
        actual = subprocess.check_output([executable], text=True, cwd=checkout, env=env)
        if actual != expected:
            raise ValueError(f"Unexpected executable output in Go {scenario} build: {actual!r}")
        counts = tuple(len(list(trace.glob(f"*.{phase}.sdn"))) for phase in ("compile", "link"))
        if scenario == "cold" and counts != (1, 1) or scenario == "repeat" and counts != (0, 0):
            raise ValueError(f"Unexpected Go compile and link action counts in {scenario}: {counts}")
        metadata.append(f"    {scenario}, {wall}, {rss}, {counts[0]}, {counts[1]}")
    (output / "receipt.sdn").write_text("\n".join(metadata) + "\n", encoding="utf-8")
    print(output / "receipt.sdn")


if __name__ == "__main__":
    if sys.argv[1] == "--record":
        sys.exit(record(sys.argv[2], sys.argv[3:]))
    try:
        profile(*sys.argv[1:])
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
