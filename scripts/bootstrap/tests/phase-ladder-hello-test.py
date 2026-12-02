#!/usr/bin/env python3
"""Exercise the real POSIX ladder gate with shell fixtures, not compilers.

These tests establish runner control flow only; they cannot qualify a compiler.
Run on a POSIX host: python3 scripts/bootstrap/tests/phase-ladder-hello-test.py --jobs 24
"""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


CASES = [
    ("lf", b"phase-ladder-2-ok\n", 0, b"", True),
    ("crlf", b"phase-ladder-2-ok\r\n", 0, b"", True),
    ("marker-exit17", b"phase-ladder-2-ok\n", 17, b"native failure\n", False),
    ("marker-exit1", b"phase-ladder-2-ok\r\n", 1, b"native failure\n", False),
    ("extra-line", b"phase-ladder-2-ok\nextra\n", 0, b"", False),
    ("prefix", b"prefix-phase-ladder-2-ok\n", 0, b"", False),
    ("suffix", b"phase-ladder-2-ok-suffix\n", 0, b"", False),
    ("wrong-phase", b"phase-ladder-3-ok\n", 0, b"", False),
    ("missing", b"", 0, b"", False),
    ("missing-newline", b"phase-ladder-2-ok", 0, b"", False),
    ("extra-blank-line", b"phase-ladder-2-ok\n\n", 0, b"", False),
    ("missing-exit17", b"", 17, b"native failure\n", False),
]


def script(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")
    path.chmod(0o755)


def check_case(base, production, shell, platform, case, native_program=None, reserve_bytes=None):
    name, stdout, raw_exit, stderr, accepted = case
    root = base / (platform + "-" + name)
    root.mkdir()
    exe = ".exe" if platform.startswith("windows-") else ""
    scripts = root / "scripts/bootstrap"
    scripts.mkdir(parents=True)
    shutil.copyfile(production, scripts / "phase-ladder-step.shs")
    if native_program is not None:
        shutil.copyfile(production.with_name("run-process-group-bounded-log-windows.py"),
                        scripts / "run-process-group-bounded-log-windows.py")
    script(scripts / "build-next-phase-ci.shs", """#!/bin/sh
set -eu
case $1 in windows-*) exe=.exe ;; *) exe= ;; esac
mkdir -p build/bootstrap/stage2
cp "$FIXTURE_ROOT/compiler" "build/bootstrap/stage2/simple$exe"
chmod +x "build/bootstrap/stage2/simple$exe"
""")
    script(root / "compiler", """#!/bin/sh
set -eu
if [ "$1" = --version ]; then
  echo 'shell fixture: not compiler qualification'
  exit 0
fi
[ "$1" = native-build ] && [ "$3" = -o ]
printf '%s\n' "${SIMPLE_BUILD_MEMORY_RESERVE_BYTES-unset}" > "$FIXTURE_ROOT/hello-reserve.env"
cp "$FIXTURE_ROOT/hello-program" "$4"
chmod +x "$4"
""")
    if native_program is None:
        script(root / "hello-program", """#!/bin/sh
cat "$FIXTURE_ROOT/native.stdout"
cat "$FIXTURE_ROOT/native.stderr" >&2
exit "$FIXTURE_EXIT"
""")
    else:
        shutil.copyfile(native_program, root / "hello-program")
    (root / "native.stdout").write_bytes(stdout)
    (root / "native.stderr").write_bytes(stderr)
    handoff = root / "in" / (platform + "-p1")
    handoff.mkdir(parents=True)
    (handoff / "PHASE").write_text("1\n")
    script(handoff / ("simple" + exe), "#!/bin/sh\nexit 99\n")
    env = os.environ.copy()
    env.pop("SIMPLE_BUILD_MEMORY_RESERVE_BYTES", None)
    if reserve_bytes is not None:
        env["SIMPLE_BUILD_MEMORY_RESERVE_BYTES"] = reserve_bytes
    env.update(FIXTURE_ROOT=str(root), FIXTURE_EXIT=str(raw_exit),
               PHASE_LADDER_SELFHOST_THREADS="24", PHASE_LADDER_ESSENTIALS_FROM="3",
               GITHUB_OUTPUT=str(root / "github-output"))
    result = subprocess.run([shell, "scripts/bootstrap/phase-ladder-step.shs",
                             platform, "in", "out", "24"], cwd=root, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=120 if native_program is not None else 30)
    (root / "runner.stdout").write_bytes(result.stdout)
    (root / "runner.stderr").write_bytes(result.stderr)
    expected_reserve = "268435456" if reserve_bytes is None else reserve_bytes
    assert (root / "hello-reserve.env").read_text() == expected_reserve + "\n", (name, expected_reserve)
    evidence = root / "build/ladder/evidence/hello"
    if native_program is None:
        assert (evidence / "exit-status").read_text() == str(raw_exit) + "\n", name
        assert (evidence / "stdout").read_bytes() == stdout, name
        assert (evidence / "stderr").read_bytes() == stderr, name
    else:
        receipt = dict(line.split("=", 1) for line in
                       (evidence / "native-exit.env").read_text().splitlines())
        assert receipt["native_exit_status"] == str(raw_exit), (name, receipt)
        assert receipt["status"] == "complete", (name, receipt)
        assert receipt["cleanup_status"] == "not-needed", (name, receipt)
        assert receipt["root_exit_policy"] == "wait-job", (name, receipt)
        assert receipt["helper_sha256"] == hashlib.sha256(
            (scripts / "run-process-group-bounded-log-windows.py").read_bytes()).hexdigest()
        assert (evidence / "combined-stdout-stderr.log").read_bytes() == stdout + stderr, name
        assert (evidence / "collector-launch.stderr").read_bytes() == b"", name
    assert (evidence / "hello.spl").is_file(), name
    assert (evidence / ("hello" + exe)).is_file(), name
    phase = root / "out" / (platform + "-p2") / "PHASE"
    rejected_dir = root / "build/ladder/evidence/rejected" / (platform + "-rejected-p2")
    rejected = rejected_dir / ("simple" + exe)
    assert (result.returncode == 0) == accepted, (name, result.returncode, result.stderr)
    assert phase.exists() == accepted, name
    if accepted:
        assert phase.read_text() == "2\n", name
    else:
        assert rejected.read_bytes() == (root / "compiler").read_bytes(), name
        assert "reason: hello-run-failed\n" in (rejected_dir / "REJECTED.sdn").read_text(), name
        assert not (root / "out" / (platform + "-rejected-p2")).exists(), name
        assert not list((root / "out").glob("*/PHASE")), name
        if (root / "github-output").exists():
            assert "phase=" not in (root / "github-output").read_text(), name
    return platform + ":" + name


def check_riscv64_cross_env(base, production, shell, name, host_phase, selfhost_threads,
                            extra_env, expected_env):
    root = base / ("linux-riscv64-" + name)
    root.mkdir()
    scripts = root / "scripts/bootstrap"
    scripts.mkdir(parents=True)
    shutil.copyfile(production, scripts / "phase-ladder-step.shs")
    script(scripts / "cross-arch-bootstrap.shs", """#!/bin/sh
set -eu
printf '%s\n' "$@" > "$FIXTURE_ROOT/cross.argv"
printf 'threads=%s\ntimeout=%s\nsingle=%s\ncache=%s\n' \
  "${SIMPLE_CROSS_THREADS-unset}" "${SIMPLE_CROSS_FILE_TIMEOUT-unset}" \
  "${SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY-unset}" "${SIMPLE_CACHE_MAX_BYTES-unset}" \
  > "$FIXTURE_ROOT/cross.env"
mkdir -p build/cross/linux-riscv64
printf '2\n' > build/cross/linux-riscv64/PHASE
printf '#!/bin/sh\nexit 0\n' > build/cross/linux-riscv64/simple
chmod +x build/cross/linux-riscv64/simple
""")
    (root / "in").mkdir()
    (root / "out").mkdir()
    if host_phase > 0:
        host_handoff = root / "in" / ("linux-x86_64-p" + str(host_phase))
        host_handoff.mkdir(parents=True)
        (host_handoff / "PHASE").write_text(str(host_phase) + "\n")
        script(host_handoff / "simple", "#!/bin/sh\nexit 0\n")
        expected_argv = ["--target", "linux-riscv64",
                         "--compiler", "in/linux-x86_64-p" + str(host_phase) + "/simple",
                         "--phase", str(min(host_phase + 1, 4)), "--sanity"]
    else:
        expected_argv = ["--target", "linux-riscv64", "--compiler", "auto", "--sanity"]
    env = os.environ.copy()
    for key in ("SIMPLE_CROSS_THREADS", "SIMPLE_CROSS_FILE_TIMEOUT",
                "SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY", "SIMPLE_CACHE_MAX_BYTES"):
        env.pop(key, None)
    env.update(FIXTURE_ROOT=str(root),
               PHASE_LADDER_SELFHOST_THREADS=selfhost_threads,
               GITHUB_OUTPUT=str(root / "github-output"))
    env.update(extra_env)
    result = subprocess.run([shell, "scripts/bootstrap/phase-ladder-step.shs",
                             "linux-riscv64", "in", "out", "4"], cwd=root, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    (root / "runner.stdout").write_bytes(result.stdout)
    (root / "runner.stderr").write_bytes(result.stderr)
    assert result.returncode == 0, (name, result.returncode, result.stderr)
    argv = (root / "cross.argv").read_text().splitlines()
    assert argv == expected_argv, (name, argv, expected_argv)
    captured_env = dict(line.split("=", 1) for line in
                        (root / "cross.env").read_text().splitlines())
    assert captured_env == expected_env, (name, captured_env, expected_env)
    assert (root / "out/linux-riscv64-p2/PHASE").read_text() == "2\n", name
    return "linux-riscv64:" + name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=24)
    parser.add_argument("--shell", default="sh")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    production = Path(__file__).resolve().parents[1] / "phase-ladder-step.shs"
    base = Path(tempfile.mkdtemp(prefix="phase-ladder-hello-"))
    print("evidence=" + str(base), flush=True)
    # Windows needs actual PE fixtures and native Python; never emulate that
    # authority using shell scripts. Both POSIX variants exercise this branch.
    work = [(platform, case, None) for platform in ("linux-x86_64", "darwin-x86_64") for case in CASES]
    work.append(("linux-x86_64", ("lf-reserve-override", b"phase-ladder-2-ok\n", 0, b"", True), "536870912"))
    riscv_work = [
        ("rung1-default-env", 0, "1", {},
         {"threads": "1", "timeout": "10800", "single": "1", "cache": "17179869184"}),
        ("rung1-override-env", 0, "1",
         {"SIMPLE_CROSS_THREADS": "3", "SIMPLE_CROSS_FILE_TIMEOUT": "3600",
          "SIMPLE_CACHE_MAX_BYTES": "4294967296"},
         {"threads": "3", "timeout": "3600", "single": "unset", "cache": "4294967296"}),
        ("rung1-single-override-zero", 0, "1",
         {"SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY": "0"},
         {"threads": "1", "timeout": "10800", "single": "0", "cache": "17179869184"}),
        ("rung2-host-default-env", 1, "1", {},
         {"threads": "1", "timeout": "10800", "single": "1", "cache": "17179869184"}),
        ("rung2-host-override-env", 1, "1",
         {"SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY": "0", "SIMPLE_CACHE_MAX_BYTES": "8589934592"},
         {"threads": "1", "timeout": "10800", "single": "0", "cache": "8589934592"}),
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(check_case, base, production, args.shell, platform, case,
                               reserve_bytes=reserve_bytes)
                   for platform, case, reserve_bytes in work]
        futures += [pool.submit(check_riscv64_cross_env, base, production, args.shell,
                                name, host_phase, selfhost_threads, extra_env, expected_env)
                    for name, host_phase, selfhost_threads, extra_env, expected_env in riscv_work]
        for future in futures:
            print("PASS " + future.result())
    print("PASS: 30 shell controls; no real compiler qualification")


if __name__ == "__main__":
    main()
