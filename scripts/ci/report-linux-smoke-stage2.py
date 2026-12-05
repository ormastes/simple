"""Print bounded public fields from one fresh Linux smoke matrix rejection."""

import os
from pathlib import Path
import re
import stat
import subprocess
import sys


TASKS = set("""
    compiler_version compiler_cli_build compiler_cli_build_authority
    test_runner_build test_runner_build_authority full_cli_dispatch_probe
    compiler_bootstrap_tests interpreter_interpreter_tests loader_interpreter_tests
    stage2_tool_workers module_compile_object module_compile_progress
    module_compile_campaign module_compile_authority module_compile_unexecuted
    campaign_rss_cap campaign_deadline campaign_interrupted
""".split())
RESULTS = {"PASS", "FAIL", "TIMEOUT", "CRASH", "BLOCKED", "UNSUPPORTED", "SKIPPED", "INCOMPLETE"}
STATUSES = set("""
    fail-fast worker-failed authority-mismatch rss-policy-refused not-built
    discovery-error sort-error order-error bounded-campaign-checkpoint
    resumable-target-unsupported failed-or-unfinished-inventory
    source-runtime-authority-changed full-cli-artifact-not-built
    test-runner-artifact-not-built command-owner-receipt-not-built
""".split())
COUNTS = ("executed", "passed", "failed", "skipped")


def read_records(path, limit):
    if path.resolve(strict=True) != path:
        raise ValueError("indirect evidence")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise ValueError("irregular evidence")
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError("oversize evidence")
    return data.decode("utf-8", errors="replace").split("\n")


def selected(records, keys):
    fields = {}
    for record in records:
        key, separator, value = record.partition("=")
        if separator and key in keys:
            if key in fields:
                raise ValueError("duplicate field")
            fields[key] = value
    return fields


def is_count(value):
    return re.fullmatch(r"0|[1-9][0-9]{0,8}", value) is not None


def report(matrix):
    summary = matrix / "verification/summary.env"
    rejection = selected(read_records(matrix / "rejection.env", 8192), {
        "schema", "status", "reason", "strategy", "verification_summary",
        "candidate_sha256", "verification_status",
    })
    if (rejection.get("schema") != "simple-bootstrap-stage2-compiler-tests-v1"
            or rejection.get("status") != "rejected" or rejection.get("strategy") != "normal"
            or rejection.get("reason") != "stage2-compiler-tests-failed"
            or rejection.get("verification_summary") != str(summary)):
        raise ValueError("unbound rejection")
    sha = rejection["candidate_sha256"]
    status = rejection["verification_status"]
    if not re.fullmatch(r"[0-9a-f]{64}", sha) or not re.fullmatch(r"[1-9][0-9]{0,2}", status) or int(status) > 255:
        raise ValueError("invalid rejection")

    records = read_records(summary, 1024 * 1024)
    identity = {
        "schema": "bootstrap-phase-verification-v1", "phase": "stage2",
        "strategy": "normal", "verification_backend": "llvm", "hash_policy": "canonical",
        "expected_compiler_sha256": sha, "actual_compiler_sha256": sha,
    }
    if selected(records, identity) != identity:
        raise ValueError("unbound matrix")
    totals = selected(records, {"overall", "terminal_failures", "unsupported_tasks"})
    overall = totals.pop("overall", "INCOMPLETE")
    if overall not in {"FAIL", "PASS", "INCOMPLETE"} or not all(map(is_count, totals.values())):
        raise ValueError("invalid totals")
    run, attempt, commit = (os.environ[key] for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA"))
    if (not all(re.fullmatch(r"[1-9][0-9]{0,19}", field) for field in (run, attempt))
            or not re.fullmatch(r"[0-9a-f]{40}", commit)
            or subprocess.check_output(["git", "rev-parse", "HEAD"], stderr=subprocess.DEVNULL).strip() != commit.encode()):
        raise ValueError("unbound checkout")
    header = f"stage2-matrix run={run} attempt={attempt} commit={commit} status={status} overall={overall}"
    for key, value in totals.items():
        header += f" {key}={value}"

    rows = []
    omitted = 0
    for record in records:
        if not record.startswith("task="):
            continue
        fields = selected(record.split("|"), {"task", "result", "status", *COUNTS})
        task, result = fields.get("task"), fields.get("result")
        if task not in TASKS or result not in RESULTS:
            omitted += 1
            continue
        code = fields.get("status", "")
        if code not in STATUSES and not (is_count(code) and int(code) <= 255):
            code = "unknown"
        row = f"stage2-task task={task} result={result} status={code}"
        for key in COUNTS:
            if is_count(fields.get(key, "")):
                row += f" {key}={fields[key]}"
        rows.append((result == "PASS", row))
    # Failure rows take precedence over successful module-inventory rows.
    rows.sort(key=lambda entry: entry[0])
    print(f"{header} omitted_rows={omitted + max(0, len(rows) - 20)}")
    for _, row in rows[:20]:
        print(row)


if __name__ == "__main__":
    evidence = Path(sys.argv[1])
    if os.path.lexists(evidence / "rejection.env"):
        try:
            report(evidence)
        except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError):
            print("stage2-matrix report=unavailable")
