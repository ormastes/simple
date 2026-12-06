"""Print bounded public fields from one fresh Linux smoke matrix rejection."""

import hashlib
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile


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
BUILD_PHASES = set("""
    aop_weave borrow_check hir link load_sources mir native_cache native_compile
    native_staged optimize_mir parse process_async smf_package source_closure
    surface_alias surface_build surface_freeze weave_aop
""".split())


def open_regular(path):
    if path.resolve(strict=True) != path:
        raise ValueError("indirect evidence")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    if not stat.S_ISREG(os.fstat(fd).st_mode):
        os.close(fd)
        raise ValueError("irregular evidence")
    return os.fdopen(fd, "rb")


def read_records(path, limit, expected_sha=None):
    with open_regular(path) as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError("oversize evidence")
    if expected_sha is not None and hashlib.sha256(data).hexdigest() != expected_sha:
        raise ValueError("evidence digest changed")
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


def last_cli_progress(log):
    # driver_log_helpers.spl flushes these records to the row's own log.
    # Discard an incomplete first/last line and all free-form current/module text.
    with open_regular(log) as stream:
        offset = max(0, os.fstat(stream.fileno()).st_size - 4 * 1024 * 1024)
        stream.seek(offset)
        data = stream.read(4 * 1024 * 1024)
    lines = data.decode("utf-8", errors="replace").split("\n")
    for line in reversed(lines[1 if offset else 0:-1]):
        match = re.fullmatch(r"\[(mir|codegen)\] ([0-9]{1,9})/([0-9]{1,9}) rss_mib=[0-9]+ elapsed_s=[0-9]+ module=.*", line)
        if match:
            phase, done, total = match.groups()
            return f"phase={phase} done={done} total={total}"
        if not line.startswith("[build] phase="):
            continue
        prefix, current, _ = line.partition(" current=")
        keys = ("phase", "state", "unit_kind", "done", "total", "remaining", "succeeded",
                "cached", "failed", "task_done", "task_total", "elapsed_ms", "dt_ms")
        parts = prefix.removeprefix("[build] ").split(" ")
        if not current or [part.partition("=")[0] for part in parts] != list(keys):
            continue
        fields = dict(part.split("=", 1) for part in parts)
        if fields["phase"] not in BUILD_PHASES or fields["state"] not in {"running", "failure", "complete"}:
            continue
        counts = ("done", "total", "cached", "failed")
        if all(fields[key] == "unknown" or is_count(fields[key]) for key in counts):
            return " ".join(f"{key}={fields[key]}" for key in ("phase", *counts))
    return "phase=unobserved"


FILE_BUDGET = 512 * 1024 * 1024
RUNTIME_BUDGET = 1024 * 1024 * 1024


def file_digest(path, destination=None, limit=FILE_BUDGET):
    digest = hashlib.sha256()
    with open_regular(path) as stream:
        size = os.fstat(stream.fileno()).st_size
        if not 0 < size <= limit:
            raise ValueError("size outside diagnostic budget")
        remaining = size
        while remaining:
            chunk = stream.read(min(remaining, 1024 * 1024))
            if not chunk:
                raise ValueError("truncated evidence")
            digest.update(chunk)
            if destination:
                destination.write(chunk)
            remaining -= len(chunk)
        if stream.read(1):
            raise ValueError("growing evidence")
    return digest.hexdigest()


def retain_runtime(capsule, fields, candidate_sha, source_sha, seed_sha, run, attempt, commit, temp):
    # Only the verified Linux POSIX capsule's declared compiled leaves. No
    # admission, source, raw receipts, configuration, logs, or cache traversal.
    # fields is the single receipt snapshot pinned to the resolver's binding.
    capsule_sha = fields["capsule_identity_sha256"]
    if (fields["schema"] != "simple-phase2-runtime-capsule-v2" or fields["artifact_layout"] != "posix"
            or fields["status"] != "frozen" or fields["compiler_sha256"] != candidate_sha):
        raise ValueError("unexpected runtime capsule")
    hosted_receipt = capsule / "hosted-runtime.env"
    seed_receipt = capsule / "simple.inputs.sha256"
    hosted = selected(read_records(hosted_receipt, 16384, fields["hosted_authority_receipt_sha256"]),
                      {"schema", "status", "relative_path", "sha256"})
    if (hosted["schema"] != "simple-bootstrap-hosted-runtime-authority-v1" or hosted["status"] != "frozen"
            or not re.fullmatch(r"deps/libspl_hosted_runtime[A-Za-z0-9_.-]*\.rlib", hosted["relative_path"])):
        raise ValueError("unexpected hosted archive")
    stamp = selected(read_records(seed_receipt, 16384, fields["seed_authority_stamp_sha256"]),
                     {"seed_sha256", "native_all_sha256", "backfill_status", "backfill_sha256"})
    if stamp["seed_sha256"] != seed_sha or stamp["native_all_sha256"] != fields["native_all_sha256"]:
        raise ValueError("runtime stamp changed")
    leaves = [("native_all", "libsimple_native_all.a", fields["native_all_sha256"]),
              ("hosted_runtime", hosted["relative_path"], hosted["sha256"])]
    if stamp["backfill_status"] == "present":
        leaves.append(("compiler_backfill", "libsimple_compiler_backfill.a", stamp["backfill_sha256"]))
    elif stamp["backfill_status"] != "absent" or stamp["backfill_sha256"] != "absent":
        raise ValueError("unexpected backfill authority")
    if not all(re.fullmatch(r"[0-9a-f]{64}", digest) for _, _, digest in leaves):
        raise ValueError("invalid runtime digest")
    target = temp / f"stage2-rejected-runtime-{run}-{attempt}"
    target.mkdir(mode=0o700)
    created = []
    remaining = RUNTIME_BUDGET
    receipt = ('schema: "linux-smoke-stage2-runtime-diagnostic-v1"\nstatus: "REJECTED"\ndiagnostic_only: true\n'
               f'run: "{run}"\nattempt: "{attempt}"\nsource_commit: "{commit}"\n'
               f'source_snapshot_sha256: "{source_sha}"\nseed_sha256: "{seed_sha}"\n'
               f'candidate_sha256: "{candidate_sha}"\ncapsule_identity_sha256: "{capsule_sha}"\n')
    try:
        for role, relative, expected in leaves:
            name = Path(relative).name
            destination = target / name
            created.append(destination)
            with destination.open("xb") as output:
                if file_digest(capsule / relative, output, min(FILE_BUDGET, remaining)) != expected:
                    raise ValueError("runtime archive changed")
            with open_regular(destination) as archive:
                # Thin archives contain references to external files; they
                # cannot be standalone retained compiled artifacts.
                if archive.read(8) != b"!<arch>\n":
                    raise ValueError("not a standalone archive")
                size = os.fstat(archive.fileno()).st_size
            remaining -= size
            destination.chmod(0o400)
            receipt += f'{role}_file: "{name}"\n{role}_bytes: {size}\n{role}_sha256: "{expected}"\n'
        manifest = target / "runtime-diagnostic.sdn"
        created.append(manifest)
        manifest.write_text(receipt, encoding="ascii")
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as outputs:
            outputs.write("retained_stage2_runtime=true\n")
    except BaseException:
        for path in created:
            path.unlink(missing_ok=True)
        target.rmdir()
        raise


def retain_candidate(matrix, candidate_path, sha, run, attempt, commit):
    bootstrap = matrix.parents[1]
    provenance = bootstrap / "stage3" / matrix.name
    candidate = provenance / "stage2-admitted/simple"
    capsule = bootstrap / "phase2-runtime-capsules" / sha
    if candidate_path != str(candidate) or matrix.name != "x86_64-unknown-linux-gnu":
        raise ValueError("unexpected candidate")
    temp = Path(os.environ["RUNNER_TEMP"])
    if temp.resolve(strict=True) != temp:
        raise ValueError("indirect temporary root")
    admission = candidate.parent / "admission.env"
    source_sha = selected(read_records(admission, 32768), {"source_snapshot_sha256"})["source_snapshot_sha256"]
    source_roots = ("src", "examples/10_tooling", "scripts/bootstrap", "scripts/check/lib",
                    "test/03_system/app/bootstrap_builder/feature", "test/fixtures/bootstrap_builder")
    if subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=normal", "--", *source_roots],
                               stderr=subprocess.DEVNULL):
        raise ValueError("source checkout differs from its commit")

    # Resolve rechecks the existing publication, current source, candidate,
    # frozen runtime leaves and their binding. It cannot publish a new capsule.
    binding_path = candidate.parent / "runtime-capsule.env"
    binding_sha = file_digest(binding_path, limit=32768)
    with tempfile.TemporaryDirectory(dir=temp) as scratch:
        resolved = subprocess.check_output(
            ["sh", "scripts/bootstrap/phase2-runtime-binding.shs", "resolve", candidate, Path.cwd(), scratch],
            stderr=subprocess.DEVNULL, timeout=300,
        )
        if file_digest(Path(scratch) / "phase2-current-source.txt") != source_sha:
            raise ValueError("diagnostic requires identical source")
    if resolved != os.fsencode(capsule) + b"\n":
        raise ValueError("unexpected capsule")
    # Snapshot the exact binding before and after resolve, then read the
    # capsule receipt once against its bound digest. Do not trust a reread's
    # declaration of the same capsule identity after validation.
    binding = selected(read_records(binding_path, 32768, binding_sha),
                       {"schema", "compiler_sha256", "admission_sha256", "capsule_path", "capsule_receipt_sha256"})
    if (binding["schema"] != "simple-phase2-runtime-binding-v1" or binding["compiler_sha256"] != sha
            or binding["admission_sha256"] != file_digest(admission) or binding["capsule_path"] != str(capsule)):
        raise ValueError("runtime binding changed")
    capsule_fields = selected(read_records(capsule / "phase2-runtime-capsule.env", 32768,
                                           binding["capsule_receipt_sha256"]),
                              {"schema", "artifact_layout", "status", "compiler_sha256", "capsule_identity_sha256",
                               "native_all_sha256", "hosted_authority_receipt_sha256", "seed_authority_stamp_sha256"})
    parent = selected(read_records(bootstrap / "stage2" / matrix.name / "stage2-provenance.receipt", 8192),
                      {"schema", "authority", "candidate_sha256", "admission_receipt_sha256", "source_snapshot_sha256"})
    if parent != {"schema": "simple-bootstrap-stage2-parent-provenance-v1",
                  "authority": "explicit-full-bootstrap-stage2-trust-root", "candidate_sha256": sha,
                  "admission_receipt_sha256": file_digest(admission), "source_snapshot_sha256": source_sha}:
        raise ValueError("unbound Rust producer")
    stamp = selected(read_records(capsule / "simple.inputs.sha256", 16384,
                                  capsule_fields["seed_authority_stamp_sha256"]), {"schema", "seed_sha256"})
    seed_sha = file_digest(provenance / "stage2-runtime-authority/simple")
    if stamp != {"schema": "simple-bootstrap-seed-artifact-stamp-v2", "seed_sha256": seed_sha}:
        raise ValueError("unbound seed")
    capsule_sha = capsule_fields["capsule_identity_sha256"]
    if not all(re.fullmatch(r"[0-9a-f]{64}", value) for value in (source_sha, capsule_sha)):
        raise ValueError("invalid lineage")
    receipt = ('schema: "linux-smoke-stage2-diagnostic-v1"\nstatus: "REJECTED"\ndiagnostic_only: true\n'
               'task: "compiler_cli_build"\ntask_status: 124\n'
               f'run: "{run}"\nattempt: "{attempt}"\nsource_commit: "{commit}"\n'
               f'source_snapshot_sha256: "{source_sha}"\nseed_sha256: "{seed_sha}"\n'
               f'candidate_sha256: "{sha}"\ncapsule_identity_sha256: "{capsule_sha}"\n')
    target = temp / f"stage2-rejected-{run}-{attempt}"
    target.mkdir(mode=0o700)
    try:
        with (target / "simple.rejected").open("xb") as output:
            if file_digest(candidate, output) != sha:
                raise ValueError("candidate changed")
        (target / "simple.rejected").chmod(0o400)
        (target / "diagnostic.sdn").write_text(receipt, encoding="ascii")
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as outputs:
            outputs.write("retained_stage2=true\n")
    except BaseException:
        for name in ("simple.rejected", "diagnostic.sdn"):
            (target / name).unlink(missing_ok=True)
        target.rmdir()
        raise
    if os.environ.get("RETAIN_REJECTED_STAGE2_RUNTIME") == "1":
        try:
            retain_runtime(capsule, capsule_fields, sha, source_sha, seed_sha, run, attempt, commit, temp)
        except (OSError, ValueError, KeyError, RuntimeError):
            # Optional runtime evidence must not erase the exact candidate or
            # turn its discovery into a successful smoke/admission.
            print("stage2-runtime retention=unavailable")


def report(matrix):
    summary = matrix / "verification/summary.env"
    rejection = selected(read_records(matrix / "rejection.env", 8192), {
        "schema", "status", "reason", "strategy", "verification_summary",
        "candidate", "candidate_sha256", "verification_status",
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
    cli_rows = []
    omitted = 0
    for record in records:
        if not record.startswith("task="):
            continue
        fields = selected(record.split("|"), {"task", "result", "status", "log", *COUNTS})
        task, result = fields.get("task"), fields.get("result")
        if task not in TASKS or result not in RESULTS:
            omitted += 1
            continue
        code = fields.get("status", "")
        if task == "compiler_cli_build":
            cli_rows.append((result, code, fields.get("log")))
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
    log = summary.parent / "logs/compiler_cli_build.log"
    if cli_rows != [("TIMEOUT", "124", str(log))]:
        return
    entry = selected(records, {"compiler_cli_entry"}).get("compiler_cli_entry")
    kind = {"src/app/cli/_CliMain/main_and_help.spl": "full",
            "src/app/cli/bootstrap_verify_main.spl": "bootstrap-verify"}.get(entry, "unknown")
    try:
        progress = last_cli_progress(log)
    except (OSError, ValueError, RuntimeError):
        progress = "phase=unobserved"
    print(f"stage2-cli-progress entry={kind} {progress}")
    if os.environ.get("RETAIN_REJECTED_STAGE2") == "1" and os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch":
        try:
            retain_candidate(matrix, rejection.get("candidate"), sha, run, attempt, commit)
        except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError):
            print("stage2-candidate retention=unavailable")


if __name__ == "__main__":
    evidence = Path(sys.argv[1])
    if os.path.lexists(evidence / "rejection.env"):
        try:
            report(evidence)
        except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError):
            print("stage2-matrix report=unavailable")
