"""Controlled signed-offline native install timing; never builds or publishes.

The measured workloads are fresh user stores and already-active generations.
OS page-cache state is uncontrolled: fresh store does not mean cold disk cache.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile
import time

import signed_registry as fixture
import benchmark_process_work as process_work


def file_digest(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(65536), b""):
            digest.update(block)
    return digest.hexdigest()


def distribution(samples):
    if not samples or any(not isinstance(value, int) or value < 0 for value in samples):
        raise ValueError("nonempty nonnegative integer wall measurements required")
    ordered = sorted(samples)
    middle = len(ordered) // 2
    twice = ordered[middle] * 2 if len(ordered) % 2 else ordered[middle - 1] + ordered[middle]
    median = str(twice // 2) + (".5" if twice % 2 else "")
    return {"samples_ns": samples, "median_ns_decimal": median,
            "p95_nearest_rank_ns": ordered[math.ceil(0.95 * len(ordered)) - 1]}


def process_work_distribution(samples, unit):
    if unit not in ("ns", "bytes", "operations", "members"):
        raise ValueError("unknown process observation unit")
    if any(type(value) is not int for value in samples):
        raise ValueError("process counters require exact integer observations")
    timing_shape = distribution(samples)
    return {"unit": unit, "samples": timing_shape["samples_ns"],
            "median_decimal": timing_shape["median_ns_decimal"],
            "p95_nearest_rank": timing_shape["p95_nearest_rank_ns"]}


def summarize_process_work(rows):
    units = {"cpu_kernel_ns": "ns", "cpu_user_ns": "ns",
             "peak_working_set_bytes": "bytes", "io_read_operations": "operations",
             "io_write_operations": "operations", "io_other_operations": "operations",
             "io_read_transfer_bytes": "bytes", "io_write_transfer_bytes": "bytes",
             "io_other_transfer_bytes": "bytes"}
    if not rows or any(set(row) != set(units) for row in rows):
        raise ValueError("missing or unexpected process work counters")
    return {key: process_work_distribution([row[key] for row in rows], unit)
            for key, unit in units.items()}


def long_path(path):
    return Path("\\\\?\\" + str(path)) if os.name == "nt" else path


def observe_installation(store, payload_relative, *, hash_contents):
    """Observe only committed payload and receipt files, outside timed work."""
    store = long_path(store)
    pointer, = store.rglob("active.sdn")
    payload, = store.rglob("payload.bin")
    payload_parts = Path(payload_relative).parts
    generation = payload.parents[len(payload_parts) - 1]
    assert payload.relative_to(generation) == Path(payload_relative)
    assert generation.parent == pointer.parent
    receipt = generation.with_name(generation.name + ".sdn")
    paths = [pointer, receipt] + [path for path in generation.rglob("*") if path.is_file()]
    assert payload in paths and receipt.is_file()
    observations = {}
    for path in paths:
        state = path.stat()
        metadata = (state.st_dev, state.st_ino, state.st_size, state.st_mtime_ns)
        observations[path.relative_to(pointer.parent).as_posix()] = (
            metadata, file_digest(path) if hash_contents or path in (pointer, receipt) else None)
    return observations


def metadata_only(observation):
    # Pointer and generation receipt sit at the slot root; read both each time.
    return {path: (metadata, digest if "/" not in path else None)
            for path, (metadata, digest) in observation.items()}


def archive_inventory(archive):
    """Independently hash bounded regular package members without extracting."""
    inventory = {}
    expanded = 0
    with tarfile.open(archive, "r:gz") as packed:
        for member in packed:
            name = member.name
            parts = name.split("/")
            if (not member.isfile() or not all(parts) or
                    any(part in (".", "..") for part in parts) or
                    "\\" in name or ":" in name or name in inventory):
                raise ValueError("benchmark requires unique relative regular archive members")
            expanded += member.size
            if (member.size < 0 or expanded > 1024 * 1024 * 1024 or
                    len(inventory) >= 4096):
                raise ValueError("benchmark archive member/expanded size limit exceeded")
            with packed.extractfile(member) as source:
                inventory[name] = (member.size, hashlib.file_digest(source, "sha256").hexdigest())
    return inventory


def verify_generation_inventory(observation, expected):
    # Committed generation paths include the staging directory; the pointer
    # and receipt at the slot root are covered by separate observation checks.
    installed = {}
    for path, (metadata, digest) in observation.items():
        if "/" in path:
            _, member = path.split("/", 1)
            installed[member] = (metadata[2], digest)
    assert installed == expected, "committed members differ from independently hashed archive"


def remaining_timeout(deadline_ns, requested_seconds, now_ns):
    remaining = deadline_ns - now_ns
    if remaining <= 0:
        raise TimeoutError("aggregate benchmark workload deadline expired")
    return min(requested_seconds, remaining / 1_000_000_000)


def check_observation_fixture():
    with tempfile.TemporaryDirectory(prefix="pkg-observation-") as temporary:
        store = Path(temporary).resolve()
        generation = store / ".simple-package-stage--fixture"
        payload = generation / "lib/payload.bin"
        payload.parent.mkdir(parents=True)
        payload.write_bytes(b"ABC")
        (store / "active.sdn").write_bytes(b"active")
        (store / (generation.name + ".sdn")).write_bytes(b"receipt")
        before = observe_installation(store, "lib/payload.bin", hash_contents=True)
        assert len(before) == 3
        archive = store / "fixture.tar.gz"
        with tarfile.open(archive, "w:gz") as packed:
            packed.add(payload, arcname="lib/payload.bin")
        expected = archive_inventory(archive)
        assert expected == {"lib/payload.bin": (3, fixture.digest(b"ABC"))}
        verify_generation_inventory(before, expected)
        with tarfile.open(archive, "w:gz") as packed:
            packed.add(payload, arcname="lib/payload.bin")
            packed.add(payload, arcname="lib/payload.bin")
        try:
            archive_inventory(archive)
        except ValueError:
            pass
        else:
            raise AssertionError("duplicate archive member accepted")
        assert observe_installation(store, "lib/payload.bin", hash_contents=False) == metadata_only(before)
        # A same-length, same-timestamp rewrite is observable in the hash check.
        state = payload.stat()
        payload.write_bytes(b"XYZ")
        os.utime(payload, ns=(state.st_atime_ns, state.st_mtime_ns))
        assert observe_installation(store, "lib/payload.bin", hash_contents=False) == metadata_only(before)
        changed = observe_installation(store, "lib/payload.bin", hash_contents=True)
        assert changed != before
        try:
            verify_generation_inventory(changed, expected)
        except AssertionError:
            pass
        else:
            raise AssertionError("altered committed member accepted")
        pointer = store / "active.sdn"
        state = pointer.stat()
        pointer.write_bytes(b"forged")
        os.utime(pointer, ns=(state.st_atime_ns, state.st_mtime_ns))
        assert observe_installation(store, "lib/payload.bin", hash_contents=False) != metadata_only(before)
        # A second member changes the committed generation inventory.
        (generation / "extra").write_bytes(b"new")
        assert len(observe_installation(store, "lib/payload.bin", hash_contents=False)) == 4
        payload.write_bytes(b"ABC")
        try:
            verify_generation_inventory(observe_installation(store, "lib/payload.bin", hash_contents=True), expected)
        except AssertionError:
            pass
        else:
            raise AssertionError("unexpected committed member accepted")


def require_apply_work(value, expected, expected_members):
    keys = {"archive_stages", "staged_members", "leaf_activations",
            "graph_preparations", "graph_activations", "active_replays"}
    if (not isinstance(value, dict) or set(value) != keys or
            any(type(count) is not int or count < 0 for count in value.values())):
        raise ValueError("missing or invalid apply work counters")
    # This independent fixture resolves one exact signed dependency-free leaf.
    # Check measured completions against externally known workload cardinality.
    cold = expected == "activated"
    required = {"archive_stages": int(cold), "staged_members": expected_members if cold else 0,
                "leaf_activations": int(cold), "graph_preparations": 0,
                "graph_activations": 0, "active_replays": int(not cold)}
    if value != required:
        raise ValueError("native apply work disagrees with the known leaf fixture")
    return value


def require_install_result(stdout, expected, archive_sha, observe, observe_work=False, expected_members=None):
    result = json.loads(stdout)
    observation = None
    if observe:
        observation = result.pop("stage_observation")
        if (not isinstance(observation, dict) or
                set(observation) != {"planning_ns", "apply_ns"} or
                any(type(value) is not int or value < 0 for value in observation.values())):
            raise ValueError("requested native stage observation is unavailable or invalid")
    apply_work = None
    if observe_work:
        apply_work = require_apply_work(result.pop("work_observation"), expected, expected_members)
    if result != {"status": expected, "archive_sha256": archive_sha}:
        raise ValueError("unexpected install status or archive digest")
    return observation, apply_work


def check_stage_fixture():
    base = {"status": "already_active", "archive_sha256": "abc"}
    assert require_install_result(json.dumps(base), "already_active", "abc", False) == (None, None)
    valid = {"planning_ns": 10, "apply_ns": 0}
    assert require_install_result(json.dumps(dict(base, stage_observation=valid)),
                                  "already_active", "abc", True) == (valid, None)
    for invalid in (None, {}, {"planning_ns": -1, "apply_ns": 0},
                    {"planning_ns": True, "apply_ns": 0},
                    {"planning_ns": 1, "apply_ns": 2, "extra": 3}):
        try:
            require_install_result(json.dumps(dict(base, stage_observation=invalid)),
                                   "already_active", "abc", True)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid stage observation accepted")
    warm = {"archive_stages": 0, "staged_members": 0, "leaf_activations": 0,
            "graph_preparations": 0, "graph_activations": 0, "active_replays": 1}
    assert require_install_result(json.dumps(dict(base, stage_observation=valid, work_observation=warm)),
                                  "already_active", "abc", True, True, 4) == (valid, warm)
    cold = dict(warm, archive_stages=1, staged_members=4, leaf_activations=1, active_replays=0)
    assert require_apply_work(cold, "activated", 4) == cold
    for invalid in (None, {}, dict(warm, archive_stages=1), dict(warm, active_replays=True),
                    dict(warm, staged_members=1), dict(warm, graph_preparations=1)):
        try:
            require_apply_work(invalid, "already_active", 4)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid native warm-work count accepted")


def main():
    if not __debug__:
        raise RuntimeError("benchmark requires Python assertions; do not use -O or PYTHONOPTIMIZE")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, nargs="?")
    parser.add_argument("archive", type=Path, nargs="?")
    parser.add_argument("--target")
    parser.add_argument("--package", default="@fixture/stream-pack")
    parser.add_argument("--payload", default="lib/payload.bin")
    parser.add_argument("--trials", type=int, default=7)
    parser.add_argument("--temp-parent", type=Path)
    parser.add_argument("--timeout", type=int, default=1200)
    parser.add_argument("--budget-seconds", type=int, default=900,
                        help="aggregate install/version workload deadline, at most 900 seconds")
    parser.add_argument("--binary-source-commit", default="unspecified")
    parser.add_argument("--filesystem-description", default="unmeasured")
    parser.add_argument("--observe-process-work", action="store_true",
                        help="require exact Windows CPython child lifetime CPU, peak working set and OS I/O counters")
    parser.add_argument("--observe-work", action="store_true",
                        help="require package apply-boundary completion counters on every successful install")
    parser.add_argument("--expected-binary-sha256")
    parser.add_argument("--expected-archive-sha256")
    parser.add_argument("--observe-stages", action="store_true",
                        help="require native monotonic planning/apply observations in addition to process timing")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        assert distribution([9, 1, 5])["median_ns_decimal"] == "5"
        assert distribution([1, 2])["median_ns_decimal"] == "1.5"
        assert distribution(list(range(1, 21)))["p95_nearest_rank_ns"] == 19
        assert fixture.sdn({"schema": "simple-package-benchmark/1", "counts": [1, 2]})
        check_observation_fixture()
        check_stage_fixture()
        assert process_work_distribution([1, 2], "bytes") == {
            "unit": "bytes", "samples": [1, 2], "median_decimal": "1.5", "p95_nearest_rank": 2}
        try:
            summarize_process_work([{}])
        except ValueError:
            pass
        else:
            raise AssertionError("missing process counters accepted")
        assert remaining_timeout(10_000_000_000, 20, 5_000_000_000) == 5
        assert remaining_timeout(10_000_000_000, 2, 5_000_000_000) == 2
        try:
            remaining_timeout(10, 1, 10)
        except TimeoutError:
            pass
        else:
            raise AssertionError("expired deadline accepted")
        print("PASS statistics, SDN, archive inventory, committed-file, stage, package apply-work, process-work record and deadline smoke; no native benchmark executed")
        return
    if args.observe_process_work:
        try:
            process_work.require_provider()
        except RuntimeError as error:
            parser.error(str(error))
    if not args.binary or not args.archive or not args.target:
        parser.error("binary, archive and --target are required")
    if (not 3 <= args.trials <= 30 or not 1 <= args.timeout <= 3600 or
            not 1 <= args.budget_seconds <= 900):
        parser.error("require 3..30 trials, 1..3600 second timeout and 1..900 second workload budget")
    binary = args.binary.resolve(strict=True)
    archive = args.archive.resolve(strict=True)
    if not 18 <= archive.stat().st_size <= 32 * 1024 * 1024:
        parser.error("signing fixture supports archives from 18 bytes to 32 MiB")
    if Path(args.payload).name != "payload.bin":
        parser.error("this fixture requires a uniquely named payload.bin member")
    binary_sha = file_digest(binary)
    archive_sha = file_digest(archive)
    for label, actual, expected in (("binary", binary_sha, args.expected_binary_sha256),
                                    ("archive", archive_sha, args.expected_archive_sha256)):
        if expected is not None and expected != actual:
            parser.error(f"approved {label} SHA-256 does not match exact input bytes")
    expected_inventory = archive_inventory(archive)
    if args.payload not in expected_inventory:
        parser.error("payload must be an independently verified regular archive member")
    expected_payload = expected_inventory[args.payload][1]
    root = Path(tempfile.mkdtemp(prefix="pkg-benchmark-", dir=args.temp_parent)).resolve()
    snapshot = root / "snapshot"
    with tempfile.TemporaryDirectory(prefix="signing-", dir=root) as keys:
        fixture.export_offline(Path(keys), snapshot, archive.read_bytes(), args.target,
                               package_name=args.package)
    toolchain = Path(__file__).resolve().parents[3] / "release/version.sdn"
    command = [str(binary), "pkg", "install", f"{args.package}@{fixture.VERSION}",
               "--kind=library", f"--registry={fixture.REGISTRY}",
               f"--registry-binding={snapshot / 'binding.sdn'}",
               f"--registry-snapshot-dir={snapshot}", f"--toolchain-version={toolchain}", "--json"]
    if args.observe_stages:
        command.append("--observe-stages")
    if args.observe_work:
        command.append("--observe-work")
    # Fresh subprocesses inherit OS/toolchain essentials, never a prior Simple
    # source authority, provider override, cache location or fixture state.
    clean_env = {key: value for key, value in os.environ.items()
                 if not key.upper().startswith("SIMPLE_")}
    workload_start = time.perf_counter_ns()
    deadline_ns = workload_start + args.budget_seconds * 1_000_000_000

    def run(label, store, expected=None):
        env = dict(clean_env, SIMPLE_USER_STORAGE_ROOT=str(store),
                   SIMPLE_WORKTREE_STORAGE_ROOT=str(root / (store.name + "-worktree")),
                   SIMPLE_CACHE=str(root / (store.name + "-cache")))
        started = time.perf_counter_ns()
        timeout = remaining_timeout(deadline_ns, args.timeout, started)
        work = None
        if args.observe_process_work and expected is not None:
            elapsed, child, work = process_work.run_observed(
                command, cwd=root, env=env, timeout=timeout, started_ns=started)
        else:
            child = subprocess.run(command, cwd=root, env=env, capture_output=True, text=True,
                                   timeout=timeout)
            elapsed = time.perf_counter_ns() - started
        (root / (label + ".log")).write_text(child.stdout + child.stderr, encoding="utf-8")
        if expected is not None:
            assert child.returncode == 0, (label, root, child.returncode)
            observation, apply_work = require_install_result(child.stdout, expected, archive_sha,
                args.observe_stages, args.observe_work, len(expected_inventory))
            return elapsed, observation, work, apply_work
        return elapsed, child, work, None

    # Correctness is separate from the sample arrays. Successful command JSON
    # alone does not establish installed member bytes or unchanged activation.
    correctness_store = root / "correctness"
    run("correctness-cold", correctness_store, "activated")
    payloads = list(long_path(correctness_store).rglob("payload.bin"))
    assert len(payloads) == 1 and file_digest(payloads[0]) == expected_payload, root
    pointers = list(long_path(correctness_store).rglob("active.sdn"))
    assert len(pointers) == 1, root
    correctness_before = observe_installation(correctness_store, args.payload, hash_contents=True)
    verify_generation_inventory(correctness_before, expected_inventory)
    raw = snapshot / "objects/sha256" / (archive_sha + ".spk")
    held = raw.with_suffix(".held")
    raw.rename(held)
    try:
        run("correctness-no-artifact-warm", correctness_store, "already_active")
    finally:
        held.rename(raw)
    assert observe_installation(correctness_store, args.payload, hash_contents=True) == correctness_before, root
    with raw.open("r+b") as source:
        original = source.read(1)
        source.seek(0)
        source.write(bytes([original[0] ^ 1]))
    try:
        _, corrupt, _, _ = run("correctness-corrupt", root / "corrupt")
        refusal = (corrupt.stdout + corrupt.stderr).lower()
        assert corrupt.returncode != 0 and ("sha256" in refusal or "sha-256" in refusal), root
        assert not list(long_path(root / "corrupt").rglob("active.sdn")), root
    finally:
        with raw.open("r+b") as source:
            source.write(original)

    cold = []
    cold_work = []
    cold_apply_work = []
    cold_stages = {"planning_ns": [], "apply_ns": []}
    for trial in range(args.trials):
        store = root / f"fresh-{trial}"
        elapsed, stages, work, apply_work = run(f"cold-{trial}", store, "activated")
        if apply_work is not None:
            cold_apply_work.append(apply_work)
        if work is not None:
            cold_work.append(work)
        if stages is not None:
            for key in cold_stages:
                cold_stages[key].append(stages[key])
        verify_generation_inventory(observe_installation(store, args.payload, hash_contents=True), expected_inventory)
        cold.append(elapsed)
    warm_store = root / "warm"
    run("warm-preparation-unmeasured", warm_store, "activated")
    warm_payload, = long_path(warm_store).rglob("payload.bin")
    assert file_digest(warm_payload) == expected_payload, root
    warm_before = observe_installation(warm_store, args.payload, hash_contents=True)
    verify_generation_inventory(warm_before, expected_inventory)
    warm_metadata = metadata_only(warm_before)
    warm = []
    warm_work = []
    warm_apply_work = []
    warm_stages = {"planning_ns": [], "apply_ns": []}
    for trial in range(args.trials):
        elapsed, stages, work, apply_work = run(f"warm-{trial}", warm_store, "already_active")
        if apply_work is not None:
            warm_apply_work.append(apply_work)
        if work is not None:
            warm_work.append(work)
        if stages is not None:
            for key in warm_stages:
                warm_stages[key].append(stages[key])
        warm.append(elapsed)
        assert observe_installation(warm_store, args.payload, hash_contents=False) == warm_metadata, root
    assert observe_installation(warm_store, args.payload, hash_contents=True) == warm_before, root
    assert file_digest(binary) == binary_sha and file_digest(archive) == archive_sha
    version = subprocess.run([str(binary), "--version"], cwd=root, env=clean_env,
                             capture_output=True, text=True,
                             timeout=remaining_timeout(deadline_ns, 30, time.perf_counter_ns()))
    workload_end = time.perf_counter_ns()
    remaining_timeout(deadline_ns, args.timeout, workload_end)
    report = {"schema": "simple-package-benchmark/1", "workload": "signed-offline-single-library",
              "binary": str(binary), "binary_sha256": binary_sha,
              "binary_source_commit_claim": args.binary_source_commit,
              "binary_version_exit": version.returncode,
              "binary_version_output": (version.stdout + version.stderr)[:4096],
              "archive": str(archive), "archive_sha256": archive_sha,
              "archive_bytes": archive.stat().st_size, "payload_sha256": expected_payload,
              "snapshot_sha256": file_digest(snapshot / "snapshot.sdn"),
              "binding_sha256": file_digest(snapshot / "binding.sdn"),
              "toolchain_manifest_sha256": file_digest(toolchain),
              "target": args.target, "package": args.package, "version": fixture.VERSION,
              "platform": platform.platform(), "machine": platform.machine(),
              "python": platform.python_version(), "storage_root": str(root),
              "storage_device": str(root.stat().st_dev), "storage_free_bytes_at_report": shutil.disk_usage(root).free,
              "filesystem_operator_description": args.filesystem_description,
              "os_page_cache": "uncontrolled", "network": "offline snapshot provider",
              "timing_scope": "process spawn through captured stdout/stderr completion; validation excluded",
              "correctness": "passed separately: payload bytes, unavailable-artifact warm, unchanged committed files, corruption refusal",
              "fresh_store": distribution(cold), "already_active": distribution(warm),
              "observed_cold_invariants": {"measured_activations_checked": len(cold),
                  "regular_archive_members_checked_per_activation": len(expected_inventory),
                  "all_committed_member_lengths_and_sha256_match_archive": True},
              "workload_budget_seconds": args.budget_seconds,
              "observed_workload_elapsed_ns": workload_end - workload_start,
              "observed_status_counts": {"measured_activated": len(cold), "measured_already_active": len(warm)},
              "observed_warm_invariants": {"unavailable_artifact_replays": 1,
                  "measured_replays_checked": len(warm),
                  "committed_files_including_pointer_and_receipt": len(warm_before),
                  "unchanged_paths_size_mtime_and_reported_file_identity": True,
                  "unchanged_final_committed_file_sha256": True},
              "work_counters": "no individual transfer/decode/build/solver counts; optional apply-boundary observations are separate"}
    if args.observe_stages:
        report["native_stage_observations"] = {
            "scope": "planning after argument parsing through metadata/graph/lock preparation; apply through returned activation outcome",
            "fresh_store": {key: distribution(values) for key, values in cold_stages.items()},
            "already_active": {key: distribution(values) for key, values in warm_stages.items()}}
    if args.observe_process_work:
        assert len(cold_work) == args.trials and len(warm_work) == args.trials
        report["observed_process_work"] = {
            "provider": "Windows CPython retained direct-child process handle",
            "scope": "direct child lifetime, including non-package I/O, excluding descendants; kernel peak working set, not sampled RSS",
            "fresh_store": summarize_process_work(cold_work),
            "already_active": summarize_process_work(warm_work)}
    if args.observe_work:
        assert len(cold_apply_work) == args.trials and len(warm_apply_work) == args.trials
        report["native_apply_work_observations"] = {
            "scope": "successful apply-boundary completions; no physical I/O or decoder counts",
            "fresh_store": {key: process_work_distribution([row[key] for row in cold_apply_work], "members" if key == "staged_members" else "operations")
                            for key in cold_apply_work[0]},
            "already_active": {key: process_work_distribution([row[key] for row in warm_apply_work], "members" if key == "staged_members" else "operations")
                               for key in warm_apply_work[0]}}
    report_path = root / "benchmark.sdn"
    report_path.write_text(fixture.sdn(report) + "\n", encoding="utf-8")
    print(report_path)


if __name__ == "__main__":
    main()
