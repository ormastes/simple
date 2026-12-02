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
        assert observe_installation(store, "lib/payload.bin", hash_contents=False) == metadata_only(before)
        # A same-length, same-timestamp rewrite is observable in the hash check.
        state = payload.stat()
        payload.write_bytes(b"XYZ")
        os.utime(payload, ns=(state.st_atime_ns, state.st_mtime_ns))
        assert observe_installation(store, "lib/payload.bin", hash_contents=False) == metadata_only(before)
        changed = observe_installation(store, "lib/payload.bin", hash_contents=True)
        assert changed != before
        pointer = store / "active.sdn"
        state = pointer.stat()
        pointer.write_bytes(b"forged")
        os.utime(pointer, ns=(state.st_atime_ns, state.st_mtime_ns))
        assert observe_installation(store, "lib/payload.bin", hash_contents=False) != metadata_only(before)
        # A second member changes the committed generation inventory.
        (generation / "extra").write_bytes(b"new")
        assert len(observe_installation(store, "lib/payload.bin", hash_contents=False)) == 4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, nargs="?")
    parser.add_argument("archive", type=Path, nargs="?")
    parser.add_argument("--target")
    parser.add_argument("--package", default="@fixture/stream-pack")
    parser.add_argument("--payload", default="lib/payload.bin")
    parser.add_argument("--trials", type=int, default=7)
    parser.add_argument("--temp-parent", type=Path)
    parser.add_argument("--timeout", type=int, default=1200)
    parser.add_argument("--binary-source-commit", default="unspecified")
    parser.add_argument("--filesystem-description", default="unmeasured")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        assert distribution([9, 1, 5])["median_ns_decimal"] == "5"
        assert distribution([1, 2])["median_ns_decimal"] == "1.5"
        assert distribution(list(range(1, 21)))["p95_nearest_rank_ns"] == 19
        assert fixture.sdn({"schema": "simple-package-benchmark/1", "counts": [1, 2]})
        check_observation_fixture()
        print("PASS statistics, SDN and committed-file observation smoke; no native benchmark executed")
        return
    if not args.binary or not args.archive or not args.target:
        parser.error("binary, archive and --target are required")
    if not 3 <= args.trials <= 30 or not 1 <= args.timeout <= 3600:
        parser.error("require 3..30 trials and 1..3600 second timeout")
    binary = args.binary.resolve(strict=True)
    archive = args.archive.resolve(strict=True)
    if not 18 <= archive.stat().st_size <= 32 * 1024 * 1024:
        parser.error("signing fixture supports archives from 18 bytes to 32 MiB")
    if Path(args.payload).name != "payload.bin":
        parser.error("this fixture requires a uniquely named payload.bin member")
    binary_sha = file_digest(binary)
    archive_sha = file_digest(archive)
    with tarfile.open(archive, "r:gz") as packed:
        member = packed.getmember(args.payload)
        if not member.isfile() or not 0 <= member.size <= 1024 * 1024 * 1024:
            parser.error("payload must be a bounded regular member")
        with packed.extractfile(member) as source:
            expected_payload = hashlib.file_digest(source, "sha256").hexdigest()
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
    # Fresh subprocesses inherit OS/toolchain essentials, never a prior Simple
    # source authority, provider override, cache location or fixture state.
    clean_env = {key: value for key, value in os.environ.items()
                 if not key.upper().startswith("SIMPLE_")}

    def run(label, store, expected=None):
        env = dict(clean_env, SIMPLE_USER_STORAGE_ROOT=str(store),
                   SIMPLE_WORKTREE_STORAGE_ROOT=str(root / (store.name + "-worktree")),
                   SIMPLE_CACHE=str(root / (store.name + "-cache")))
        started = time.perf_counter_ns()
        child = subprocess.run(command, cwd=root, env=env, capture_output=True,
                               text=True, timeout=args.timeout)
        elapsed = time.perf_counter_ns() - started
        (root / (label + ".log")).write_text(child.stdout + child.stderr, encoding="utf-8")
        if expected is not None:
            assert child.returncode == 0, (label, root, child.returncode)
            assert json.loads(child.stdout) == {"status": expected, "archive_sha256": archive_sha}, (label, root)
        return elapsed, child

    # Correctness is separate from the sample arrays. Successful command JSON
    # alone does not establish installed member bytes or unchanged activation.
    correctness_store = root / "correctness"
    run("correctness-cold", correctness_store, "activated")
    payloads = list(long_path(correctness_store).rglob("payload.bin"))
    assert len(payloads) == 1 and file_digest(payloads[0]) == expected_payload, root
    pointers = list(long_path(correctness_store).rglob("active.sdn"))
    assert len(pointers) == 1, root
    correctness_before = observe_installation(correctness_store, args.payload, hash_contents=True)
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
        _, corrupt = run("correctness-corrupt", root / "corrupt")
        refusal = (corrupt.stdout + corrupt.stderr).lower()
        assert corrupt.returncode != 0 and ("sha256" in refusal or "sha-256" in refusal), root
        assert not list(long_path(root / "corrupt").rglob("active.sdn")), root
    finally:
        with raw.open("r+b") as source:
            source.write(original)

    cold = []
    for trial in range(args.trials):
        elapsed, _ = run(f"cold-{trial}", root / f"fresh-{trial}", "activated")
        cold.append(elapsed)
    warm_store = root / "warm"
    run("warm-preparation-unmeasured", warm_store, "activated")
    warm_payload, = long_path(warm_store).rglob("payload.bin")
    assert file_digest(warm_payload) == expected_payload, root
    warm_before = observe_installation(warm_store, args.payload, hash_contents=True)
    warm_metadata = metadata_only(warm_before)
    warm = []
    for trial in range(args.trials):
        elapsed, _ = run(f"warm-{trial}", warm_store, "already_active")
        warm.append(elapsed)
        assert observe_installation(warm_store, args.payload, hash_contents=False) == warm_metadata, root
    assert observe_installation(warm_store, args.payload, hash_contents=True) == warm_before, root
    assert file_digest(binary) == binary_sha and file_digest(archive) == archive_sha
    version = subprocess.run([str(binary), "--version"], cwd=root, env=clean_env,
                             capture_output=True, text=True, timeout=30)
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
              "observed_status_counts": {"measured_activated": len(cold), "measured_already_active": len(warm)},
              "observed_warm_invariants": {"unavailable_artifact_replays": 1,
                  "measured_replays_checked": len(warm),
                  "committed_files_including_pointer_and_receipt": len(warm_before),
                  "unchanged_paths_size_mtime_and_reported_file_identity": True,
                  "unchanged_final_committed_file_sha256": True},
              "work_counters": "not instrumented; no transfer/decode/build/RSS claims"}
    report_path = root / "benchmark.sdn"
    report_path.write_text(fixture.sdn(report) + "\n", encoding="utf-8")
    print(report_path)


if __name__ == "__main__":
    main()
