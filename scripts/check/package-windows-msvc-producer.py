#!/usr/bin/env python3
"""Qualify and retain the canonical MSVC bootstrap product, not a ladder handoff."""
import hashlib
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def fields(path):
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if "=" in line:
            key, value = line.split("=", 1)
            if key in result:
                raise ValueError(f"duplicate receipt field: {key}")
            result[key] = value
    return result


def require(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: expected {expected!r}, observed {actual!r}")


def native_path(value):
    if os.name == "nt" and value.startswith("/"):
        value = subprocess.check_output(["cygpath", "-m", value], text=True).strip()
    return Path(value).resolve(strict=True)


def storage_context(source_root, storage_receipt, expected_build_root, revision):
    source_root = source_root.resolve(strict=True)
    require((source_root / ".bootstrap-pinned-sha").read_text().strip(), revision, "canonical source pin")
    row = fields(storage_receipt)
    require(row.get("schema"), "simple-bootstrap-storage-v1", "canonical storage schema")
    require(row.get("output_source"), "centralized-default", "canonical default output selection")
    require(row.get("legacy_override"), "false", "no legacy output override")
    output = native_path(row["output_root"])
    require(output, expected_build_root.resolve(strict=True), "canonical projected output root")
    storage = native_path(row["worktree_root"])
    if not output.is_relative_to(storage):
        raise ValueError("canonical bootstrap output escapes its storage authority")
    return output


def stage3_location(output):
    # The canonical resume owner publishes this manifest under output/stage3;
    # the executable location comes from its receipt, not a controller guess.
    stage = output / "stage3/x86_64-pc-windows-msvc"
    row = fields(stage / "provenance.env")
    if not row.get("stage3_path"):
        raise ValueError("canonical stage3 path is missing")
    candidate = native_path(row["stage3_path"])
    require(candidate, (stage / "simple.exe").resolve(strict=True), "canonical stage3 executable path")
    return stage


def validate_admission(stage):
    candidate = stage / "simple.exe"
    provenance = fields(stage / "provenance.env")
    for key, value in {"status": "pass", "platform": "x86_64-pc-windows-msvc",
                       "artifact_kind": "pure-simple-bootstrap-compiler",
                       "stage3_sanity_status": "pass"}.items():
        require(provenance.get(key), value, f"canonical admission {key}")
    binary_sha = sha(candidate)
    require(provenance.get("stage3_sha256"), binary_sha, "admitted binary SHA")
    require(provenance.get("stage3_sanity_evidence_sha256"),
            sha(stage / "stage3-sanity.env"), "canonical sanity SHA")
    sanity = fields(stage / "stage3-sanity.env")
    require(sanity.get("schema"), "simple-bootstrap-sanity-evidence-v1", "canonical sanity schema")
    require(sanity.get("status"), "pass", "canonical sanity status")
    for key in ("candidate_sha256_before", "candidate_sha256_after"):
        require(sanity.get(key), binary_sha, f"canonical sanity {key}")
    return provenance, binary_sha


def copy_product(stage, output, binary_sha):
    # Preserve the admitted sibling layout for the copied executable. Original
    # absolute-path receipts remain historical; Hello qualifies these copied bytes.
    shutil.copytree(stage, output, ignore=shutil.ignore_patterns(
        "stage2-native-cache", "stage3-native-cache", "stage3-home", "stage3-tmp"))
    packaged = output / "simple.exe"
    require(sha(packaged), binary_sha, "packaged producer SHA")
    # PE dependent DLLs must be discoverable beside the copied image, without
    # relying on the original stage directory. Reject conflicting same-name DLLs.
    for dll in stage.rglob("*.dll"):
        destination = output / dll.name
        if destination.exists():
            require(sha(destination), sha(dll), f"runtime DLL collision {dll.name}")
        else:
            shutil.copy2(dll, destination)
    return packaged


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--storage-receipt", type=Path, required=True)
    parser.add_argument("--expected-build-root", type=Path, required=True)
    parser.add_argument("--resolve-storage", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    os.chdir(root)
    source = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(source, os.environ["GITHUB_SHA"], "source revision")
    source_root = args.source_root.resolve(strict=True)
    pinned_head = subprocess.check_output(["git", "-C", str(source_root), "rev-parse", "HEAD"], text=True).strip()
    require(pinned_head, source, "pinned source HEAD")
    build_root = storage_context(source_root, args.storage_receipt, args.expected_build_root, source)
    if args.resolve_storage:
        print(build_root)
        return
    stage = stage3_location(build_root)
    candidate = stage / "simple.exe"
    provenance, binary_sha = validate_admission(stage)
    output = root / "build/msvc-producer/windows-x86_64-msvc-p3"
    packaged = copy_product(stage, output, binary_sha)
    os.environ.update(SIMPLE_NO_STUB_FALLBACK="1", SIMPLE_LIB=str(source_root / "src"),
                      SIMPLE_PROJECT_ROOT=str(source_root))
    os.environ["PATH"] = str(output) + os.pathsep + os.environ["PATH"]
    evidence = output / "hello"
    evidence.mkdir()
    hello = evidence / "hello.spl"
    hello.write_text('fn main() -> i64:\n    print "Hello MSVC producer"\n    0\n', encoding="utf-8")
    runner = root / "scripts/bootstrap/run-process-group-bounded-log-windows.py"
    runner_sha = sha(runner)

    def bounded(label, argv, seconds):
        log = evidence / f"{label}.log"
        receipt = evidence / f"{label}.env"
        subprocess.run(["python", str(runner), "--output-parent", str(evidence),
                        "--log-leaf", log.name, "--receipt-leaf", receipt.name,
                        "--helper-sha256", runner_sha, "--max-bytes", "16777216",
                        "--timeout-seconds", str(seconds), "--term-grace-seconds", "10",
                        "--root-exit-policy=wait-job", "--", *map(str, argv)], check=True)
        proof = fields(receipt)
        require(proof.get("status"), "complete", f"{label} receipt status")
        require(proof.get("raw_status"), "0", f"{label} native exit")
        require(proof.get("native_exit_status"), "0", f"{label} native root exit")
        require(proof.get("reason"), "child-exit", f"{label} completion reason")
        require(proof.get("helper_sha256"), runner_sha, f"{label} helper SHA")
        require(proof.get("log_sha256"), sha(log), f"{label} log SHA")
        return log

    cache = root / "build/msvc-producer-hello-cache"
    bounded("pe-imports", [Path(os.environ["LLVM_ROOT"]) / "bin/llvm-readobj.exe",
                            "--coff-imports", packaged], 60)
    executable = evidence / "hello.exe"
    compile_argv = [str(packaged), "native-build", "--target", "x86_64-pc-windows-msvc",
                    "--runtime-bundle", "core-c-bootstrap", "--entry", str(hello),
                    "--mode", "one-binary", "--threads", "2", "--cache-dir", str(cache),
                    "--output", str(executable)]
    # JSON here records interoperable process argv; producer metadata below is SDN.
    (evidence / "compile-argv.json").write_text(json.dumps(compile_argv), encoding="utf-8")
    bounded("compile", compile_argv, 2700)
    run_log = bounded("execute", [executable], 60)
    require(run_log.read_bytes().replace(b"\r\n", b"\n"), b"Hello MSVC producer\n", "Hello output")
    require(sha(candidate), binary_sha, "unchanged producer after Hello")
    require(sha(packaged), binary_sha, "unchanged packaged producer after Hello")

    # Preserve original authority receipts as historical build evidence, including
    # their original paths. They are not portable claims of re-admission.
    shutil.copy2(build_root / "windows-stage3-planner-admission-v2.env", output)
    shutil.copy2(args.storage_receipt, output / "canonical-storage-authority.sdn")
    inventory = "runtime_files:\n" + "".join(
        f"  - path: {json.dumps(path.relative_to(output).as_posix())}\n    sha256: {json.dumps(sha(path))}\n"
        for path in sorted(output.rglob("*")) if path.is_file() and evidence not in path.parents)
    (output / "runtime-files.sdn").write_text(inventory, encoding="utf-8")
    (output / "PHASE").write_text("3\n", encoding="ascii")
    (output / "simple.exe.sha256").write_text(binary_sha + "  simple.exe\n", encoding="ascii")
    values = {
        "schema": "simple-approved-producer-v1", "platform": "windows-x86_64-msvc",
        "target": "x86_64-pc-windows-msvc", "phase": "3", "cli_role": "bootstrap_only",
        "source_revision": source, "binary_sha256": binary_sha,
        "pinned_source_root": str(source_root), "canonical_build_root": str(build_root),
        "canonical_storage_receipt_sha256": sha(args.storage_receipt), "hello_no_stub_fallback": "1",
        "workflow": ".github/workflows/windows-build.yml", "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "canonical_admission_sha256": sha(stage / "provenance.env"),
        "hello_compile_receipt_sha256": sha(evidence / "compile.env"),
        "hello_execute_receipt_sha256": sha(evidence / "execute.env"),
        "hello_binary_sha256": sha(executable), "llvm_version": os.environ["LLVM_VERSION"],
        "llvm_archive_sha256": os.environ["LLVM_ARCHIVE_SHA256"],
        "host_llvm_sha256": sha(Path(os.environ["SIMPLE_LLVM_PATH"])),
        "runtime_files_sha256": sha(output / "runtime-files.sdn"),
        "pe_imports_receipt_sha256": sha(evidence / "pe-imports.env"),
        "runtime_origin_snapshot_sha256": provenance["runtime_origin_snapshot_sha256"],
        "runtime_admitted_snapshot_sha256": provenance["runtime_admitted_snapshot_sha256"],
        "tool_authority_sha256": provenance["tool_authority_sha256"],
    }
    (output / "PROVENANCE.sdn").write_text("producer:\n" + "".join(
        f"  {key}: {json.dumps(value)}\n" for key, value in values.items()), encoding="utf-8")
    print(f"Qualified MSVC bootstrap-only P3 {binary_sha}; full CLI remains separate")


if __name__ == "__main__":
    main()
