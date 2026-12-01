#!/usr/bin/env python3
"""Bind historical failure evidence to an explicitly requested current-source diagnostic.

This restores no compiler/runtime and grants no producer or memory admission.
GitHub wire JSON is input only; new receipts are flat scalar SDN.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys

PINS = dict(repo="ormastes/simple", run=46342268925, artifact=15349835202,
            source="228bc0c873f1315fa2fb853075a39b8ca28fb87c", attempt=1,
            workflow=".github/workflows/windows-build.yml",
            name="msvc-bootstrap-critical-228bc0c873f1315fa2fb853075a39b8ca28fb87c",
            zip_digest="sha256:d7fce5f4c169fddf04221b47549ea737f8592d8da13558d38903086ced2fe9f2",
            zip_bytes=22357197, manifest="ca5978c292cbcf4be22d28283686af531aa31e7a9494e6987dd207ac882d3e15",
            cli="de1c3133bc48ebb2669f25876abd79a1b356231788e42e77bbd25c2fab28646e",
            runner="e62fdc59ff60ef2d952a146daf9a9c044c6a5ff28ac3aa0b6d2a75c69fcb675d",
            combined="26fa0184881b366503bd91e670a916bae4c46146308e8fde641b3d9de1f28d48", members=55,
            member_bytes=64181046)
OLD_COMPILER = "5e7ebf3df278f049c1890501d82aaeaf98c0cb4183248cf274dca7d5df796b9c"
REFUSAL = b"memory budget cannot fit an explicitly requested MIR worker alongside the coordinator"
CLI_LOG = "matrix/verification/logs/compiler_cli_build.log"
RUNNER_LOG = "matrix/verification/logs/test_runner_build.log"
REPARSE = getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0x400)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_id(value):
    require(re.fullmatch(r"[0-9a-f]{40}", value or "") is not None, "invalid current source identity")
    require(value != PINS["source"], "historical failed source is not the changed-source diagnostic")
    return value


def inputs(enabled, producer, jobs):
    require(enabled in ("true", "false") and producer in ("true", "false"), "boolean inputs must be true or false")
    require(enabled != "true" or producer == "true", "single_unit_diagnostic requires producer_only=true")
    require(enabled != "true" or jobs == "1", "single_unit_diagnostic requires jobs=1")


def read_sdn(path):
    require(path.stat().st_size <= 1024 * 1024, "receipt exceeds bound")
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        key, value = line.split(": ", 1)
        require(key not in out, "duplicate receipt key")
        out[key] = json.loads(value)
    return out


def regular(path):
    row = path.lstat()
    require(not stat.S_ISLNK(row.st_mode) and not getattr(row, "st_file_attributes", 0) & REPARSE,
            "evidence reparse entry refused")
    return row


def contained(path, root):
    path, root = path.absolute(), root.absolute()
    require(path == root or root in path.parents, "evidence lexical escape")
    regular(root)
    current = root
    for part in path.relative_to(root).parts:
        current /= part
        regular(current)
    resolved = path.resolve(strict=True)
    require(resolved == root or root in resolved.parents, "evidence physical escape")


def read_regular(path, root, limit):
    contained(path, root)
    before = path.stat()
    require(stat.S_ISREG(before.st_mode) and before.st_size <= limit, "evidence file exceeds bound")
    with path.open("rb") as stream:
        opened = os.fstat(stream.fileno())
        require((opened.st_dev, opened.st_ino, opened.st_size) == (before.st_dev, before.st_ino, before.st_size),
                "evidence opened identity changed")
        data = stream.read(limit + 1)
    contained(path, root)
    after = path.stat()
    require(len(data) <= limit and len(data) == opened.st_size and
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns) ==
            (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns), "evidence changed during read")
    return data


def ordinary_or_missing(path, root):
    """Missing is allowed only after inspecting every existing prefix by lstat."""
    path, root = path.absolute(), root.absolute()
    require(path == root or root in path.parents, "evidence lexical escape")
    regular(root)
    current = root
    for part in path.relative_to(root).parts:
        current /= part
        try:
            regular(current)  # lstat also sees dangling links/junctions.
        except FileNotFoundError:
            return False
    contained(path, root)
    return True


def owner(workspace):
    workspace = Path(workspace).absolute()
    regular(workspace)
    require(workspace.resolve(strict=True) == workspace, "workspace physical spelling differs")
    return workspace / ".msvc-single-unit-diagnostic"


def write_sdn(path, values, root):
    contained(path.parent, root)
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        for key, value in values.items():
            stream.write(key + ": " + json.dumps(value) + "\n")
    contained(path, root)


def metadata(run, artifacts, pins=PINS):
    require(run.get("id") == pins["run"] and run.get("head_sha") == pins["source"], "historical run/source mismatch")
    require(run.get("repository", {}).get("full_name") == pins["repo"], "historical repository mismatch")
    require(run.get("path") == pins["workflow"] and run.get("event") == "workflow_dispatch", "historical workflow mismatch")
    require(run.get("run_attempt") == pins["attempt"] and run.get("status") == "completed" and
            run.get("conclusion") == "failure", "historical failed attempt mismatch")
    rows = artifacts.get("artifacts", [])
    require(artifacts.get("total_count") == len(rows), "truncated artifact metadata")
    matches = [row for row in rows if row.get("name") == pins["name"]]
    require(len(matches) == 1, "historical artifact name is absent or ambiguous")
    row = matches[0]
    require(row.get("id") == pins["artifact"] and row.get("expired") is False, "historical artifact identity/expiry mismatch")
    require(row.get("digest") == pins["zip_digest"] and row.get("size_in_bytes") == pins["zip_bytes"], "historical artifact digest/size mismatch")
    require(row.get("workflow_run", {}).get("id") == pins["run"] and
            row.get("workflow_run", {}).get("head_sha") == pins["source"], "artifact run/source mismatch")


def verified_tree(root, pins=PINS):
    contained(root, root)
    manifest = root / "retention.sdn"
    contained(manifest, root)
    require(sha(read_regular(manifest, root, 1024 * 1024)) == pins["manifest"], "historical critical manifest SHA mismatch")
    rows = read_sdn(manifest)
    require(rows.get("schema") == "msvc-bootstrap-retention-v1" and rows.get("status") == "COMPLETE" and
            rows.get("source") == pins["source"], "critical manifest identity/completeness mismatch")
    expected, total = {"retention.sdn"}, 0
    for key, state in rows.items():
        if not key.endswith(".state"):
            continue
        require(state == "RETAINED", "historical critical member was not fully retained")
        prefix = key[:-5]
        rel = rows[prefix + "path"]
        require(isinstance(rel, str) and "\\" not in rel and not Path(rel).is_absolute() and
                all(part not in ("", ".", "..") for part in rel.split("/")) and ":" not in rel,
                "invalid historical member path")
        require(rel not in expected, "duplicate historical member path")
        expected.add(rel)
        path = root / rel
        contained(path, root)
        require(stat.S_ISREG(path.stat().st_mode), "non-file historical member")
        require(type(rows[prefix + "bytes"]) is int and 0 <= rows[prefix + "bytes"] <= 64 * 1024**2 and
                path.stat().st_size == rows[prefix + "bytes"], "historical member size mismatch/bound")
        data = read_regular(path, root, rows[prefix + "bytes"])
        require(len(data) == rows[prefix + "bytes"] and sha(data) == rows[prefix + "sha256"], "historical member bytes/SHA mismatch")
        total += len(data)
    require(len(expected) - 1 == pins["members"] == rows.get("count.files") and
            total == pins["member_bytes"] == rows.get("count.bytes"), "historical member inventory mismatch")
    actual = set()
    directories = {parent.as_posix() for rel in expected for parent in Path(rel).parents if str(parent) != "."}
    pending = [root]
    while pending:
        directory = pending.pop()
        contained(directory, root)
        with os.scandir(directory) as entries:
            for entry in entries:
                path = Path(directory) / entry.name
                contained(path, root)
                rel = path.relative_to(root).as_posix()
                if path.is_dir():
                    require(rel in directories, "unexpected historical evidence directory")
                    pending.append(path)
                else:
                    require(rel in expected and rel not in actual, "unexpected historical evidence file")
                    actual.add(rel)
    require(actual == expected, "unexpected/missing downloaded evidence members")
    cli, runner = read_regular(root / CLI_LOG, root, 1024 * 1024), read_regular(root / RUNNER_LOG, root, 1024 * 1024)
    require(sha(cli) == pins["cli"] and sha(runner) == pins["runner"] and REFUSAL in cli and REFUSAL in runner,
            "pinned prior refusal logs mismatch")
    combined = b"compiler_cli_build.log\n" + cli + b"\ntest_runner_build.log\n" + runner
    require(sha(combined) == pins["combined"], "combined historical refusal SHA mismatch")
    return combined


def metadata_command(args):
    source_id(args.current_source)
    wire = {leaf: read_regular(Path(source).absolute(), Path(source).absolute().parent, 1024 * 1024)
            for leaf, source in (("run-api.json", args.run_json), ("artifacts-api.json", args.artifacts_json))}
    metadata(json.loads(wire["run-api.json"].decode("utf-8-sig")),
             json.loads(wire["artifacts-api.json"].decode("utf-8-sig")))
    directory = owner(args.workspace)
    directory.mkdir()  # Exclusive: do not reuse another attempt's evidence.
    values = {"schema": "msvc-single-unit-prior-metadata-v1", "current_source": args.current_source,
              "role": "historical-failed-evidence-not-producer-admission",
              "zip_integrity": "API-advertised ZIP digest pin; downloaded ZIP bytes not observed; exact received member closure verified separately"}
    values.update({"pin." + key: value for key, value in PINS.items()})
    for leaf, data in wire.items():
        with (directory / leaf).open("xb") as stream:
            stream.write(data)
        values["wire." + leaf + ".sha256"] = sha(data)
    write_sdn(directory / "metadata.sdn", values, directory)


def restore(args):
    directory = owner(args.workspace)
    contained(directory / "metadata.sdn", directory)
    row = read_sdn(directory / "metadata.sdn")
    source_id(args.current_source)
    require(row.get("schema") == "msvc-single-unit-prior-metadata-v1" and row.get("current_source") == args.current_source,
            "acquisition metadata/current source mismatch")
    require(all(row.get("pin." + key) == value for key, value in PINS.items()), "acquisition pin receipt changed")
    combined = verified_tree(directory / "download")
    path = directory / "normal-mir-refusals.log"
    contained(path.parent, directory)
    with path.open("xb") as stream:
        stream.write(combined)
    contained(path, directory)
    request = {"schema": "msvc-single-unit-request-v1", "current_source": args.current_source,
               "role": "monitored-diagnostic-only-not-admission", "prior_log": path.as_posix(),
               "prior_log_sha256": PINS["combined"], "metadata_sha256": sha((directory / "metadata.sdn").read_bytes())}
    write_sdn(directory / "request.sdn", request, directory)
    with Path(args.github_env).open("a", encoding="utf-8") as stream:
        # Transport only. No compiler/runtime or execution-mode selector escapes
        # into the parent bootstrap/Hello/planner environment.
        stream.write("MSVC_SINGLE_UNIT_REQUEST=" + (directory / "request.sdn").as_posix() + "\n")


def activation(request, workspace, current_source, compiler_sha, phase, platform):
    source_id(current_source)
    require(phase in ("stage2", "stage3") and platform == "x86_64-pc-windows-msvc", "diagnostic phase/platform mismatch")
    require(re.fullmatch(r"[0-9a-f]{64}", compiler_sha or "") is not None and compiler_sha != OLD_COMPILER,
            "historical/invalid compiler is not the changed-source parent")
    directory = owner(workspace)
    require(Path(request).absolute() == directory / "request.sdn", "diagnostic request is outside its owned boundary")
    contained(Path(request), directory)
    row = read_sdn(Path(request))
    require(row.get("schema") == "msvc-single-unit-request-v1" and row.get("current_source") == current_source and
            row.get("role") == "monitored-diagnostic-only-not-admission",
            "diagnostic request source mismatch")
    meta_path = directory / "metadata.sdn"
    contained(meta_path, directory)
    require(sha(meta_path.read_bytes()) == row.get("metadata_sha256"), "metadata receipt bytes changed")
    meta = read_sdn(meta_path)
    require(meta.get("schema") == "msvc-single-unit-prior-metadata-v1" and meta.get("current_source") == current_source and
            meta.get("role") == "historical-failed-evidence-not-producer-admission" and
            all(meta.get("pin." + key) == value for key, value in PINS.items()),
            "request historical pin binding changed")
    prior = directory / "normal-mir-refusals.log"
    require(row.get("prior_log") == prior.as_posix() and row.get("prior_log_sha256") == PINS["combined"], "prior refusal request changed")
    contained(prior, directory)
    require(sha(prior.read_bytes()) == PINS["combined"], "prior refusal bytes changed after acquisition")
    return {"BOOTSTRAP_PHASE_C_SINGLE_UNIT_DIAGNOSTIC": "1", "BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_LOG": prior.as_posix(),
            "BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_SHA256": PINS["combined"]}


def evidence(args):
    """Gate only the fixed small ordinary-file upload, including failed setup."""
    directory = owner(args.workspace)
    contained(directory, directory)
    relative = ("metadata.sdn", "request.sdn", "normal-mir-refusals.log", "run-api.json", "artifacts-api.json",
                "download/retention.sdn", "download/" + CLI_LOG, "download/" + RUNNER_LOG)
    missing = []
    for rel in relative:
        path = directory / rel
        if not ordinary_or_missing(path, directory):
            missing.append(rel)
            continue
        contained(path, directory)
        require(stat.S_ISREG(path.stat().st_mode), "non-file diagnostic evidence")
    write_sdn(directory / "evidence-check.sdn", {"schema": "msvc-single-unit-evidence-v1",
              "role": "diagnostic-not-admission", "status": "PARTIAL" if missing else "COMPLETE",
              "missing": missing}, directory)
    with Path(args.github_output).open("a", encoding="utf-8") as stream:
        stream.write("safe=true\n")


def selector_failure_capture():
    """Describe a bounded prefix of Bash's captured input, not producer stdout."""
    limit = 65536
    observed = sys.stdin.buffer.read(limit + 1)
    retained = observed[:limit]
    truncated = len(observed) > limit
    values = {
        "schema": "phase-c-selector-failure-capture-v1",
        "scope": "Bash post-command-substitution input; not raw producer stdout",
        "encoding": "hex",
        "retained_bytes": len(retained),
        "observed_at_least": len(observed),
        "total_known": not truncated,
        "total_bytes": "unknown" if truncated else len(observed),
        "truncated": truncated,
        "prefix_hex": retained.hex(),
    }
    frame = "".join(key + ": " + json.dumps(value) + "\n" for key, value in values.items())
    sys.stdout.buffer.write(frame.encode("utf-8"))
    sys.stdout.buffer.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    check = commands.add_parser("inputs")
    check.add_argument("--enabled", required=True)
    check.add_argument("--producer-only", required=True)
    check.add_argument("--jobs", required=True)
    final = commands.add_parser("evidence")
    final.add_argument("--workspace", required=True)
    final.add_argument("--github-output", required=True)
    commands.add_parser("capture-selector-failure")
    for name in ("metadata", "restore", "activate"):
        child = commands.add_parser(name)
        child.add_argument("--workspace", required=True)
        child.add_argument("--current-source", required=True)
        if name == "metadata":
            child.add_argument("--run-json", required=True)
            child.add_argument("--artifacts-json", required=True)
        elif name == "restore":
            child.add_argument("--github-env", required=True)
        else:
            for key in ("request", "source-root", "compiler", "compiler-sha", "phase", "platform"):
                child.add_argument("--" + key, required=True)
    args = parser.parse_args()
    try:
        if args.command == "inputs":
            inputs(args.enabled, args.producer_only, args.jobs)
        elif args.command == "metadata":
            metadata_command(args)
        elif args.command == "restore":
            restore(args)
        elif args.command == "evidence":
            evidence(args)
        elif args.command == "capture-selector-failure":
            selector_failure_capture()
        else:
            actual = subprocess.check_output(["git", "-C", args.source_root, "rev-parse", "HEAD"], text=True, timeout=30).strip()
            require(actual == args.current_source and sha(Path(args.compiler).read_bytes()) == args.compiler_sha,
                    "current source/parent compiler identity mismatch")
            lines = []
            for key, value in activation(args.request, args.workspace, actual, args.compiler_sha, args.phase, args.platform).items():
                require("\n" not in value and "\r" not in value, "invalid environment transport")
                lines.append(key + "=" + value + "\n")
            # Validate the complete frame before emitting any selector. Native
            # Windows text stdout otherwise translates LF into CRLF.
            sys.stdout.buffer.write("".join(lines).encode("utf-8"))
            sys.stdout.buffer.flush()
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print("single-unit diagnostic refusal: " + str(error), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
