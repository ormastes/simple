#!/usr/bin/env python3
"""Explicit diagnostic parent/cache intake; never compiler or cache-HIT admission."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

SPEC = importlib.util.spec_from_file_location("seed_intake", Path(__file__).with_name("admit-ladder-seed-continuation.py"))
owner = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(owner)
require, digest, record = owner.require, owner.digest, owner.record
SCHEMA = "ladder-diagnostic-parent-cache-v1"
FIELDS = {"schema", "platform", "threads", "source_revision", "src_tree", "config_blob", "rust_tree", "workspace", "workflow", "timeout_run", "timeout_job", "timeout_artifact", "timeout_artifact_name", "timeout_zip_sha256", "parent_run", "parent_job", "parent_artifact", "parent_artifact_name", "parent_zip_sha256", "parent_sha256", "provider_sha256", "cache_manifest_sha256", "cache_payload_sha256", "native_objects", "cache_scope", "sdk_package_sha256", "sdk_libunwind_sha256"}

def flat(path):
    fields = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"): continue
        key, separator, value = line.partition(": ")
        require(separator and re.fullmatch(r"[a-z][a-z0-9_]*", key) and key not in fields, "invalid/duplicate SDN field")
        fields[key] = json.loads(value)
    return fields

def plan_read(path):
    plan = flat(path)
    require(set(plan) == FIELDS and plan["schema"] == SCHEMA, "unsupported parent-cache plan fields/schema")
    require(plan["platform"] == "windows-x86_64" and plan["threads"] == 2, "unsupported parent-cache lane/resources")
    require(plan["workspace"] == "D:/a/simple/simple", "unreviewed original workspace")
    for key in ("source_revision", "src_tree", "config_blob", "rust_tree"):
        require(re.fullmatch(r"[0-9a-f]{40}", plan[key]) is not None, "invalid Git identity")
    for key in ("timeout_zip_sha256", "parent_zip_sha256", "parent_sha256", "provider_sha256", "cache_manifest_sha256", "cache_payload_sha256", "sdk_package_sha256", "sdk_libunwind_sha256"):
        require(re.fullmatch(r"[0-9a-f]{64}", plan[key]) is not None, "invalid pinned digest")
    for key in ("workflow", "timeout_run", "timeout_job", "timeout_artifact", "parent_run", "parent_job", "parent_artifact", "native_objects"):
        require(type(plan[key]) is int and plan[key] > 0, "invalid pinned count/identity")
    require(plan["native_objects"] == 539 and re.fullmatch(r"s[0-9a-f]{32}", plan["cache_scope"]), "unreviewed partial object cohort")
    return plan

def contained(root, path):
    root = root.resolve(strict=True)
    require(".." not in path.parts, "private destination traversal")
    value = path.resolve(strict=False)
    require(value != root and value.is_relative_to(root), "private destination escapes workspace")
    current = Path(os.path.abspath(path))
    while current != root:
        require(not current.is_symlink(), "symlink in private destination")
        current = current.parent
    return value

def git(workspace, *args):
    return owner.run(["git", *args], workspace)

def source_binding(workspace, path, plan, receipt):
    require(os.environ.get("SIMPLE_WINDOWS_ABI") == "gnu", "GNU parent-cache lane required")
    owner.check_ambient_runtime()
    require(workspace.as_posix() == plan["workspace"], "manifest-resolved workspace mismatch; no path rewriting")
    relative = path.relative_to(workspace).as_posix()
    require(git(workspace, "ls-files", "--error-unmatch", relative) == relative, "plan must be committed")
    require(not git(workspace, "status", "--porcelain", "--", relative, "config"), "plan/config must be clean")
    for item, key in (("src", "src_tree"), ("config/bootstrap.sdn", "config_blob"), ("src/compiler_rust", "rust_tree")):
        require(git(workspace, "rev-parse", "HEAD:" + item) == plan[key], "current source/config/Rust mismatch")
        require(git(workspace, "rev-parse", plan["source_revision"] + ":" + item) == plan[key], "origin source/config/Rust mismatch")
    require(not git(workspace, "diff", "--name-only", plan["source_revision"], "HEAD", "--", "src", "config", ":(glob)**/*.spl"), "unreviewed product/config/SPL delta")
    owner.materialized_source_binding(workspace, receipt, git(workspace, "rev-parse", "HEAD"), lambda *a: git(workspace, *a))

def verify_api(plan, prefix, run, job, artifact):
    require(run["id"] == plan[prefix + "_run"] and run["head_sha"] == plan["source_revision"] and run["workflow_id"] == plan["workflow"], "run provenance mismatch")
    require(job["id"] == plan[prefix + "_job"] and job["run_id"] == run["id"] and job["status"] == "completed", "job provenance mismatch")
    require(job["conclusion"] == ("cancelled" if prefix == "timeout" else "success"), "job outcome mismatch")
    require(artifact["id"] == plan[prefix + "_artifact"] and artifact["name"] == plan[prefix + "_artifact_name"] and not artifact["expired"] and artifact["workflow_run"]["id"] == run["id"] and artifact["workflow_run"]["head_sha"] == plan["source_revision"] and artifact["digest"] == "sha256:" + plan[prefix + "_zip_sha256"], "artifact provenance mismatch")

def api(endpoint, workspace):
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    require(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo), "repository identity missing")
    return json.loads(owner.run(["gh", "api", "repos/" + repo + "/" + endpoint], workspace))

def download(plan, prefix, evidence, workspace):
    run = api("actions/runs/" + str(plan[prefix + "_run"]), workspace)
    job = api("actions/jobs/" + str(plan[prefix + "_job"]), workspace)
    artifact = api("actions/artifacts/" + str(plan[prefix + "_artifact"]), workspace)
    verify_api(plan, prefix, run, job, artifact)
    if prefix == "timeout":
        annotations = api("check-runs/" + str(job["id"]) + "/annotations", workspace)
        require(any(x.get("message") == "The job has exceeded the maximum execution time of 5h40m0s" for x in annotations), "pinned timeout reason missing")
    archive = evidence / (prefix + ".zip")
    with archive.open("xb") as output:
        result = subprocess.run(["gh", "api", "repos/" + os.environ["GITHUB_REPOSITORY"] + "/actions/artifacts/" + str(artifact["id"]) + "/zip"], cwd=workspace, stdout=output, stderr=subprocess.PIPE, timeout=300)
    require(result.returncode == 0, "exact artifact download failed")
    extracted = evidence / prefix
    owner.extract_verified_zip(archive, extracted, "sha256:" + plan[prefix + "_zip_sha256"])
    record(evidence / (prefix + "-provenance.sdn"), {"run": run["id"], "job": job["id"], "artifact": artifact["id"], "zip_sha256": digest(archive)})
    return extracted

def reusable(relative):
    if any(x == ".native-build-leases" or x.startswith(("queue-", "mir-queue-")) for x in relative.parts): return False
    return not relative.name.endswith((".lock", ".claim", ".pick", ".done", ".mir-done", ".terminal", ".peak_kib")) and relative.name != ".last-use"

def inventory(cache):
    return [(p.relative_to(cache).as_posix(), p.stat().st_size, digest(p)) for p in sorted(cache.rglob("*")) if p.is_file() and reusable(p.relative_to(cache))]

def inventory_digest(rows):
    return hashlib.sha256("".join(json.dumps(x, separators=(",", ":")) + "\n" for x in rows).encode()).hexdigest()

def validate_cache(cache, plan):
    require(digest(cache / "build_cache.sdn") == plan["cache_manifest_sha256"], "module cache manifest mismatch")
    require((cache / "native_provider_identity.receipt").read_text().splitlines() == ["simple-native-provider-identity-v1", "backend=llvm", "provider=" + plan["provider_sha256"]], "retained native provider mismatch")
    objects = list((cache / plan["cache_scope"]).glob("*.o"))
    require(len(objects) == plan["native_objects"], "missing pinned native objects")
    require(sum(1 for _ in cache.rglob("*.o")) == len(objects), "unexpected native object scope")
    rows = inventory(cache)
    require(inventory_digest(rows) == plan["cache_payload_sha256"], "reusable payload bytes mismatch")
    # Existing native object authority, not a copied header validator.
    perl = shutil.which("perl")
    require(perl is not None, "strict native object owner requires Perl")
    library = Path(__file__).resolve().parent
    code = 'my $d=shift; opendir(my $h,$d) or die; for my $n (sort readdir($h)) { next unless $n =~ /\\.o$/; verify_native_object("$d/$n", "x86_64-pc-windows-gnu"); } closedir($h);'
    owner.run([perl, "-I" + library.as_posix(), "-MBootstrapNativeImage=verify_native_object", "-e", code, (cache / plan["cache_scope"]).as_posix()], library)
    manifest = (cache / "build_cache.sdn").read_text()
    outputs = [json.loads(x) for x in re.findall(r'outputs: \[("(?:[^"\\]|\\.)*")\]', manifest)]
    expected = {plan["workspace"] + "/build/ladder/cache/phase2/" + p.relative_to(cache).as_posix() for p in objects}
    actual = {x.replace("\\", "/") for x in outputs}
    require(actual == expected, "manifest output paths do not resolve to exact pinned native objects")
    return rows

def provider_binding(path, expected):
    require(path.is_file() and not path.is_symlink(), "fresh provider proof missing")
    require(path.read_text().splitlines() == ["simple-native-provider-identity-v1", "backend=llvm", "provider=" + expected], "fresh native provider mismatch; refuse cold activation")

def retain_probe(args):
    context = flat(args.context)
    workspace = Path(context["workspace"]).resolve(strict=True)
    evidence = contained(workspace, Path(context["evidence"]))
    require(args.context.resolve() == evidence / "context.sdn", "context path mismatch")
    plan_path = Path(context["plan"])
    require(digest(plan_path) == context["plan_sha256"], "prepared plan changed")
    plan = plan_read(plan_path)
    require(digest(args.compiler) == plan["parent_sha256"], "probe parent changed")
    source = contained(workspace, args.source)
    source_root = workspace / "build/bootstrap/compiler-probes"
    require(source.name == "hello.spl" and source.parent.parent == source_root and re.fullmatch(r"probe\.[A-Za-z0-9_-]+", source.parent.name), "probe source is not the owned mktemp fixture")
    expected_source = b'fn main():\n    print "bootstrap-compiler-probe"\n'
    require(source.read_bytes() == expected_source, "probe source changed")
    probe = contained(workspace, args.probe)
    require(probe.is_dir() and probe.parent == evidence / "resolver" and re.fullmatch(r"probe\.[A-Za-z0-9_-]+", probe.name), "invalid private probe directory")
    require((probe / "build-exit-status").read_text().strip() == "0" and (probe / "run-exit-status").read_text().strip() == "0", "probe execution failed")
    require((probe / "run.log").read_bytes() in (b"bootstrap-compiler-probe\n", b"bootstrap-compiler-probe\r\n") and (probe / "run.stderr").stat().st_size == 0, "probe output mismatch")
    spelling = (probe / "source-path").read_text().strip()
    match = re.match(r"^/([A-Za-z])/(.*)$", spelling)
    if match: spelling = match[1].upper() + ":/" + match[2]
    require(Path(spelling).resolve() == source, "probe/source binding mismatch")
    files = list(probe.iterdir())
    require(len(files) <= 64 and all(p.is_file() and not p.is_symlink() and p.suffix.lower() != ".spl" and p.name not in ("hello-source.txt", "source-retention.sdn") for p in files), "unexpected probe entries")
    require(sum(p.stat().st_size for p in files) <= 67108864, "probe retention bound exceeded")
    retained = evidence / "provider-qualification"
    require(not retained.exists(), "probe evidence already exists")
    retained.mkdir()
    saved = retained / "hello-source.txt"
    saved.write_bytes(expected_source)
    for path in files: shutil.copy2(path, retained / path.name)
    require(digest(saved) == digest(source) and all(digest(path) == digest(retained / path.name) for path in files), "probe retention changed bytes")
    # Only this exact, hash-checked fixture is removed. Never recursively
    # delete a source root or exempt build/ from the existing SPL guard.
    source.unlink()
    source.parent.rmdir()
    record(retained / "source-retention.sdn", {"source_sha256": digest(saved), "original_source": str(source), "source_removed": True, "parent_sha256": plan["parent_sha256"], "execution_owner": "existing resolver; shell exit status", "raw_probe_files": [p.name for p in files]})

def prepare(args):
    workspace = args.workspace.resolve(strict=True)
    path = args.plan.resolve(strict=True)
    plan = plan_read(path)
    evidence = contained(workspace, args.evidence)
    require(not evidence.exists(), "private intake evidence already exists")
    evidence.mkdir(parents=True)
    source_binding(workspace, path, plan, args.materialization_receipt)
    sdk = owner.inspect_windows_sdk(plan, lambda *a: git(workspace, *a), os.environ.get("SIMPLE_MINGW_ROOT", ""))
    record(evidence / "sdk-dependency.sdn", sdk)
    original = download(plan, "timeout", evidence, workspace)
    parent = download(plan, "parent", evidence, workspace) / "windows-x86_64-p1"
    require((parent / "PHASE").read_text().strip() == "1" and digest(parent / "simple.exe") == plan["parent_sha256"], "approved parent identity mismatch")
    owner.verify_windows_image(parent / "simple.exe")
    cache = original / "cache/phase2"
    rows = validate_cache(cache, plan)
    in_root = contained(workspace, args.in_dir)
    require(not any(in_root.glob("windows-x86_64-p*/PHASE")), "preexisting handoff requires separate admission")
    require(not (workspace / "build/bootstrap/stage1").exists(), "parent stage must start empty")
    destination = contained(workspace, in_root / "windows-x86_64-p1")
    require(not destination.exists(), "parent stage already exists")
    destination.mkdir(parents=True)
    shutil.copy2(parent / "simple.exe", destination / "simple.exe")
    (destination / "PHASE").write_text("1\n")
    provider_cache = evidence / "provider-probe"
    require(not provider_cache.exists(), "provider probe must start empty")
    record(evidence / "context.sdn", {"schema": SCHEMA, "plan": str(path), "plan_sha256": digest(path), "workspace": str(workspace), "source_alias_receipt": str(args.materialization_receipt.resolve()), "cache": str(cache), "evidence": str(evidence), "provider_cache": str(provider_cache), "status": "DIAGNOSTIC_UNADMITTED", "native_objects_preserved": len([x for x in rows if x[0].endswith(".o")]), "cache_hits": "NOT_OBSERVED"})

def activate(args):
    context = flat(args.context)
    path = Path(context["plan"])
    require(digest(path) == context["plan_sha256"], "prepared plan changed")
    plan = plan_read(path)
    workspace = Path(context["workspace"])
    evidence = contained(workspace, Path(context["evidence"]))
    require(args.context.resolve() == evidence / "context.sdn", "context path mismatch")
    require(Path(context["cache"]) == evidence / "timeout/cache/phase2" and Path(context["provider_cache"]) == evidence / "provider-probe", "prepared private paths changed")
    source_binding(workspace, path, plan, Path(context["source_alias_receipt"]))
    require(args.compiler.resolve() == workspace / "build/bootstrap/stage1/simple.exe", "selected parent path mismatch")
    require(digest(args.compiler) == plan["parent_sha256"], "selected parent differs from approved compiler")
    provider_binding(Path(context["provider_cache"]) / "native_provider_identity.receipt", plan["provider_sha256"])
    owner.inspect_windows_sdk(plan, lambda *a: git(workspace, *a), os.environ.get("SIMPLE_MINGW_ROOT", ""))
    cache = Path(context["cache"])
    rows = validate_cache(cache, plan)
    destination = contained(workspace, workspace / "build/ladder/cache/phase2")
    require(not destination.exists(), "active phase2 cache must not preexist")
    for relative, size, sha in rows:
        source, target = cache / relative, destination / relative
        require(source.stat().st_size == size and digest(source) == sha, "quarantined cache changed")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
        require(digest(target) == sha, "private cache copy mismatch")
    record(Path(context["evidence"]) / "activation.sdn", {"status": "DIAGNOSTIC_UNADMITTED", "parent_sha256": plan["parent_sha256"], "provider_sha256": plan["provider_sha256"], "cache_path": str(destination), "payload_sha256": inventory_digest(rows), "native_objects_restored": plan["native_objects"], "old_control_state": "quarantined; never imported as child PASS", "cache_hits": "NOT_OBSERVED", "reuse_policy": "canonical module owner HIT/MISS; zero/unknown HIT is not reuse success"})
    print("parent-cache ACTIVATED " + plan["cache_payload_sha256"], flush=True)

def check_controller(args):
    context = flat(args.context)
    plan_path = Path(context["plan"])
    require(digest(plan_path) == context["plan_sha256"], "prepared plan changed")
    plan = plan_read(plan_path)
    evidence = Path(context["evidence"])
    fields = {}
    for line in (evidence / "controller.env").read_text().splitlines():
        key, separator, value = line.partition("=")
        require(separator and key not in fields, "malformed controller receipt")
        fields[key] = value
    require(fields.get("schema") == "simple-bounded-process-log-v1" and fields.get("process_group") == "windows-job" and fields.get("timeout_seconds") == "18000" and fields.get("max_bytes") == "67108864" and fields.get("log_leaf") == "controller.log", "unexpected bounded controller contract")
    log = evidence / "controller.log"
    require(digest(args.helper) == args.helper_sha256 == fields.get("helper_sha256"), "bounded owner changed")
    require(digest(log) == fields.get("log_sha256") and str(log.stat().st_size) == fields.get("bytes_captured"), "controller output changed")
    # A positive observed owner counter after activation proves some reuse;
    # counters are not added together or promoted to a whole-project count.
    body = log.read_text(errors="replace")
    marker = "parent-cache ACTIVATED " + plan["cache_payload_sha256"]
    tail = body.split(marker, 1)[1] if marker in body else ""
    counters = [(int(a), int(b)) for a, b in re.findall(r"(?m)^Cache: reused ([0-9]+) modules; rebuilt ([0-9]+)\.", tail)]
    record(evidence / "controller-assessment.sdn", {"status": "DIAGNOSTIC_UNADMITTED", "collector_exit": args.collector_exit, "controller_status": fields.get("status", "UNKNOWN"), "native_exit_status": fields.get("native_exit_status", "UNKNOWN"), "cleanup_status": fields.get("cleanup_status", "UNKNOWN"), "observed_owner_hit_miss_counters": counters, "positive_hit_observed_after_activation": any(a > 0 for a, _ in counters), "whole_project_hit_count": "NOT_INFERRED"})
    require(args.collector_exit == 0 and fields.get("status") == "complete" and fields.get("native_exit_status") == "0" and fields.get("cleanup_status") == "not-needed" and fields.get("root_exit_policy") == "wait-job", "bounded controller failed, timed out, or cleanup incomplete")
    require(counters and any(a > 0 for a, _ in counters), "cache reuse UNPROVEN: zero or unobserved owner HIT; no handoff")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("prepare", "activate", "check-controller", "retain-probe"))
    parser.add_argument("--workspace", type=Path)
    parser.add_argument("--plan", type=Path)
    parser.add_argument("--in-dir", type=Path)
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--materialization-receipt", type=Path)
    parser.add_argument("--context", type=Path)
    parser.add_argument("--compiler", type=Path)
    parser.add_argument("--collector-exit", type=int)
    parser.add_argument("--helper", type=Path)
    parser.add_argument("--helper-sha256")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--probe", type=Path)
    args = parser.parse_args()
    if args.operation == "prepare": prepare(args)
    elif args.operation == "activate": activate(args)
    elif args.operation == "check-controller": check_controller(args)
    else: retain_probe(args)

if __name__ == "__main__":
    try: main()
    except Exception as error:
        print("parent-cache intake REFUSED: " + str(error), file=__import__("sys").stderr)
        raise SystemExit(1)
