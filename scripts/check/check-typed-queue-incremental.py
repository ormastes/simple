#!/usr/bin/env python3
"""Run focused or incremental native queue evidence tasks in BuildRunner."""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile


SCRIPT = Path("scripts/check/check-typed-queue-incremental.py")
FIXTURE = Path("test/fixtures/unit_native/typed_queue.spl")
CLI = Path("compiler.exe" if os.name == "nt" else "compiler")
BUNDLE = "queue-evidence.zip"
CALL = "    configure_queue(7_qid, 64_qdepth)"
IMPORTED = "imported-api"
PROVIDER = "queue_api.spl"
PHASES = ("cold", "warm", "edited", "restored")


FOCUS = {
    "focused-local": ("suffix", "swapped", "raw", "constructors", "swapped_constructors"),
    "focused-api": ("nvme_queue_config_valid", "nvme_queue_config_swapped", "nvme_queue_config_raw",
                    "queue_exports_valid", "queue_exports_swapped", "queue_exports_raw",
                    "sibling_qid", "sibling_qdepth"),
}
GUARD = SCRIPT.with_name("check-typed-queue.shs")
FW = Path("examples/09_embedded/simpleos_nvme_fw/fw")
API_INPUTS = [FIXTURE.with_name(name + ".spl") for name in ("queue_client", "queue_exports")]
API_INPUTS += [FW / (name + ".spl") for name in ("nvme_queue_config", "nvme_admin", "nvme_admin_types",
                                                "nvme_types", "nvme_payload", "hil_queue")]


def positive(name):
    return name in ("suffix", "constructors") or name.endswith("_valid")


def focused_files(case):
    files = ["status.log", "work.path"]
    for name in FOCUS[case]:
        files.extend(name + ext for ext in (".spl", ".check.log", ".compile.log"))
        if positive(name):
            files.extend(name + ext for ext in (".exe", ".entered", ".run.log", ".stderr"))
    return files


def focused_status(case):
    lines = []
    for name in FOCUS[case]:
        code = 0 if positive(name) else 1
        lines.extend(f"{name} {stage} exit={code}" for stage in ("check", "compile"))
        if not code:
            lines.append(f"{name} run exit=0")
    return "\n".join(lines) + "\n"


def focused_runtime(root, selected, digest):
    # The admitted hosted receipt remains separate from the source-built
    # core-c-bootstrap link. Never supply native-all as an alternate archive.
    receipt = root / "hosted-runtime.env"
    require(receipt.is_file() and not receipt.is_symlink(), "missing frozen hosted runtime receipt")
    fields = {}
    for line in receipt.read_text(encoding="utf-8").splitlines():
        key, sep, value = line.partition("=")
        if key in ("schema", "status", "relative_path", "sha256"):
            require(sep and key not in fields, "malformed hosted runtime receipt")
            fields[key] = value
    rel = fields.get("relative_path", "")
    require(fields.get("schema") == "simple-bootstrap-hosted-runtime-authority-v1"
            and fields.get("status") == "frozen"
            and re.fullmatch(r"deps/libspl_hosted_runtime[A-Za-z0-9_.-]*\.rlib", rel),
            "invalid hosted runtime authority")
    lib = root / rel
    require(not lib.parent.is_symlink() and not lib.is_symlink() and lib.is_file()
            and list(lib.parent.glob("libspl_hosted_runtime*.rlib")) == [lib]
            and digest(lib) == fields.get("sha256"), "hosted runtime library mismatch")
    runtime = {name: sha for name, sha in selected.items()
               if Path(name).name.lower() not in ("libsimple_native_all.a", "simple_native_all.lib")}
    require(runtime.get("hosted-runtime.env") == digest(receipt), "runtime receipt changed")
    runtime[rel] = fields["sha256"]
    return runtime


def focused_context(root, name, base_env, base_command):
    # Give every case an empty native cache (including warm-artifact-v2)
    # and a private machine cache for the file-worker receipts.
    cache = root / ".builder-cache/native" / name
    cache.mkdir(parents=True)
    env = dict(base_env, SIMPLE_NATIVE_BUILD_CACHE_DIR=str(cache),
               SIMPLE_CACHE=str(cache / "machine"), SIMPLE_USER_STORAGE_ROOT=str(cache / "user"),
               SIMPLE_FRONTEND_CACHE_DIR=str(cache / "frontend"), SIMPLE_HIR_CACHE_DIR=str(cache / "hir"))
    command = base_command.copy()
    command[command.index("--cache-dir") + 1] = cache
    return env, command


def focused_worker(case, root, compiler, base_env, base_command):
    # All case sources, including the selected provider closure, were hashed
    # by the manifest writer before this worker was started.
    def invoke(name, stage, argv):
        with open(f"{name}.{stage}.log", "xb") as output:
            if stage == "run":
                with open(name + ".stderr", "xb") as error:
                    code = subprocess.run(argv, env=env, stdout=output, stderr=error).returncode
            else:
                code = subprocess.run(argv, env=env, stdout=output, stderr=subprocess.STDOUT).returncode
        with open("status.log", "a", encoding="utf-8", newline="\n") as status:
            print(name, stage, f"exit={code}", file=status)
        require(code == (0 if positive(name) else 1), f"{name} {stage} exit={code}")

    def absent(exe, marker):
        require(not os.path.lexists(exe) and not os.path.lexists(marker), f"unexpected {exe} or {marker}")

    for name in FOCUS[case]:
        env, command = focused_context(root, name, base_env, base_command)
        source = Path("queue") / name / (name + ".spl")
        exe, marker = root / (name + ".exe"), root / (name + ".entered")
        before = source.read_bytes()
        absent(exe, marker)
        invoke(name, "check", [compiler, "check", source.as_posix()])
        absent(exe, marker)
        invoke(name, "compile", [*command, "--source", root / source.parent, "--source", root / "src/lib",
                           "--entry", root / source, "--output", exe])
        if positive(name):
            require(exe.is_file() and not exe.is_symlink() and not os.path.lexists(marker),
                    f"{name}: invalid executable or premature entry")
            invoke(name, "run", [exe])
        else:
            absent(exe, marker)
        require(source.read_bytes() == before, f"{name}: input changed")
        Path(source.name).write_bytes(before)
    Path("work.path").write_text(root.as_posix(), encoding="utf-8")
    with zipfile.ZipFile(BUNDLE, "x", compression=zipfile.ZIP_DEFLATED) as bundle:
        for name in focused_files(case):
            path = Path(name)
            require(path.is_file() and not path.is_symlink(), f"invalid evidence: {name}")
            bundle.write(path, name)


def focused_guard(stage, case, *args):
    subprocess.run(["sh", GUARD.as_posix(), *args, *(["--api"] if case == "focused-api" else [])],
                   cwd=stage, check=True)


def verify_focused(bundle, case, stage, out):
    expected = focused_files(case)
    with zipfile.ZipFile(bundle) as archive:
        require(sorted(archive.namelist()) == sorted(expected), "unexpected focused queue evidence")
        for name in expected:
            with archive.open(name) as src, (out / name).open("xb") as dest:
                shutil.copyfileobj(src, dest)
    require((out / "status.log").read_bytes() == focused_status(case).encode(), "incorrect focused statuses")
    work = Path((out / "work.path").read_text(encoding="utf-8"))
    require(work.is_absolute() and ".." not in work.parts, "invalid attempt path")
    for name in FOCUS[case]:
        log = (out / (name + ".compile.log")).read_text(encoding="utf-8")
        require("exact final artifact restored" not in log
                and re.search(r"^\[file-worker\] workers=[1-9][0-9]* hir_ledger=", log, re.M),
                f"{name}: missing file worker")
        if positive(name):
            require("[file-worker] aggregate failure" not in log, f"{name}: contradictory link verdict")
            receipt(log, work / "queue" / name / (name + ".spl"), False, folder="queue/" + name)
            require((out / (name + ".exe")).stat().st_size > 0
                    and (out / (name + ".entered")).read_bytes() == b"entered"
                    and (out / (name + ".run.log")).read_text(encoding="utf-8").splitlines() == ["queue 7 64"],
                    f"{name}: invalid positive control")
        else:
            require("[file-workers]" not in log and "[file-worker] aggregate failure " in log
                    and "; link blocked" in log, f"{name}: expected blocked native link")
    focused_guard(stage, case, "--audit", out.as_posix())


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def revisions(original):
    lines = original.splitlines()
    require(lines.count(CALL) == 1 and original.count("typed_queue.entered") == 1,
            "queue fixture changed")
    edited = original
    for name, old, new in (("QueueId", "qid", "qdepth"), ("QueueDepth", "qdepth", "qid")):
        declaration = f"pub unit {name}: i64 as "
        require(lines.count(declaration + old) == 1, f"missing {name} suffix declaration")
        edited = edited.replace(declaration + old, declaration + new)
    location = f"{lines.index(CALL) + 1}:{CALL.index('(') + 2}"
    return edited, location


def workload(fixture, case):
    edited, location = revisions(fixture)
    if case == "local":
        return fixture, edited, location, None
    require(case == IMPORTED, "unknown queue case")
    provider, main, body = fixture.partition("fn main():\n")
    signature = "pub fn configure_queue(id: QueueId, depth: QueueDepth):"
    require(body.rstrip() == CALL and provider.count(signature) == 1, "queue API fixture changed")
    edited = provider.replace(signature, signature.replace("id: QueueId", "id: QueueDepth"))
    call = CALL.replace("7_qid, 64_qdepth", "QueueId(value: 7), QueueDepth(value: 64)")
    importer = "use queue_api.{QueueId, QueueDepth, configure_queue}\n\n" + main + call + "\n"
    location = f"{importer.splitlines().index(call) + 1}:{call.index('(') + 2}"
    return provider, edited, location, importer


def receipt(log, source, warm, minimum=1, folder="queue"):
    summaries = re.findall(r"^\[file-workers\] (\d+) reused / (\d+) rebuilt / link=(reused|relinked)$",
                           log, re.M)
    require(len(summaries) == 1, "expected one file-worker summary")
    hits, rebuilt, link = summaries[0]
    if warm:
        require(int(hits) >= minimum and rebuilt == "0" and link == "reused", "expected a warm restore")
    else:
        require(hits == "0" and int(rebuilt) >= minimum and link == "relinked", "expected a cold build")
    units = re.findall(r"^\[file-worker-unit-reuse\] unit=(.+) action=(\w+) cache_key=([0-9a-f]{64})$",
                       log, re.M)
    # SCV materializes the selected identity below the attempt-owned snapshot.
    # A basename or arbitrary trailing path cannot identify this job's unit.
    root = re.escape(source.parents[len(Path(folder).parts)].as_posix())
    snapshot = re.compile(root + r"/build/scv/snapshots/"
                          r"scv-revision-v[12]-[0-9a-f]{64}/" + re.escape(folder + "/" + source.name))
    rows = [(action, path, key) for path, action, key in units if snapshot.fullmatch(path)]
    require(len(rows) == 1 and rows[0][0] == ("reused" if warm else "recompiled"),
            "expected queue source receipt")
    return rows[0][1:]


def identities(log, source, warm, case):
    if case != IMPORTED:
        return receipt(log, source, warm)
    client = receipt(log, source, warm, 2)
    provider = receipt(log, source.with_name(PROVIDER), warm, 2)
    require(Path(client[0]).parent == Path(provider[0]).parent, "different queue snapshots")
    return client, provider


def check_diagnostic(log, location, case="local"):
    mismatch = "expected QueueDepth, found QueueId" if case == IMPORTED else "expected QueueId, found QueueDepth"
    error = (r"^(?:\[file-worker\] first-error owner=\S+ )?(?:error: |\[ERROR\] \[compile\] )?"
             r"\[typecheck\] (?:[^ \n]*[./\\])?typed_queue(?:\.spl)?: " + re.escape(location)
             + r": type mismatch: " + mismatch + r"(?:\|\|\|.*)?$")
    require(re.search(error, log, re.M) and "[file-workers]" not in log,
            "expected the first argument mismatch with no successful link verdict")


def check_rejection(status, log, location, exe, marker, case="local"):
    require(status == 1 and not os.path.lexists(exe) and not os.path.lexists(marker),
            "edited queue must exit 1 without an executable or function entry")
    check_diagnostic(log, location, case)


def isolate_artifact_cache(root):
    # A final-artifact hit skips the per-unit worker receipts under test.
    cache = root / ".builder-cache/native/warm-artifact-v2"
    target = root / "cold-warm-artifact-v2"
    require(cache.resolve() == cache and not cache.is_symlink() and not os.path.lexists(target),
            "unexpected final-artifact cache location")
    if cache.exists():
        require(cache.is_dir(), "invalid final-artifact cache")
        cache.rename(target)


def run_worker(case="local"):
    root = Path.cwd().resolve()
    native = root / ".builder-cache/native"
    require(Path(os.environ["SIMPLE_NATIVE_BUILD_CACHE_DIR"]).resolve() == native,
            "expected the private BuildRunner native cache")
    compiler = root / CLI
    compiler.chmod(compiler.stat().st_mode | 0o100)
    env = dict(os.environ, SIMPLE_BINARY=str(compiler), SIMPLE_BIN=str(compiler),
               SIMPLE_LIB=str(root / "src"), SIMPLE_TYPECHECK_PROFILE="critical",
               SIMPLE_NO_STUB_FALLBACK="1", SIMPLE_NO_BOOTSTRAP_DELEGATE="1",
               SIMPLE_USER_STORAGE_ROOT=str(root / ".builder-cache/user"), SIMPLE_FILE_WORKERS="1",
               SIMPLE_CACHE=str(root / ".builder-cache/machine"), SIMPLE_SCV_MODE="native")
    command = [compiler, "native-build", "--refresh-source-authority",
               "--backend", "llvm", "--threads", "1",
               "--runtime-bundle", "core-c-bootstrap", "--runtime-path", root / "runtime",
               "--cache-dir", native, "--entry-closure", "--mode", "one-binary"]
    if case in FOCUS:
        env.update(SIMPLE_DIRECT_FAST_PATH="0", SIMPLE_BOOTSTRAP_WHOLE_PROGRAM="0",
                   SIMPLE_NATIVE_BUILD_RUST="0", SIMPLE_NATIVE_RUNTIME_BUNDLE="core-c-bootstrap")
        for key in ("SIMPLE_HIR_SHARDING", "SIMPLE_MIR_SHARDING", "SIMPLE_NATIVE_BUILD_WORKER",
                    "SIMPLE_ALLOW_PHASED_DEBUG_BUILD", "SIMPLE_LINK_OBJECTS", "SIMPLE_MIR_SHARD_LINK",
                    "SIMPLE_PARSE_SHARD", "SIMPLE_MIR_SHARD", "SIMPLE_HIR_SHARD"):
            env.pop(key, None)
        return focused_worker(case, root, compiler, env, command)
    source = root / "queue/typed_queue.spl"
    source.parent.mkdir()
    exe = root / "queue.exe"
    marker = root / "typed_queue.entered"
    original, edited, location, importer = workload(FIXTURE.read_text(encoding="utf-8"), case)
    mutable = source
    entries = {}
    if importer is not None:
        source.write_bytes(importer.encode())
        mutable = source.with_name(PROVIDER)
    command.extend(["--source", source.parent, "--source", root / "src/lib",
                    "--entry", source, "--output", exe])

    def invoke(name, argv):
        log = root / (name + ".log")
        with log.open("xb") as stream:
            code = subprocess.run(argv, env=env, stdout=stream, stderr=subprocess.STDOUT).returncode
        with (root / "status.log").open("a", encoding="utf-8") as stream:
            print(name, code, file=stream)
        return code, log.read_text(encoding="utf-8", errors="replace")

    identity = None
    for phase in PHASES:
        if phase != "warm":
            mutable.write_bytes((edited if phase == "edited" else original).encode())
        require(not os.path.lexists(exe) and not os.path.lexists(marker), "stale queue evidence")
        code, log = invoke(phase, command)
        if importer is not None:
            entries[phase] = source.read_bytes()
            require(entries[phase] == importer.encode(), "importer changed during build")
        if phase == "edited":
            check_rejection(code, log, location, exe, marker, case)
            continue
        require(code == 0 and exe.is_file() and not exe.is_symlink() and not os.path.lexists(marker),
                f"{phase} must build without entering configure_queue")
        if phase == "cold":
            identity = identities(log, source, False, case)
            isolate_artifact_cache(root)
        if phase == "warm":
            require(identities(log, source, True, case) == identity, "queue unit identity changed without an edit")
        code, stdout = invoke(phase + "-run", [exe])
        require(code == 0 and stdout.splitlines() == ["queue 7 64"] and marker.read_bytes() == b"entered",
                f"{phase} output or entry marker failed")
        exe.rename(root / (phase + ".exe"))
        marker.rename(root / (phase + ".entered"))
    with zipfile.ZipFile(BUNDLE, "x", compression=zipfile.ZIP_DEFLATED) as bundle:
        for path in sorted([*root.glob("*.log"), *root.glob("*.entered")]):
            bundle.write(path, path.name)
        bundle.writestr("original.spl", original)
        bundle.writestr("edited.spl", edited)
        bundle.writestr("source.path", source.as_posix())
        for phase, content in entries.items():
            bundle.writestr(phase + ".entry.spl", content)


def verify_bundle(bundle, fixture, case="local"):
    original, edited, location, importer = workload(fixture, case)
    positives = ("cold", "warm", "restored")
    expected = ["source.path", "original.spl", "edited.spl", "status.log", "edited.log"]
    if importer is not None:
        expected += [phase + ".entry.spl" for phase in PHASES]
    expected += [p + suffix for p in positives for suffix in (".log", "-run.log", ".entered")]
    with zipfile.ZipFile(bundle) as archive:
        require(sorted(archive.namelist()) == sorted(expected), "unexpected queue evidence inventory")

        def read(name):
            return archive.read(name).decode().replace("\r\n", "\n")

        require(read("status.log").splitlines() == [
            "cold 0", "cold-run 0", "warm 0", "warm-run 0", "edited 1", "restored 0", "restored-run 0"
        ], "missing queue revision or unexpected exit")
        require(read("original.spl") == original and read("edited.spl") == edited, "wrong source revisions")
        if importer is not None:
            require(all(archive.read(phase + ".entry.spl") == importer.encode() for phase in PHASES),
                    "published importer changed")
        source = Path(read("source.path"))
        require(source.is_absolute() and source.parts[-2:] == ("queue", "typed_queue.spl"),
                "unexpected queue source identity")
        require(identities(read("cold.log"), source, False, case) == identities(read("warm.log"), source, True, case),
                "published unit identity changed")
        check_diagnostic(read("edited.log"), location, case)
        for name in positives:
            require(read(name + ".log").strip() and read(name + "-run.log").splitlines() == ["queue 7 64"]
                    and read(name + ".entered") == "entered", "missing positive control")


def helper(name, directory=Path("scripts/bootstrap")):
    spec = importlib.util.spec_from_file_location(name, directory / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def managed(args):
    # Match the hosted Hello lane's runtime closure and private manager roots.
    hello = helper("hello-sanity-buildrunner")
    matrix = helper("hello-sanity-matrix")
    producer = Path(sys.executable).resolve()
    inputs = {"compiler": args.compiler, "runner": args.runner, "manifest_writer": args.writer,
              "template": args.template, "python": producer, "script": SCRIPT, "fixture": FIXTURE}
    focused = args.case in FOCUS
    if focused:
        require(args.results_root and args.results_root.is_dir() and not args.results_root.is_symlink(),
                "expected existing focused results root")
        require(args.source_commit and args.compiler_sha256, "missing admitted source or compiler identity")
        inputs["guard"] = GUARD
        inputs["git_input_verifier"] = SCRIPT.with_name("git_input_verifier.py")
    hashes = {name + "_sha256": hello.matrix_digest(path) for name, path in inputs.items()}
    if focused:
        require(hashes["compiler_sha256"] == args.compiler_sha256, "wrong admitted compiler")
    runtime = matrix.runtime_identity(args.runtime)
    require(runtime, "hosted runtime inputs missing")
    if focused:
        runtime = focused_runtime(args.runtime, runtime, hello.matrix_digest)
    Path("build").mkdir(exist_ok=True)
    lane = Path(tempfile.mkdtemp(prefix="queue-incremental.", dir="build")).resolve()
    print(f"Queue evidence at {lane}", flush=True)
    stage, state, output = lane / "source", lane / "state", lane / "published"
    hello.prepare_private_roots(stage, state, output)

    def stage_file(src, relative):
        dest = stage / relative
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(src, dest)

    require(Path("src/lib/io_runtime.spl").is_file(), "missing standard library")
    for path in (SCRIPT, FIXTURE, *hello.RUNTIME_EXTERNAL_HEADERS, *Path("src/lib").rglob("*.spl")):
        stage_file(path, path)
    shutil.copytree("src/runtime", stage / "src/runtime")
    if focused:
        for path in [GUARD, inputs["git_input_verifier"], *(API_INPUTS if args.case == "focused-api" else [])]:
            stage_file(path, path)
        verifier = helper("git_input_verifier", SCRIPT.parent)
        git_path = shutil.which("git")
        require(git_path, "Git is required for focused source verification")
        git = Path(git_path).resolve(strict=True)
        inventory = [p.relative_to(stage).as_posix() for p in stage.rglob("*") if p.is_file()]
        verifier.verify_git_inputs(Path.cwd(), args.source_commit, stage, inventory,
                                   git, hello.matrix_digest(git), require_head=True)
        focused_guard(stage, args.case, "--prepare")
    stage_file(args.compiler, CLI)
    for name, relative in (("compiler", CLI), ("script", SCRIPT), ("fixture", FIXTURE)):
        require(hello.matrix_digest(stage / relative) == hashes[name + "_sha256"],
                f"{name} changed during staging")
    for path, digest in runtime.items():
        stage_file(args.runtime / path, Path("runtime") / path)
        require(hello.matrix_digest(stage / "runtime" / path) == digest, "runtime changed during staging")
    paths = sorted((p.relative_to(stage).as_posix() for p in stage.rglob("*") if p.is_file()), key=str.lower)
    require(len({p.lower() for p in paths}) == len(paths), "ambiguous staged path")
    (stage / "inputs.txt").write_text("".join(p + "\n" for p in paths), encoding="utf-8", newline="\n")
    (stage / "links.txt").write_bytes(b"")
    manifest = lane / "job.sdn"
    worker_args = ["--case", args.case] if args.case != "local" else []
    subprocess.run([args.writer, "--job-from-inventory", args.template, producer,
                    stage, "queue", "incremental", BUNDLE, "inputs.txt",
                    "--memory-limit-bytes", str(args.memory_bytes), "--links-inventory", "links.txt",
                    "--work-timeout-ms", "3600000", "--manifest", manifest, "--", SCRIPT, "--worker", *worker_args],
                   check=True)
    inputs["manifest"] = manifest
    hashes["manifest_sha256"] = hello.matrix_digest(manifest)
    options = ["--manifest", manifest, "--state", state, "--source-root", stage, "--output-root", output]
    subprocess.run([args.runner, "run", *options], check=True)
    result = subprocess.run([args.runner, "verify", *options], check=True, stdout=subprocess.PIPE)
    require(b"builder: verified tasks=1" in result.stdout.splitlines(), "manager has not verified the queue job")
    record = (state / "receipts/queue.sdn").read_text(encoding="utf-8").splitlines()
    require(len(record) == 13 and record[:2] == ["SIMPLE-BUILD-RESULT-1", "queue"]
            and record[5:7] == ["OK", "0"] and record[10:] == ["1", BUNDLE, hello.matrix_digest(output / BUNDLE)],
            "published evidence does not match the queue job receipt")
    if focused:
        lane = Path(tempfile.mkdtemp(prefix="typed-queue.", dir=args.results_root)).resolve()
        verify_focused(output / BUNDLE, args.case, stage, lane)
        for src in (manifest, state / "receipts/queue.sdn", output / BUNDLE):
            shutil.copyfile(src, lane / src.name)
    else:
        verify_bundle(output / BUNDLE, FIXTURE.read_text(encoding="utf-8"), args.case)
    for name, path in inputs.items():
        require(hello.matrix_digest(path) == hashes[name + "_sha256"], f"{name} changed during execution")
    if focused:
        require(hello.matrix_digest(lane / BUNDLE) == record[12]
                and hello.matrix_digest(lane / "job.sdn") == hashes["manifest_sha256"]
                and hello.matrix_digest(lane / "queue.sdn") == hello.matrix_digest(state / "receipts/queue.sdn"),
                "published queue evidence changed during projection")
        matrix.sdn(lane / "identity.sdn", {"format": "typed-queue-focused-v1", "case": args.case,
                   "hosted_receipt_sha256": runtime["hosted-runtime.env"],
                   "mode": "file-to-object", "backend": "llvm", "status": "PASS",
                   "source_commit": args.source_commit, "executed_count": len(FOCUS[args.case]), **hashes,
                   "bundle_sha256": record[12], "receipt_sha256": hello.matrix_digest(lane / "queue.sdn")})
        print(f"Typed queue evidence: {lane}")
        print("PASS typed queue semantic check and native LLVM execution" if args.case == "focused-local"
              else "PASS NVMe queue constructors, command bounds, imports and re-exports")
        return
    case_fields = {"case": IMPORTED} if args.case == IMPORTED else {}
    matrix.sdn(lane / "identity.sdn", {"format": "typed-queue-incremental-v1", **case_fields, **hashes,
                                       "bundle_sha256": record[12],
                                       "receipt_sha256": hello.matrix_digest(state / "receipts/queue.sdn")})
    print("PASS managed incremental typed queue" + (" imported-api" if args.case == IMPORTED else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=("local", IMPORTED, *FOCUS), default="local")
    if sys.argv[1:2] == ["--worker"]:
        run_worker(parser.parse_args(sys.argv[2:]).case)
    else:
        for name in ("compiler", "runner", "writer", "template", "runtime"):
            parser.add_argument("--" + name, type=lambda value: Path(value).resolve(strict=True), required=True)
        parser.add_argument("--memory-bytes", type=int, required=True)
        parser.add_argument("--compiler-sha256")
        parser.add_argument("--source-commit")
        parser.add_argument("--results-root", type=Path)
        options = parser.parse_args()
        if options.case in FOCUS:
            if options.results_root:
                options.results_root = options.results_root.absolute()
            os.chdir(Path(__file__).resolve().parents[2])
        managed(options)
