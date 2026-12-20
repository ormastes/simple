#!/usr/bin/env python3
"""Run one cold, warm, edited and restored native queue workload in BuildRunner."""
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


def receipt(log, source, warm, minimum=1):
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
    root = re.escape(source.parent.parent.as_posix())
    snapshot = re.compile(root + r"/build/scv/snapshots/"
                          r"scv-revision-v[12]-[0-9a-f]{64}/queue/" + re.escape(source.name))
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
    env = dict(os.environ, SIMPLE_BINARY=str(compiler), SIMPLE_BIN=str(compiler),
               SIMPLE_LIB=str(root / "src"), SIMPLE_TYPECHECK_PROFILE="critical",
               SIMPLE_NO_STUB_FALLBACK="1", SIMPLE_NO_BOOTSTRAP_DELEGATE="1",
               SIMPLE_USER_STORAGE_ROOT=str(root / ".builder-cache/user"), SIMPLE_FILE_WORKERS="1",
               SIMPLE_CACHE=str(root / ".builder-cache/machine"), SIMPLE_SCV_MODE="native")
    command = [compiler, "native-build", "--refresh-source-authority",
               "--backend", "llvm", "--threads", "1",
               "--runtime-bundle", "core-c-bootstrap", "--runtime-path", root / "runtime",
               "--cache-dir", native, "--entry-closure",
               "--mode", "one-binary", "--source", source.parent, "--source", root / "src/lib",
               "--entry", source, "--output", exe]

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


def helper(name):
    spec = importlib.util.spec_from_file_location(name, Path("scripts/bootstrap") / (name + ".py"))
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
    hashes = {name + "_sha256": hello.matrix_digest(path) for name, path in inputs.items()}
    runtime = matrix.runtime_identity(args.runtime)
    require(runtime, "hosted runtime inputs missing")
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
    worker_args = ["--case", IMPORTED] if args.case == IMPORTED else []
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
    verify_bundle(output / BUNDLE, FIXTURE.read_text(encoding="utf-8"), args.case)
    for name, path in inputs.items():
        require(hello.matrix_digest(path) == hashes[name + "_sha256"], f"{name} changed during execution")
    case_fields = {"case": IMPORTED} if args.case == IMPORTED else {}
    matrix.sdn(lane / "identity.sdn", {"format": "typed-queue-incremental-v1", **case_fields, **hashes,
                                       "bundle_sha256": record[12],
                                       "receipt_sha256": hello.matrix_digest(state / "receipts/queue.sdn")})
    print("PASS managed incremental typed queue" + (" imported-api" if args.case == IMPORTED else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=("local", IMPORTED), default="local")
    if sys.argv[1:2] == ["--worker"]:
        run_worker(parser.parse_args(sys.argv[2:]).case)
    else:
        for name in ("compiler", "runner", "writer", "template", "runtime"):
            parser.add_argument("--" + name, type=lambda value: Path(value).resolve(strict=True), required=True)
        parser.add_argument("--memory-bytes", type=int, required=True)
        managed(parser.parse_args())
