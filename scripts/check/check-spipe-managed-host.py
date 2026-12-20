"""Build and test a Linux SPipe host through a one-task BuildRunner job."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys


SCRIPT = "scripts/check/check-spipe-managed-host.py"
COMPILER = "tools/simple"
HOST = "spipe"
SPECS = (
    "test/01_unit/app/spipe/artifact_ensure_spec.spl",
    "test/03_system/app/spipe/feature/artifact_ledger_spec.spl",
)


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def regular(path):
    require(path.is_file() and not path.is_symlink(), f"expected regular file: {path}")
    return path.resolve(strict=True)


def run(argv, **kwargs):
    return subprocess.run(argv, check=True, **kwargs)


def verify_tls(readelf, binary):
    symbols = run([readelf, "--dyn-syms", "--wide", binary], capture_output=True).stdout
    dynamic = run([readelf, "-d", binary], capture_output=True).stdout
    require(re.search(rb"\bUND +SSL_connect@OPENSSL_3[.]", symbols),
            "host lacks the real OpenSSL 3 SSL_connect import")
    for soname in (b"libssl.so.3", b"libcrypto.so.3"):
        require(re.search(rb"\(NEEDED\).*\[" + re.escape(soname) + rb"\]", dynamic),
                f"missing ELF dependency {soname.decode()}")
    return symbols + b"\n" + dynamic


def admitted_env(args):
    for path, expected in (
        (args.tools, args.tools_sha),
        (args.snapshot, args.snapshot_sha),
        (args.readelf, args.readelf_sha),
    ):
        require(sha(regular(path)) == expected, f"admitted input digest mismatch: {path}")
    require(args.runtime.is_dir() and not args.runtime.is_symlink(), "unsafe runtime authority")
    unsafe = ("LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT",
              "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "LIBRARY_PATH")
    require(not any(os.environ.get(name) for name in unsafe),
            "loader and compiler search overrides are not allowed")
    env = dict(
        os.environ,
        SIMPLE_MANAGED_NATIVE_TOOLS="1",
        SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_PATH=str(args.tools),
        SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_SHA256=args.tools_sha,
        SIMPLE_MANAGED_RUNTIME_AUTHORITY_PATH=str(args.runtime),
        SIMPLE_MANAGED_RUNTIME_SNAPSHOT_PATH=str(args.snapshot),
        SIMPLE_MANAGED_RUNTIME_SNAPSHOT_SHA256=args.snapshot_sha,
        SIMPLE_FILE_WORKERS="1",
        SIMPLE_NO_STUB_FALLBACK="1",
        SIMPLE_NO_BOOTSTRAP_DELEGATE="1",
        SIMPLE_DIRECT_FAST_PATH="0",
        SIMPLE_SCV_MODE="native",
        SIMPLE_NATIVE_BUILD_RUST="0",
        SIMPLE_BOOTSTRAP_STAGE3="0",
        SIMPLE_BOOTSTRAP_STAGE4="0",
        SIMPLE_BOOTSTRAP_WHOLE_PROGRAM="0",
        SIMPLE_NATIVE_RUNTIME_BUNDLE="core-c-bootstrap",
        SIMPLE_RUNTIME_PATH=str(args.runtime),
    )
    # MIR_SHARDING=0 also disables this revision's unified file-worker pool.
    for key in ("SIMPLE_LINK_OBJECTS", "SIMPLE_PARSE_SHARDING", "SIMPLE_MIR_SHARDING",
                "SIMPLE_HIR_SHARDING", "SIMPLE_MIR_SHARD", "SIMPLE_HIR_SHARD",
                "SIMPLE_PARSE_SHARD", "SIMPLE_MIR_SHARD_LINK", "SIMPLE_ALLOW_PHASED_DEBUG_BUILD",
                "SIMPLE_NATIVE_BUILD_WORKER", "SIMPLE_BOOTSTRAP_STAGE3_REQUESTED_ROUTE",
                "SIMPLE_MANAGED_PHASE4_SOURCE_ROOT", "SIMPLE_MANAGED_PHASE4_SOURCE_AUTHORITY_PATH",
                "SIMPLE_MANAGED_PHASE4_SOURCE_AUTHORITY_SHA256"):
        env.pop(key, None)
    return env


def worker(args):
    root = Path.cwd()
    cache = root / ".builder-cache" / "native"
    require(Path(os.environ.get("SIMPLE_NATIVE_BUILD_CACHE_DIR", "")).resolve() == cache,
            "BuildRunner private native cache is required")
    require(not (root / HOST).exists() and not (root / HOST).is_symlink(),
            "host output already exists")
    env = admitted_env(args)
    compiler = regular(root / COMPILER)
    require(sha(compiler) == args.compiler_sha, "compiler differs from the admitted producer")
    compiler.chmod(0o500)
    env.update(SIMPLE_BINARY=str(compiler), SIMPLE_CACHE=str(root / ".builder-cache/machine"))
    command = [compiler, "native-build", "--refresh-source-authority",
               "--backend", "llvm", "--threads", str(args.threads),
               "--runtime-bundle", "core-c-bootstrap", "--runtime-path", args.runtime,
               "--cache-dir", cache, "--entry-closure", "--mode", "one-binary",
               "--source", root / "src/app", "--source", root / "src/lib",
               "--entry", root / "src/app/spipe/main.spl", "--output", root / HOST]
    file_worker = False
    unit_receipts = 0
    entry_receipt = re.compile(
        rb"\[file-worker-unit-reuse\] unit=" + re.escape(os.fsencode(root)) +
        rb"/build/scv/snapshots/scv-revision-v[12]-[0-9a-f]{64}/src/app/spipe/main\.spl"
        rb" action=recompiled cache_key=[0-9a-f]{64}\s*$")
    with subprocess.Popen(command, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as child:
        for line in child.stdout:
            sys.stdout.buffer.write(line)
            sys.stdout.buffer.flush()
            file_worker |= bool(re.match(rb"\[file-worker\] workers=[1-9][0-9]* ", line))
            unit_receipts += bool(entry_receipt.fullmatch(line))
        require(child.wait() == 0, "SPipe native compiler failed")
    require(file_worker and unit_receipts == 1,
            "compiler did not report file-to-object SPipe entry recompilation")
    verify_tls(args.readelf, regular(root / HOST))


def verify_receipt(path, binary):
    result = regular(path).read_text(encoding="utf-8").splitlines()
    require(len(result) == 13 and result[:2] == ["SIMPLE-BUILD-RESULT-1", "spipe"]
            and re.fullmatch(r"[1-9][0-9]*", result[2])
            and re.fullmatch(r"[0-9a-f]{64}", result[3]) and result[4]
            and result[5:7] == ["OK", "0"] and result[10:] == ["1", HOST, sha(binary)],
            "published SPipe binary does not match the BuildRunner receipt")


def assert_spec(spec, output, stage):
    verdicts = [line for line in output.splitlines() if line.startswith("SPEC FILE VERDICT: ")]
    allowed = (f"SPEC FILE VERDICT: {spec} outcome=OK ",
               f"SPEC FILE VERDICT: {stage / spec} outcome=OK ")
    require(len(verdicts) == 1 and verdicts[0].startswith(allowed)
            and " degraded=" not in verdicts[0],
            "expected exactly one verdict for the selected SPipe spec")
    pairs = re.findall(r"\b(executed|passed|failed|dropped|blocked|inconclusive|in_development|timeout)=(\d+)\b",
                       verdicts[0])
    fields = dict(pairs)
    require(len(pairs) == len(fields), "duplicate SPipe spec verdict counts")
    require(int(fields.get("executed", "0")) > 0
            and fields.get("passed") == fields["executed"]
            and fields.get("failed") == fields.get("dropped") == "0"
            and all(fields.get(key, "0") == "0"
                    for key in ("blocked", "inconclusive", "in_development", "timeout")),
            "SPipe spec executed no passing tests or reported an incomplete verdict")


def verify_git_inputs(checkout, revision, stage, inventory):
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "expected an exact Git source commit")
    resolved = run(["git", "-C", checkout, "rev-parse", "--verify", revision + "^{commit}"],
                   capture_output=True, text=True).stdout.strip()
    require(resolved == revision, "source commitment does not resolve")
    entries = run(["git", "-C", checkout, "ls-tree", "-r", "-z", revision],
                  capture_output=True).stdout.split(b"\0")
    tracked = {}
    for entry in entries:
        if entry:
            fields, name = entry.split(b"\t", 1)
            mode, kind, digest = fields.split(b" ")
            if kind == b"blob":
                tracked[os.fsdecode(name)] = (mode, digest)
    for name in inventory:
        if name == COMPILER:
            continue  # separately bound to the admitted producer, not a Git source
        require(name in tracked, f"inventory has no tracked source at {revision}: {name}")
        mode, digest = tracked[name]
        require(mode in (b"100644", b"100755"), f"inventory source is not a Git regular file: {name}")
        source = regular(stage / name)
        with source.open("rb") as stream:
            computed = hashlib.sha1(usedforsecurity=False)
            computed.update(f"blob {os.fstat(stream.fileno()).st_size}\0".encode())
            while block := stream.read(1024 * 1024):
                computed.update(block)
        require(computed.hexdigest().encode() == digest, f"staged source differs from {revision}: {name}")


def verify_stage_layout(stage, inventory, subdirectories=None):
    paths = set(inventory)
    require(len(paths) == len(inventory), "duplicate canonical inventory path")
    roots = [stage] if subdirectories is None else [stage / name for name in subdirectories]
    for root in roots:
        for directory, children, files in os.walk(root):
            for name in (*children, *files):
                path = Path(directory) / name
                require(not path.is_symlink(), f"symlink in SPipe source stage: {path}")
            for file in files:
                relative = (Path(directory) / file).relative_to(stage).as_posix()
                require(relative in paths or relative in ("inputs.txt", "links.txt"),
                        f"unlisted file in SPipe source stage: {relative}")


def qualify(args):
    admitted_env(args)
    stage = args.stage
    compiler = regular(stage / COMPILER)
    require(sha(compiler) == args.compiler_sha, "compiler differs from the admitted producer")
    require(sha(regular(stage / SCRIPT)) == sha(regular(Path(__file__))),
            "staged worker differs from the qualification script")
    for spec in SPECS:
        regular(stage / spec)
    inventory = regular(stage / "inputs.txt").read_text(encoding="utf-8").splitlines()
    require(not regular(stage / "links.txt").read_bytes(), "SPipe source stage must use no links")
    for required in (SCRIPT, COMPILER, *SPECS, "src/app/spipe/main.spl"):
        require(required in inventory, f"missing canonical inventory member: {required}")
    verify_stage_layout(stage, inventory)
    verify_git_inputs(args.checkout, args.source_revision, stage, inventory)
    evidence_inputs = {name: regular(path) for name, path in (
        ("compiler", compiler), ("runner", args.runner), ("writer", args.writer),
        ("template", args.template), ("tool_authority", args.tools),
        ("runtime_snapshot", args.snapshot), ("readelf", args.readelf),
        ("worker", stage / SCRIPT), ("unit_spec", stage / SPECS[0]),
        ("system_spec", stage / SPECS[1]),
    )}
    evidence_hashes = {name: sha(path) for name, path in evidence_inputs.items()}
    # The canonical writer binds the staged inventory, producer, worker arguments and outputs.
    manifest = args.work / "spipe.sdn"
    state = args.work / "state"
    published = args.work / "published"
    args.work.mkdir()
    state.mkdir()
    published.mkdir()
    worker_args = [SCRIPT, "worker", "--threads", str(args.threads)]
    for key in ("compiler_sha", "tools", "tools_sha", "runtime", "snapshot", "snapshot_sha", "readelf", "readelf_sha"):
        worker_args.extend(("--" + key.replace("_", "-"), str(getattr(args, key))))
    run([args.writer, "--job-from-inventory", args.template, sys.executable,
         stage, "spipe", "native", HOST, "inputs.txt",
         "--memory-limit-bytes", str(args.memory_bytes), "--links-inventory", "links.txt",
         "--manifest", manifest, "--", *worker_args])
    options = ["--manifest", manifest, "--state", state, "--source-root", stage,
               "--output-root", published]
    run([args.runner, "run", *options])
    verification = run([args.runner, "verify", *options], capture_output=True).stdout
    (args.work / "verify.log").write_bytes(verification)
    require(verification.splitlines().count(b"builder: verified tasks=1") == 1,
            "BuildRunner did not verify the exact one-task job")
    binary = regular(published / HOST)
    receipt = state / "receipts/spipe.sdn"
    verify_receipt(receipt, binary)
    tls = verify_tls(args.readelf, binary)
    (args.work / "openssl-elf.log").write_bytes(tls)
    require(os.access(binary, os.X_OK), "BuildRunner did not publish an executable host")
    evidence_inputs.update(manifest=manifest, build_receipt=receipt, host=binary)
    evidence_hashes.update({name: sha(path) for name, path in (
        ("manifest", manifest), ("build_receipt", receipt), ("host", binary),
        ("openssl_elf", args.work / "openssl-elf.log")
    )})
    env = dict(admitted_env(args), SPIPE_ARTIFACT_HOST=str(binary), SIMPLE_LIB="src",
               SIMPLE_BINARY=str(compiler), SIMPLE_TEST_BINARY=str(compiler),
               SIMPLE_CACHE=str(args.work / "spec-cache"),
               SIMPLE_NATIVE_BUILD_CACHE_DIR=str(args.work / "spec-cache/native"))
    logs = []
    for spec in SPECS:
        verify_stage_layout(stage, inventory, ("src", "test", "config", "tools"))
        verify_receipt(receipt, binary)
        require(all(sha(path) == evidence_hashes[name] for name, path in evidence_inputs.items()),
                "qualification input changed")
        log = args.work / (Path(spec).stem + ".log")
        with log.open("xb") as stream:
            run([compiler, "test", spec, "--mode=native", "--native-backend=llvm", "--no-cache"],
                env=env, cwd=stage, stdout=stream, stderr=subprocess.STDOUT)
        assert_spec(spec, log.read_text(encoding="utf-8", errors="replace"), stage)
        logs.append((log.stem, sha(log)))
    verify_receipt(receipt, binary)
    require(all(sha(path) == evidence_hashes[name] for name, path in evidence_inputs.items()),
            "qualification input changed")
    verify_stage_layout(stage, inventory, ("src", "test", "config", "tools"))
    verify_git_inputs(args.checkout, args.source_revision, stage, inventory)
    require(regular(stage / "inputs.txt").read_text(encoding="utf-8").splitlines() == inventory
            and not regular(stage / "links.txt").read_bytes(), "canonical inventory changed")
    identity = [
        'format: "spipe-managed-host-v1"',
        'mode: "native"',
        'backend: "llvm"',
        f'source_sha: "{args.source_revision}"',
        *(f'{name}_sha256: "{digest}"' for name, digest in evidence_hashes.items()),
        *(f'{name}_sha256: "{digest}"' for name, digest in logs),
    ]
    (args.work / "qualification.sdn").write_text("\n".join(identity) + "\n", encoding="utf-8")
    print(f"PASS SPipe native host and ledger specs: {args.work}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("worker", "qualify"):
        command = commands.add_parser(name)
        for path in ("tools", "runtime", "snapshot", "readelf"):
            command.add_argument("--" + path, type=Path, required=True)
        for digest in ("compiler-sha", "tools-sha", "snapshot-sha", "readelf-sha"):
            command.add_argument("--" + digest, required=True)
        command.add_argument("--threads", type=int, default=2)
        if name == "qualify":
            for path in ("stage", "work", "runner", "writer", "template", "checkout"):
                command.add_argument("--" + path, type=Path, required=True)
            command.add_argument("--memory-bytes", type=int, required=True)
            command.add_argument("--source-revision", required=True)
    args = parser.parse_args()
    try:
        require(sys.platform == "linux", "native SPipe qualification requires Linux")
        require(args.threads > 0, "threads must be positive")
        for key in ("tools", "runtime", "snapshot", "readelf"):
            require(getattr(args, key).is_absolute(), f"{key} must be absolute")
        if args.command == "worker":
            worker(args)
        else:
            require(args.memory_bytes > 0, "memory limit must be positive")
            for key in ("stage", "work", "runner", "writer", "template", "checkout"):
                require(getattr(args, key).is_absolute(), f"{key} must be absolute")
            qualify(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"SPipe qualification failed: {error}\n")


if __name__ == "__main__":
    main()
