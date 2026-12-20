"""Build and check native SPipe leaves with a one-task Linux BuildRunner job."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


SCRIPT = "scripts/check/check-spipe-managed-host.py"
COMPILER = "tools/simple"
LEDGER_GATE = "scripts/check/check-spipe-artifact-ledger.shs"
SUBMODULE_ROOT = "src/spipe-module/"
SUBMODULE_COMMIT = "2c6e87e07068d046ef13db8ea71da5e7552601bd"
DISPATCH_ENTRY = SUBMODULE_ROOT + "src/spipe_cli/main.spl"
DISPATCH_GATE = SUBMODULE_ROOT + "test/integration/native_artifact_dispatch_test.js"
SUBMODULE_FILES = (
    DISPATCH_ENTRY,
    SUBMODULE_ROOT + "src/spipe_cli/core.spl",
    SUBMODULE_ROOT + "package.json",
    DISPATCH_GATE,
)
BUILD_LAYOUT = {
    "host-ledger": ("src/app/spipe/main.spl", "src/app", "spipe"),
    "submodule-dispatcher": (DISPATCH_ENTRY, SUBMODULE_ROOT + "src", "spipe-dispatcher"),
}
LEDGER_MARKERS = {
    "settlement": b"PASS SPipe cross-process settlement, retry, contention and malformed ledger",
    "concurrence": b"PASS SPipe cross-process settlement, same-key concurrence, path precondition and restart",
}


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def regular(path):
    require(path.is_file() and not path.is_symlink(), f"expected regular file: {path}")
    return path.resolve(strict=True)


def pinned(path, expected):
    original = regular(path)
    require(sha(original) == expected, f"supplied digest does not match: {path}")
    return original


def installed_tool(name):
    path = shutil.which(name)
    require(path is not None, f"{name} is required for the release ledger check")
    return Path(path).resolve(strict=True)


def run(argv, **kwargs):
    return subprocess.run(argv, check=True, **kwargs)


def verify_tls(readelf, readelf_sha, binary):
    symbols = run([pinned(readelf, readelf_sha), "--dyn-syms", "--wide", binary],
                  capture_output=True).stdout
    dynamic = run([pinned(readelf, readelf_sha), "-d", binary], capture_output=True).stdout
    require(re.search(rb"\bUND +SSL_connect@OPENSSL_3[.]", symbols),
            "host lacks the real OpenSSL 3 SSL_connect import")
    for soname in (b"libssl.so.3", b"libcrypto.so.3"):
        require(re.search(rb"\(NEEDED\).*\[" + re.escape(soname) + rb"\]", dynamic),
                f"missing ELF dependency {soname.decode()}")
    return symbols + b"\n" + dynamic


def admitted_env(args):
    bearings = [
        (args.tools, args.tools_sha),
        (args.snapshot, args.snapshot_sha),
    ]
    if args.role == "host-ledger":
        bearings.append((args.readelf, args.readelf_sha))
    for path, expected in bearings:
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
    entry, source, artifact = BUILD_LAYOUT[args.role]
    cache = root / ".builder-cache" / "native"
    require(Path(os.environ.get("SIMPLE_NATIVE_BUILD_CACHE_DIR", "")).resolve() == cache,
            "BuildRunner private native cache is required")
    require(not (root / artifact).exists() and not (root / artifact).is_symlink(),
            "native output already exists")
    env = admitted_env(args)
    compiler = regular(root / COMPILER)
    require(sha(compiler) == args.compiler_sha, "compiler differs from the admitted producer")
    compiler.chmod(0o500)
    env.update(SIMPLE_BINARY=str(compiler), SIMPLE_CACHE=str(root / ".builder-cache/machine"))
    command = [compiler, "native-build", "--refresh-source-authority",
               "--backend", "llvm", "--threads", str(args.threads),
               "--runtime-bundle", "core-c-bootstrap", "--runtime-path", args.runtime,
               "--cache-dir", cache, "--entry-closure", "--mode", "one-binary",
               "--source", root / source, "--source", root / "src/lib",
               "--entry", root / entry, "--output", root / artifact]
    file_worker = False
    unit_receipts = 0
    entry_receipt = re.compile(
        rb"\[file-worker-unit-reuse\] unit=" + re.escape(os.fsencode(root)) +
        rb"/build/scv/snapshots/scv-revision-v[12]-[0-9a-f]{64}/" +
        re.escape(os.fsencode(entry)) + rb" action=recompiled cache_key=[0-9a-f]{64}\s*$")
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
    if args.role == "host-ledger":
        verify_tls(args.readelf, args.readelf_sha, regular(root / artifact))


def verify_receipt(path, binary, artifact="spipe"):
    result = regular(path).read_text(encoding="utf-8").splitlines()
    require(len(result) == 13 and result[:2] == ["SIMPLE-BUILD-RESULT-1", artifact]
            and re.fullmatch(r"[1-9][0-9]*", result[2])
            and re.fullmatch(r"[0-9a-f]{64}", result[3]) and result[4]
            and result[5:7] == ["OK", "0"] and result[10:] == ["1", artifact, sha(binary)],
            "published SPipe binary does not match the BuildRunner receipt")


def ledger_passed(profile, status, stdout):
    lines = stdout.splitlines()
    markers = [line for line in lines if line.startswith(b"PASS SPipe ")]
    expected = LEDGER_MARKERS[profile]
    return status == 0 and markers == [expected] and lines[-1] == expected


def transport_passed(status, stdout):
    expected = {b"tests": b"3", b"pass": b"3", b"fail": b"0", b"cancelled": b"0",
                b"skipped": b"0", b"todo": b"0"}
    lines = stdout.splitlines()
    if status != 0 or lines[:1] != [b"TAP version 13"]:
        return False
    if [line for line in lines if line.startswith(b"TAP version ")] != [b"TAP version 13"]:
        return False
    if [line for line in lines if line.startswith(b"1..")] != [b"1..3"]:
        return False
    plan = lines.index(b"1..3")
    verdicts = [(index, line) for index, line in enumerate(lines)
                if re.match(rb"(?:ok|not ok)(?:\s|$)", line)]
    if len(verdicts) != 3 or any(line.startswith(b"Bail out!") for line in lines):
        return False
    for sequence, (index, line) in enumerate(verdicts, 1):
        if index >= plan or not re.fullmatch(rb"ok " + str(sequence).encode() + rb" - \S.*", line):
            return False
        if re.search(rb"\s#\s*(?:skip|todo)(?:\s|$)", line, re.IGNORECASE):
            return False
    rows = []
    for index, line in enumerate(lines):
        if line.startswith(b"# "):
            name, _, value = line[2:].partition(b" ")
            if name in expected:
                if index <= plan:
                    return False
                rows.append((name, value))
    return len(rows) == len(expected) and dict(rows) == expected


def verify_git_inputs(checkout, revision, stage, inventory, git, git_sha, prefix=""):
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "expected an exact Git source commit")
    resolved = run([pinned(git, git_sha), "--no-replace-objects", "-C", checkout,
                    "rev-parse", "--verify", revision + "^{commit}"],
                   capture_output=True, text=True).stdout.strip()
    require(resolved == revision, "source commitment does not resolve")
    entries = run([pinned(git, git_sha), "--no-replace-objects", "-C", checkout, "ls-tree", "-r", "-z", revision],
                  capture_output=True).stdout.split(b"\0")
    tracked = {}
    for entry in entries:
        if entry:
            fields, name = entry.split(b"\t", 1)
            mode, kind, digest = fields.split(b" ")
            if kind == b"blob":
                tracked[os.fsdecode(name)] = (mode, digest)
    for name in inventory:
        if not prefix and name == COMPILER:
            continue  # separately bound to the admitted producer, not a Git source
        relative = name.removeprefix(prefix)
        require(name.startswith(prefix) and relative in tracked,
                f"inventory has no tracked source at {revision}: {name}")
        mode, digest = tracked[relative]
        require(mode in (b"100644", b"100755"), f"inventory source is not a Git regular file: {name}")
        source = regular(stage / name)
        with source.open("rb") as stream:
            computed = hashlib.sha1(usedforsecurity=False)
            computed.update(f"blob {os.fstat(stream.fileno()).st_size}\0".encode())
            while block := stream.read(1024 * 1024):
                computed.update(block)
        require(computed.hexdigest().encode() == digest, f"staged source differs from {revision}: {name}")


def verify_selected_inputs(args, stage, inventory, git, git_sha):
    module = [name for name in inventory if name.startswith(SUBMODULE_ROOT)]
    root = [name for name in inventory if not name.startswith(SUBMODULE_ROOT)]
    if args.role == "submodule-dispatcher":
        require(set(module) == set(SUBMODULE_FILES) and len(module) == len(SUBMODULE_FILES),
                "dispatcher requires the exact reviewed submodule source and test inventory")
        verify_git_inputs(args.submodule_checkout, SUBMODULE_COMMIT, stage, module,
                          git, git_sha, prefix=SUBMODULE_ROOT)
    else:
        require(not module, "submodule inventory is reserved for the dispatcher role")
    verify_git_inputs(args.checkout, args.source_revision, stage, root, git, git_sha)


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


def verify_resolution_receipt(path, source, compiler_sha):
    lines = regular(path).read_text(encoding="utf-8").splitlines()
    require(lines and lines[0] == "whole_test_cli_resolution:", "unknown CLI resolution receipt")
    fields = {}
    for line in lines[1:]:
        match = re.fullmatch(r"  ([a-z_]+): (.+)", line)
        require(match and match[1] not in fields, "malformed or duplicate CLI resolution receipt field")
        fields[match[1]] = match[2]
    expected = {
        "schema": "simple-whole-test-cli-resolution-v1",
        "source_commit": f'"{source}"',
        "compiler_source_commit": f'"{source}"',
        "host_triple": '"x86_64-unknown-linux-gnu"',
        "cli_digest": f'"{compiler_sha}"',
        "status": "resolved",
    }
    require(all(fields.get(name) == value for name, value in expected.items()),
            "CLI resolution receipt differs from the selected source, target or executable")
    floor = fields.get("compiler_phase_floor")
    phase = fields.get("producer_phase")
    require(floor in ("3", "4") and phase in ("3", "4") and phase >= floor,
            "CLI resolution receipt is below its release producer floor")


def write_host_result(path, source, profile, exit_code, passed, digests):
    outcome = "pass" if passed else "fail"
    identity = [
        'format: "spipe-managed-host-ledger-v1"',
        'role: "host-ledger"',
        'source_scope: "selected-pinned-inventory"',
        "acceptance_credit: none",
        f'ledger_profile: "{profile}"',
        f'ledger_exit: {exit_code}',
        f'host_check_outcome: "{outcome}"',
        'mode: "native"',
        'backend: "llvm"',
        f'source_sha: "{source}"',
        *(f'{name}_sha256: "{digest}"' for name, digest in digests.items()),
    ]
    path.write_text("\n".join(identity) + "\n", encoding="utf-8")


def write_dispatcher_result(path, source, exit_code, passed, digests):
    outcome = "pass" if passed else "fail"
    identity = [
        'format: "spipe-managed-dispatcher-v1"',
        'role: "submodule-dispatcher"',
        'source_scope: "selected-pinned-inventory"',
        "acceptance_credit: none",
        f'transport_exit: {exit_code}',
        f'transport_outcome: "{outcome}"',
        'mode: "native"',
        'backend: "llvm"',
        f'source_sha: "{source}"',
        f'submodule_source_sha: "{SUBMODULE_COMMIT}"',
        *(f'{name}_sha256: "{digest}"' for name, digest in digests.items()),
    ]
    path.write_text("\n".join(identity) + "\n", encoding="utf-8")


def qualify(args):
    admitted_env(args)
    stage = args.stage
    entry, _, artifact = BUILD_LAYOUT[args.role]
    dispatcher = args.role == "submodule-dispatcher"
    gate = DISPATCH_GATE if dispatcher else LEDGER_GATE
    outcome_file = "transport" if dispatcher else "ledger"
    compiler = regular(stage / COMPILER)
    require(sha(compiler) == args.compiler_sha, "compiler differs from the admitted producer")
    require(sha(regular(stage / SCRIPT)) == sha(regular(Path(__file__))),
            "staged worker differs from the qualification script")
    inventory = regular(stage / "inputs.txt").read_text(encoding="utf-8").splitlines()
    require(not regular(stage / "links.txt").read_bytes(), "SPipe source stage must use no links")
    for required in (SCRIPT, COMPILER, gate, entry):
        require(required in inventory, f"missing canonical inventory member: {required}")
    verify_stage_layout(stage, inventory)
    evidence_inputs = {name: regular(path) for name, path in (
        ("compiler", compiler), ("runner", args.runner), ("writer", args.writer),
        ("template", args.template), ("tool_authority", args.tools),
        ("runtime_snapshot", args.snapshot),
        ("worker", stage / SCRIPT), (f"{outcome_file}_gate", stage / gate),
        ("input_inventory", stage / "inputs.txt"), ("link_inventory", stage / "links.txt"),
    )}
    evidence_inputs.update(git=installed_tool("git"),
                           python=Path(sys.executable).resolve(strict=True))
    if dispatcher:
        evidence_inputs.update(node=installed_tool("node"), node_package=regular(
            stage / SUBMODULE_ROOT / "package.json"))
    else:
        evidence_inputs.update(ledger_shell=installed_tool("sh"), readelf=regular(args.readelf))
    if args.resolution_receipt is not None:
        evidence_inputs["resolution_receipt"] = regular(args.resolution_receipt)
    evidence_hashes = {name: sha(path) for name, path in evidence_inputs.items()}
    git = evidence_inputs["git"]
    git_sha = evidence_hashes["git"]
    verify_selected_inputs(args, stage, inventory, git, git_sha)
    if args.resolution_receipt is not None:
        verify_resolution_receipt(
            pinned(evidence_inputs["resolution_receipt"], evidence_hashes["resolution_receipt"]),
            args.source_revision, args.compiler_sha)
    for name in ("runner", "writer", "template"):
        require(evidence_hashes[name] == getattr(args, name + "_sha"),
                f"{name} does not match the supplied digest")
    # The canonical writer binds the staged inventory, producer, worker arguments and outputs.
    manifest = args.work / f"{artifact}.sdn"
    state = args.work / "state"
    published = args.work / "published"
    args.work.mkdir()
    state.mkdir()
    published.mkdir()
    worker_args = [SCRIPT, "worker", "--role", args.role, "--threads", str(args.threads)]
    keys = ["compiler_sha", "tools", "tools_sha", "runtime", "snapshot", "snapshot_sha"]
    if not dispatcher:
        keys.extend(("readelf", "readelf_sha"))
    for key in keys:
        worker_args.extend(("--" + key.replace("_", "-"), str(getattr(args, key))))
    template = pinned(evidence_inputs["template"], args.template_sha)
    python = pinned(evidence_inputs["python"], evidence_hashes["python"])
    run([pinned(evidence_inputs["writer"], args.writer_sha), "--job-from-inventory", template, python,
         stage, artifact, "native", artifact, "inputs.txt",
         "--memory-limit-bytes", str(args.memory_bytes), "--links-inventory", "links.txt",
         "--manifest", manifest, "--", *worker_args])
    options = ["--manifest", manifest, "--state", state, "--source-root", stage,
               "--output-root", published]
    run([pinned(evidence_inputs["runner"], args.runner_sha), "run", *options])
    verification = run([pinned(evidence_inputs["runner"], args.runner_sha), "verify", *options],
                       capture_output=True).stdout
    (args.work / "verify.log").write_bytes(verification)
    require(verification.splitlines().count(b"builder: verified tasks=1") == 1,
            "BuildRunner did not verify the exact one-task job")
    binary = regular(published / artifact)
    receipt = state / "receipts" / f"{artifact}.sdn"
    verify_receipt(receipt, binary, artifact)
    require(os.access(binary, os.X_OK), "BuildRunner did not publish an executable SPipe artifact")
    built = {"manifest": manifest, "build_receipt": receipt, "dispatcher" if dispatcher else "host": binary}
    if not dispatcher:
        tls = verify_tls(evidence_inputs["readelf"], args.readelf_sha, binary)
        built["openssl_elf"] = args.work / "openssl-elf.log"
        built["openssl_elf"].write_bytes(tls)
    evidence_inputs.update(built)
    evidence_hashes.update({name: sha(path) for name, path in built.items()})
    require(all(sha(path) == evidence_hashes[name] for name, path in evidence_inputs.items()),
            "qualification input changed before SPipe execution")
    execution_env = admitted_env(args)
    execution_tmp = args.work / f"{outcome_file}-tmp"
    execution_tmp.mkdir()
    execution_env["TMPDIR"] = str(execution_tmp)
    stdout = args.work / f"{outcome_file}.stdout"
    stderr = args.work / f"{outcome_file}.stderr"
    exit_file = args.work / f"{outcome_file}.exit"
    with stdout.open("xb") as out, stderr.open("xb") as err:
        if dispatcher:
            for key in ("NODE_OPTIONS", "NODE_PATH", "NODE_V8_COVERAGE"):
                execution_env.pop(key, None)
            execution_env.update(SPIPE_NATIVE_CLI=str(binary),
                                 SPIPE_NATIVE_CLI_SHA256=evidence_hashes["dispatcher"])
            node = pinned(evidence_inputs["node"], evidence_hashes["node"])
            command = [node, "--test", "--test-reporter=tap", stage / gate]
            cwd = stage / SUBMODULE_ROOT
        else:
            shell = pinned(evidence_inputs["ledger_shell"], evidence_hashes["ledger_shell"])
            command = [shell, stage / gate, binary]
            cwd = stage
        result = subprocess.run(command, cwd=cwd, env=execution_env,
                                stdout=out, stderr=err, check=False)
    exit_file.write_text(f"{result.returncode}\n", encoding="ascii")
    output = stdout.read_bytes()
    passed = (transport_passed(result.returncode, output) if dispatcher else
              ledger_passed(args.ledger_profile, result.returncode, output))
    verify_receipt(receipt, binary, artifact)
    require(all(sha(path) == evidence_hashes[name] for name, path in evidence_inputs.items()),
            "qualification input changed")
    verify_stage_layout(stage, inventory, ("src", "test", "config", "tools"))
    verify_selected_inputs(args, stage, inventory, git, git_sha)
    require(regular(stage / "inputs.txt").read_text(encoding="utf-8").splitlines() == inventory
            and not regular(stage / "links.txt").read_bytes(), "canonical inventory changed")
    evidence_hashes.update({f"{outcome_file}_stdout": sha(stdout), f"{outcome_file}_stderr": sha(stderr),
                            f"{outcome_file}_exit": sha(exit_file)})
    if dispatcher:
        write_dispatcher_result(args.work / "submodule-dispatcher-result.sdn", args.source_revision,
                                result.returncode, passed, evidence_hashes)
        require(passed, f"native SPipe dispatcher transport did not pass: {args.work}")
        print(f"PASS SPipe managed native submodule dispatcher: {args.work}")
    else:
        write_host_result(args.work / "host-ledger-result.sdn", args.source_revision,
                          args.ledger_profile, result.returncode, passed, evidence_hashes)
        require(passed, f"release ledger gate did not pass: {args.work}")
        print(f"PASS SPipe managed native host ledger: {args.work}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("worker", "qualify"):
        command = commands.add_parser(name)
        command.add_argument("--role", choices=BUILD_LAYOUT, default="host-ledger")
        for path in ("tools", "runtime", "snapshot"):
            command.add_argument("--" + path, type=Path, required=True)
        for digest in ("compiler-sha", "tools-sha", "snapshot-sha"):
            command.add_argument("--" + digest, required=True)
        command.add_argument("--readelf", type=Path)
        command.add_argument("--readelf-sha")
        command.add_argument("--threads", type=int, default=2)
        if name == "qualify":
            for path in ("stage", "work", "runner", "writer", "template", "checkout"):
                command.add_argument("--" + path, type=Path, required=True)
            command.add_argument("--memory-bytes", type=int, required=True)
            command.add_argument("--source-revision", required=True)
            command.add_argument("--resolution-receipt", type=Path)
            command.add_argument("--submodule-checkout", type=Path)
            command.add_argument("--ledger-profile", choices=LEDGER_MARKERS, default="settlement")
            for name in ("runner", "writer", "template"):
                command.add_argument("--" + name + "-sha", required=True)
    args = parser.parse_args()
    try:
        require(sys.platform == "linux", "native SPipe qualification requires Linux")
        require(args.threads > 0, "threads must be positive")
        for key in ("tools", "runtime", "snapshot"):
            require(getattr(args, key).is_absolute(), f"{key} must be absolute")
        if args.role == "host-ledger":
            require(args.readelf is not None and args.readelf.is_absolute() and args.readelf_sha,
                    "host-ledger requires an absolute readelf path and its digest")
        if args.command == "worker":
            worker(args)
        else:
            require(args.memory_bytes > 0, "memory limit must be positive")
            for key in ("stage", "work", "runner", "writer", "template", "checkout"):
                require(getattr(args, key).is_absolute(), f"{key} must be absolute")
            require(args.resolution_receipt is None or args.resolution_receipt.is_absolute(),
                    "resolution receipt must be absolute")
            if args.role == "submodule-dispatcher":
                require(args.submodule_checkout is not None and args.submodule_checkout.is_absolute(),
                        "submodule-dispatcher requires an absolute submodule checkout")
                require(args.ledger_profile == "settlement", "ledger profile applies only to the host-ledger role")
            else:
                require(args.submodule_checkout is None, "submodule checkout applies only to the dispatcher role")
            qualify(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"SPipe qualification failed: {error}\n")


if __name__ == "__main__":
    main()
