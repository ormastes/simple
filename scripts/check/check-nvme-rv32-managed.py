"""Run the minimal RV32 firmware compiler task under simple_build_runner."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import zipfile


SCRIPT = "scripts/check/check-nvme-rv32-managed.py"
GENERATOR = "scripts/check/check-nvme-rv32-minimal-live.shs"
TARGET = "riscv32-unknown-none"
TASK = "nvme-rv32"
BUNDLE = "firmware.zip"
OBJECT = "firmware.o"
LOG = "compiler.log"
ENTRY = Path("firmware/nvme_fw_minimal_root.spl")
FIRMWARE = "examples/09_embedded/simpleos_nvme_fw/fw_rv32"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def regular(path):
    require(path.is_file() and not path.is_symlink(), f"expected a regular file: {path}")
    return path.resolve(strict=True)


def sha(path):
    with regular(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pinned(path, digest):
    require(re.fullmatch(r"[0-9a-f]{64}", digest) and sha(path) == digest,
            f"admitted SHA-256 does not match {path}")
    return path.resolve(strict=True)


def command(argv, **kwargs):
    return subprocess.run(argv, check=True, **kwargs)


def compiler_receipt(log, root=None):
    require(re.search(rb"(?m)^\[file-worker\] workers=[1-9][0-9]* ", log),
            "compiler did not report a file-to-object worker pool")
    prefix = re.escape(os.fsencode(root.as_posix())) if root else rb"[^\r\n]+"
    entries = re.findall(rb"(?m)^\[file-worker-unit-reuse\] unit=" + prefix +
                         rb"/build/scv/snapshots/scv-revision-v[12]-[0-9a-f]{64}/" +
                         re.escape(os.fsencode(ENTRY.as_posix())) +
                         rb" action=recompiled cache_key=[0-9a-f]{64}\r?$", log.replace(b"\\", b"/"))
    require(len(entries) == 1, "missing fresh file-to-object entry receipt")


def verify_elf(data, expected_kind=1):
    require(len(data) >= 52 and data[:7] == b"\x7fELF\x01\x01\x01",
            "expected a little-endian ELF32 object")
    kind, machine, version = struct.unpack_from("<HHI", data, 16)
    flags = struct.unpack_from("<I", data, 36)[0]
    require((kind, machine, version) == (expected_kind, 243, 1),
            "unexpected RISC-V ELF type, machine or version")
    require(flags & 0xE == 0, "RISC-V object must use the soft-float, full-register ilp32 ABI")
    section_offset = struct.unpack_from("<I", data, 32)[0]
    header_size, _, _, section_size, section_count, _ = struct.unpack_from("<HHHHHH", data, 40)
    require(header_size == 52 and section_size == 40 and section_count > 1 and
            52 <= section_offset <= len(data) - section_size * section_count,
            "ELF section table is missing or truncated")


def verify_receipt(path, bundle):
    rows = regular(path).read_text(encoding="utf-8").splitlines()
    require(len(rows) == 13 and rows[:2] == ["SIMPLE-BUILD-RESULT-1", TASK]
            and re.fullmatch(r"[1-9][0-9]*", rows[2]) and re.fullmatch(r"[0-9a-f]{64}", rows[3])
            and rows[4] and rows[5:7] == ["OK", "0"] and rows[10:] == ["1", BUNDLE, sha(bundle)],
            "managed output does not match a successful BuildRunner receipt")


def check_environment():
    require(not any(os.environ.get(name) for name in (
        "LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT", "DYLD_INSERT_LIBRARIES",
        "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "LIBRARY_PATH")),
        "compiler and loader search overrides are forbidden")


def worker(args):
    root = Path.cwd()
    cache = root / ".builder-cache" / "native"
    require(Path(os.environ.get("SIMPLE_NATIVE_BUILD_CACHE_DIR", "")).resolve() == cache,
            "worker must receive the private BuildRunner cache")
    compiler = pinned(Path(args.compiler), args.compiler_sha)
    tools = pinned(Path(args.tools), args.tools_sha)
    snapshot = pinned(Path(args.snapshot), args.snapshot_sha)
    linker = pinned(Path(args.linker), args.linker_sha)
    runtime = Path(args.runtime)
    require(runtime.is_absolute() and runtime.is_dir() and not runtime.is_symlink(),
            "runtime authority must be an absolute directory")
    check_environment()
    env = {key: val for key, val in os.environ.items() if not key.startswith("SIMPLE_")}
    env.update(SIMPLE_MANAGED_NATIVE_TOOLS="1",
               SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_PATH=str(tools),
               SIMPLE_MANAGED_NATIVE_TOOL_AUTHORITY_SHA256=args.tools_sha,
               SIMPLE_MANAGED_RUNTIME_AUTHORITY_PATH=str(runtime),
               SIMPLE_MANAGED_RUNTIME_SNAPSHOT_PATH=str(snapshot),
               SIMPLE_MANAGED_RUNTIME_SNAPSHOT_SHA256=args.snapshot_sha,
               SIMPLE_RUNTIME_PATH=str(runtime), SIMPLE_RELOCATABLE_LD=str(linker),
               SIMPLE_NO_STUB_FALLBACK="1", SIMPLE_NO_BOOTSTRAP_DELEGATE="1",
               SIMPLE_DIRECT_FAST_PATH="0", SIMPLE_SCV_MODE="native",
               SIMPLE_FILE_WORKERS="1", SIMPLE_NATIVE_BUILD_CACHE_DIR=str(cache),
               SIMPLE_RT_OBJ_CACHE_DIR=str(cache.parent / "rt-obj"),
               SIMPLE_HIR_CACHE_DIR=str(cache.parent / "hir"),
               SIMPLE_FRONTEND_CACHE_DIR=str(cache.parent / "frontend"),
               SIMPLE_CACHE=str(root / ".builder-cache/machine"), SIMPLE_BINARY=str(compiler))
    if os.name != "nt":
        compiler.chmod(0o500)
    flags = ["native-build", "--refresh-source-authority", "--backend", "llvm", "--file-workers",
             "--source", root / ENTRY.parent, "--entry", root / ENTRY, "--entry-closure",
             "--target", TARGET, "--emit-object", "--cache-dir", cache, "-o", root / OBJECT]
    require(not (root / OBJECT).exists(), "compiler output already exists")
    with Path(LOG).open("xb") as log:
        result = subprocess.run([compiler, *flags], env=env, stdout=log, stderr=subprocess.STDOUT)
    report = Path(LOG).read_bytes()
    if result.returncode:
        sys.stderr.buffer.write(report[-8192:])
    result.check_returncode()
    compiler_receipt(report, root)
    verify_elf(regular(Path(OBJECT)).read_bytes())
    for path, digest in ((compiler, args.compiler_sha), (linker, args.linker_sha),
                         (tools, args.tools_sha), (snapshot, args.snapshot_sha)):
        pinned(path, digest)
    with zipfile.ZipFile(BUNDLE, "x") as archive:
        archive.write(OBJECT)
        archive.write(LOG)


def qualify(args):
    check_environment()
    workspace = Path.cwd()
    revision = command(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    tracked = [SCRIPT, GENERATOR, "scripts/check/lib/require-self-hosted.shs",
               "src/os/kernel/arch/riscv32/linker.ld", f"{FIRMWARE}/logic*.spl"]
    command(["git", "diff", "--exit-code", revision, "--", *tracked], stdout=subprocess.DEVNULL)
    command(["git", "ls-files", "--error-unmatch", "--", *tracked], stdout=subprocess.DEVNULL)
    untracked = command(["git", "ls-files", "--others", "--", tracked[-1]], capture_output=True)
    require(not untracked.stdout, "untracked logic inputs could alter the firmware generator")
    require(Path(args.linker).is_absolute(), "ld.lld authority must use an absolute path")
    local = {key: pinned(Path(getattr(args, key)), getattr(args, key + "_sha"))
             for key in ("compiler", "runner", "writer", "template", "tools", "snapshot", "linker")}
    source = args.source.resolve(strict=True)
    require(args.work.is_absolute() and not args.work.exists(), "managed work root must be fresh and absolute")
    require(not args.output.exists() and not args.output.is_symlink(), "object destination already exists")
    work = args.work
    work.mkdir()
    stage = work / "source"
    (stage / ENTRY.parent).mkdir(parents=True)
    require((source / ENTRY.name).is_file(), "generated firmware entry is missing")
    generated = {path.name: sha(path) for path in source.glob("*.spl")}
    require(all(re.fullmatch(r"(?:nvme_fw_minimal_root|logic[A-Za-z0-9_]*)\.spl", name)
                for name in generated), "unexpected generated firmware source name")
    for name, digest in generated.items():
        destination = stage / ENTRY.parent / name
        shutil.copyfile(source / name, destination)
        pinned(destination, digest)
    (stage / SCRIPT).parent.mkdir(parents=True)
    shutil.copyfile(workspace / SCRIPT, stage / SCRIPT)
    compiler_relative = "simple.exe" if os.name == "nt" else "simple"
    shutil.copyfile(local["compiler"], stage / compiler_relative)
    inventory = sorted(path.relative_to(stage).as_posix() for path in stage.rglob("*") if path.is_file())
    (stage / "inputs.txt").write_text("\n".join(inventory) + "\n", encoding="utf-8", newline="\n")
    (stage / "links.txt").touch()
    manifest = work / "job.sdn"
    state, published = work / "state", work / "published"
    state.mkdir()
    published.mkdir()
    worker_args = [SCRIPT, "worker", "--compiler", compiler_relative, "--compiler-sha", args.compiler_sha,
                   "--runtime", str(Path(args.runtime).absolute())]
    for key in ("tools", "snapshot", "linker"):
        worker_args.extend(("--" + key, str(local[key]), "--" + key + "-sha", getattr(args, key + "_sha")))
    command([local["writer"], "--job-from-inventory", local["template"], sys.executable,
             stage, TASK, "native", BUNDLE, "inputs.txt", "--memory-limit-bytes", str(args.memory_bytes),
             "--links-inventory", "links.txt", "--work-timeout-ms", str(args.timeout_seconds * 1000),
             "--manifest", manifest, "--", *worker_args])
    options = ["--manifest", manifest, "--state", state, "--source-root", stage, "--output-root", published]
    command([local["runner"], "run", *options])
    verification = command([local["runner"], "verify", *options], capture_output=True).stdout
    (work / "verify.log").write_bytes(verification)
    require(verification.splitlines().count(b"builder: verified tasks=1") == 1,
            "BuildRunner did not verify the one-task manifest")
    bundle = regular(published / BUNDLE)
    receipt = state / "receipts" / f"{TASK}.sdn"
    verify_receipt(receipt, bundle)
    with zipfile.ZipFile(bundle) as archive:
        require(archive.namelist() == [OBJECT, LOG], "unexpected compiled bundle layout")
        obj, log = archive.read(OBJECT), archive.read(LOG)
    verify_elf(obj)
    compiler_receipt(log)
    (work / LOG).write_bytes(log)
    for key, path in local.items():
        pinned(path, getattr(args, key + "_sha"))
    command(["git", "diff", "--exit-code", revision, "--", *tracked], stdout=subprocess.DEVNULL)
    require(generated == {path.name: sha(path) for path in source.glob("*.spl")},
            "generated source changed while the managed task ran")
    fields = [f'recipe_source_sha: "{revision}"', f'target: "{TARGET}"', 'backend: "llvm"',
              f'section_limit: "{args.section_limit}"', f'real_sections: {args.real_sections}',
              *(f'{key}_sha256: "{getattr(args, key + "_sha")}"' for key in local),
              f'manifest_sha256: "{sha(manifest)}"', f'receipt_sha256: "{sha(receipt)}"',
              f'object_sha256: "{hashlib.sha256(obj).hexdigest()}"', 'generated_sources:',
              *(f'  "firmware/{name}": "{digest}"' for name, digest in sorted(generated.items()))]
    (work / "qualification.sdn").write_text("\n".join(fields) + "\n", encoding="utf-8")
    with args.output.open("xb") as stream:
        stream.write(obj)
    print(f"managed RV32 object verified: {work}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="mode", required=True)
    linked = subparsers.add_parser("verify-linked")
    linked.add_argument("elf", type=Path)
    linked.add_argument("evidence", type=Path)
    for mode in ("worker", "qualify"):
        subparser = subparsers.add_parser(mode)
        subparser.add_argument("--runtime", required=True)
        pins = ("compiler", "tools", "snapshot", "linker")
        if mode == "qualify":
            pins += ("runner", "writer", "template")
            for field in ("source", "work", "output"):
                subparser.add_argument("--" + field, required=True, type=Path)
            subparser.add_argument("--timeout-seconds", required=True, type=int)
            subparser.add_argument("--memory-bytes", required=True, type=int)
            subparser.add_argument("--section-limit", default="")
            subparser.add_argument("--real-sections", type=int, choices=(0, 1), default=0)
        for field in pins:
            subparser.add_argument("--" + field, required=True)
            subparser.add_argument("--" + field + "-sha", required=True)
    args = parser.parse_args()
    try:
        if args.mode == "verify-linked":
            elf = regular(args.elf).read_bytes()
            verify_elf(elf, expected_kind=2)
            with args.evidence.open("x", encoding="utf-8") as stream:
                stream.write(f'linked_elf_sha256: "{hashlib.sha256(elf).hexdigest()}"\n')
        elif args.mode == "worker":
            worker(args)
        else:
            require(0 < args.timeout_seconds <= 3600 and args.memory_bytes > 0,
                    "positive memory and 1–3600 s work budgets are required")
            require(re.fullmatch(r"[0-9]*", args.section_limit), "invalid firmware section limit")
            qualify(args)
    except (OSError, ValueError, subprocess.CalledProcessError, zipfile.BadZipFile) as error:
        parser.exit(1, f"managed RV32 firmware: {error}\n")


if __name__ == "__main__":
    main()
