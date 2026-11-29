#!/usr/bin/env python3
"""Admit explicit diagnostic seed/cache inputs, never a compiler phase.

The reviewed plan is a strict flat SDN record (quoted text or decimal integers).
The compiler, not this collector, validates content-addressed cache reuse.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import stat
import struct
import subprocess
import sys
import zipfile

COMMAND_LOG_ROOT = None
COMMAND_INDEX = 0
V2_SOURCES = {
    "product_ir_writer": "src/compiler/70.backend/backend/llvm_backend_tools.spl",
    "product_tldr_planner": "src/compiler/80.driver/driver_unit_tldr_imports_v1.spl",
    "product_tldr_sections": "src/compiler/80.driver/cache/module_tldr_sections_v1.spl",
    "product_tldr_summary": "src/compiler/80.driver/cache/tldr_summary_v1.spl",
    "regression_tldr_admission": "test/01_unit/compiler/driver/unit_tldr_metadata_admission_spec.spl",
    "regression_tldr_lexical": "test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def record(path, fields):
    path.write_text("".join(f"{key}: {json.dumps(value)}\n" for key, value in fields.items()), encoding="utf-8")


def command_evidence(command, result, cwd, timed_out=False):
    global COMMAND_INDEX
    if COMMAND_LOG_ROOT is None:
        return
    COMMAND_INDEX += 1
    fields = {"argv": list(map(str, command)), "cwd": str(cwd),
              "exit_status": getattr(result, "returncode", None), "timed_out": timed_out}
    for name in ("stdout", "stderr"):
        body = getattr(result, name, None) or b""
        if isinstance(body, str):
            body = body.encode("utf-8")
        fields[name + "_bytes"] = len(body)
        fields[name + "_sha256"] = hashlib.sha256(body).hexdigest()
        fields[name + "_head_hex"] = body[:2048].hex()
        fields[name + "_tail_hex"] = body[-2048:].hex()
    record(COMMAND_LOG_ROOT / f"{COMMAND_INDEX:03d}.sdn", fields)


def read_plan(path):
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        match = re.fullmatch(r'([a-z][a-z0-9_]*): ("(?:[^"\\]|\\.)*"|[0-9]+)', line)
        require(match is not None, "plan must be a flat SDN text/integer record")
        key, raw = match.groups()
        require(key not in result, "duplicate plan field")
        result[key] = json.loads(raw)
    expected = {"schema", "platform", "threads", "origin_run", "origin_job", "origin_job_name",
                "origin_workflow", "origin_artifact", "origin_artifact_name", "origin_artifact_digest",
                "origin_source", "producer_sha256", "expected_new_src_tree", "expected_config_blob",
                "changed_source_path", "cache_scope", "object_count"}
    if result.get("platform") == "windows-x86_64":
        expected |= {"runtime_archive_sha256", "runtime_retention_sha256", "runtime_toolchain_sha256"}
    v2 = result.get("schema") == "ladder-diagnostic-seed-continuation-v2"
    if v2:
        expected.remove("changed_source_path")
        expected.add("expected_rust_tree")
        expected |= {category + suffix for category in V2_SOURCES for suffix in ("_path", "_blob")}
        if result.get("platform") == "windows-x86_64":
            expected |= {"sdk_package_sha256", "sdk_libunwind_sha256"}
    require(set(result) == expected, "missing or unknown plan fields")
    require(v2 or result["schema"] == "ladder-diagnostic-seed-continuation-v1", "unsupported plan schema")
    require(result["platform"] in ("linux-x86_64", "windows-x86_64"), "diagnostic route supports Linux or Windows GNU x86-64 only")
    for key in ("origin_run", "origin_job", "origin_workflow", "origin_artifact", "threads", "object_count"):
        require(type(result[key]) is int and result[key] > 0, "invalid numeric plan identity")
    for key in ("origin_source", "expected_new_src_tree", "expected_config_blob"):
        require(re.fullmatch("[0-9a-f]{40}", result[key]) is not None, "invalid Git plan identity")
    require(re.fullmatch("[0-9a-f]{64}", result["producer_sha256"]) is not None, "invalid producer hash")
    for key in ("runtime_archive_sha256", "runtime_retention_sha256", "runtime_toolchain_sha256"):
        if key in result:
            require(re.fullmatch("[0-9a-f]{64}", result[key]) is not None, "invalid retained runtime hash")
    require(re.fullmatch("sha256:[0-9a-f]{64}", result["origin_artifact_digest"]) is not None, "missing artifact digest")
    require(re.fullmatch("scope-[0-9a-f]{16}", result["cache_scope"]) is not None, "invalid cache scope")
    if v2:
        if result["platform"] == "windows-x86_64":
            require(result["sdk_package_sha256"] == "e3ad77d117a4bea19a7a3b333341824d79a5a371004a10e25b8504e7b3047666", "unreviewed SDK package pin")
            require(result["sdk_libunwind_sha256"] == "5de310284e361c8d10a92e0a18f8b17d2d5a0de1d091d9e3c0b92d86f9f6c7c2", "unreviewed SDK DLL pin")
        for category, source in V2_SOURCES.items():
            require(result[category + "_path"] == source, "incorrect reviewed source category/path")
            require(re.fullmatch("[0-9a-f]{40}", result[category + "_blob"]) is not None, "invalid reviewed source blob")
        require(re.fullmatch("[0-9a-f]{40}", result["expected_rust_tree"]) is not None, "invalid reviewed Rust tree")
    else:
        require(result["changed_source_path"] == "src/compiler/70.backend/backend/llvm_backend_tools.spl",
                "plan must pin the reviewed IR-writer source repair")
    return result


def run(command, cwd, timeout=60):
    try:
        result = subprocess.run(command, cwd=cwd, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        command_evidence(command, error, cwd, timed_out=True)
        raise
    command_evidence(command, result, cwd)
    if result.returncode != 0:
        # Local Git/Perl diagnostics contain the failed owner/path, not tokens.
        # Preserve bounded details in the canonical step log instead of losing
        # the actual controller error behind an exit number.
        detail = (result.stderr.decode("utf-8", errors="replace")[-2048:]
                  if Path(command[0]).stem.lower() in ("git", "perl") else "")
        raise RuntimeError(f"{command[0]} operation failed with exit {result.returncode}: {detail}")
    return result.stdout.decode("utf-8").strip()


def private_destination(path, workspace):
    require(path.is_absolute(), "destinations must be absolute")
    require(path.resolve(strict=False).is_relative_to(workspace), "destination escapes workspace")
    for parent in (path, *path.parents):
        if parent == workspace:
            break
        require(not parent.is_symlink(), "destination has a symlink parent")
    require(not path.exists() and not path.is_symlink(), "refusing to overwrite prior evidence or cache")


def extract_verified_zip(archive, destination, expected_sha):
    require(digest(archive) == expected_sha.removeprefix("sha256:"), "actual artifact ZIP digest mismatch")
    with zipfile.ZipFile(archive) as bundle:
        members = bundle.infolist()
        require(len(members) <= 20000 and sum(member.file_size for member in members) <= 4 * 1024**3,
                "artifact extraction exceeds diagnostic bounds")
        seen = set()
        for member in members:
            name = member.filename
            require(name and "\\" not in name and not name.startswith("/") and ":" not in name
                    and ".." not in name.split("/"), "unsafe artifact ZIP path")
            mode = member.external_attr >> 16
            require(not mode or stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR), "nonregular artifact ZIP entry")
            key = name.rstrip("/").casefold()
            require(key not in seen, "duplicate/colliding artifact ZIP entry")
            seen.add(key)
            require((destination / name).resolve(strict=False).is_relative_to(destination), "artifact ZIP entry escapes root")
        destination.mkdir()
        for member in members:
            target = destination / member.filename
            if member.is_dir():
                target.mkdir(parents=True, exist_ok=True)
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                with bundle.open(member) as source, target.open("xb") as output:
                    shutil.copyfileobj(source, output)


def materialized_source_binding(workspace, receipt, revision, git_read):
    require(not receipt.is_symlink(), "materialization receipt must not be symlinked")
    receipt = receipt.resolve(strict=True)
    require(receipt.is_relative_to(workspace) and receipt.stat().st_size <= 1024 * 1024, "invalid materialization receipt")
    reader_path = workspace / "scripts/bootstrap/collect-windows-phase2-objects.py"
    require(git_read("hash-object", "--", str(reader_path)) == git_read("rev-parse", "HEAD:scripts/bootstrap/collect-windows-phase2-objects.py"),
            "materialization reader differs from HEAD")
    spec = importlib.util.spec_from_file_location("ladder_materialization_reader", reader_path)
    reader = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = reader
    spec.loader.exec_module(reader)
    receipt_sha, records = reader.parse_materialization(receipt, workspace, revision)
    perl = shutil.which("perl")
    require(perl is not None, "source alias owner requires Perl")
    run([perl, (workspace / "scripts/bootstrap/product-overlay.pl").as_posix(), "source-check", workspace.as_posix()], workspace)
    # The existing alias owner supplies exact permitted descendants. Also check
    # ignored physical SPL files, which ordinary Git status intentionally omits.
    catalog = run([perl, "-I" + (workspace / "scripts/bootstrap/lib").as_posix(), "-MBootstrapProductOverlay", "-e",
                   "print BootstrapProductOverlay::encoded(BootstrapProductOverlay::plan($ARGV[0],1));", workspace.as_posix()], workspace)
    ignored = git_read("ls-files", "--others", "--ignored", "--exclude-standard", "--", ":(glob)**/*.spl").splitlines()
    validate_ignored_sources(catalog, ignored)
    require(digest(receipt) == receipt_sha, "materialization receipt changed during binding")
    return receipt_sha


def validate_ignored_sources(catalog, ignored):
    permitted = {line.split("\t")[1] for line in catalog.splitlines()[1:] if line}
    require(all(not name.endswith(".spl") or name in permitted for name in ignored), "undeclared ignored physical source")


def check_ambient_runtime():
    require(os.environ.get("SIMPLE_RUNTIME_PATH", "") == "", "ambient SIMPLE_RUNTIME_PATH may override the pinned sibling runtime")


def check_source_delta(git_read, old, expected):
    changed = git_read("diff", "--name-only", old, "HEAD", "--", "src", "config/bootstrap.sdn", ":(glob)**/*.spl").splitlines()
    require(changed == [expected], "unreviewed source/config or outside-source SPL delta")


def check_v2_source_delta(git_read, plan):
    require(git_read("rev-parse", "HEAD:src") == plan["expected_new_src_tree"], "reviewed source subtree mismatch")
    require(git_read("rev-parse", "HEAD:config/bootstrap.sdn") == plan["expected_config_blob"], "config mismatch")
    changed = git_read("diff", "--name-only", plan["origin_source"], "HEAD", "--", "src", "config", ":(glob)**/*.spl").splitlines()
    require(sorted(changed) == sorted(V2_SOURCES.values()), "V2 requires exactly the reviewed product and regression delta")
    for category, source in V2_SOURCES.items():
        require(git_read("cat-file", "-t", "HEAD:" + source) == "blob", "reviewed source must be a file blob")
        require(git_read("rev-parse", "HEAD:" + source) == plan[category + "_blob"], "reviewed source blob mismatch")
    require(git_read("cat-file", "-t", "HEAD:config/bootstrap.sdn") == "blob", "config must be a file blob")
    require(git_read("rev-parse", "HEAD:src/compiler_rust") == plan["expected_rust_tree"], "reviewed Rust tree mismatch")


def check_linux_sources(status, ignored):
    require(not status, "source must be clean")
    require(not ignored, "Linux has ignored physical SPL source")


def inspect_artifact(root, plan):
    require(root.is_dir() and not root.is_symlink(), "artifact root missing or symlinked")
    for item in root.rglob("*"):
        require(not item.is_symlink(), "artifact contains a symlink")
        require(item.is_file() or item.is_dir(), "artifact contains a nonregular input")
    windows = plan["platform"] == "windows-x86_64"
    seed = root / ("producer/simple.exe" if windows else "producer/simple")
    require(seed.is_file() and digest(seed) == plan["producer_sha256"], "retained seed identity mismatch")
    with seed.open("rb") as stream:
        header = stream.read(20)
    if windows:
        verify_windows_image(seed)
    else:
        require(header[:6] == b"\x7fELF\x02\x01" and int.from_bytes(header[16:18], "little") in (2, 3)
                and int.from_bytes(header[18:20], "little") == 62,
                "retained producer must be a real Linux x86-64 ELF")
    evidence = root / "evidence"
    require((evidence / "source-revision.txt").read_text().strip() == plan["origin_source"], "artifact source mismatch")
    for name in ("attempt.sdn", "seed-native-failure.sdn"):
        body = (evidence / name).read_text()
        for line in ("role: seed-native", "exit_status: 1", f"platform: {plan['platform']}",
                     f"source_revision: {plan['origin_source']}", f"seed_threads: {plan['threads']}", "admission: none"):
            require(line in body.splitlines(), "origin seed failure receipt mismatch")
    preflight = dict(line.split("=", 1) for line in (evidence / "seed-preflight.env").read_text().splitlines() if "=" in line)
    require(preflight.get("status") == "pass" and preflight.get("seed_sha256") == plan["producer_sha256"]
            and preflight.get("git_head") == plan["origin_source"], "origin seed preflight mismatch")
    cache = root / "cache/seed-phase1"
    require([p.name for p in cache.iterdir()] == [plan["cache_scope"]], "unexpected cache scope inventory")
    scoped = cache / plan["cache_scope"]
    require({p.name for p in scoped.iterdir()} == {".cache_scope", "objects"}, "unexpected scoped cache inventory")
    require((scoped / ".cache_scope").read_text() == "lane=default\n", "cache lane mismatch")
    objects = sorted((scoped / "objects").iterdir())
    require(len(objects) == plan["object_count"], "retained object inventory mismatch")
    rows = []
    unsupported = []
    for obj in objects:
        require(obj.is_file() and re.fullmatch("[0-9a-f]{16}\\.o", obj.name) is not None, "invalid cached object name")
        with obj.open("rb") as stream:
            head = stream.read(20)
        role = "reusable-native-object-input"
        if windows:
            require(head[:2] == b"\x64\x86" and head[16:18] == b"\x00\x00",
                    "invalid cached AMD64 COFF object")
            if int.from_bytes(head[2:4], "little") == 0:
                inspect_declaration_container(obj)
                unsupported.append(obj.name)
                role = "unsupported-declaration-container"
        else:
            require(head[:6] == b"\x7fELF\x02\x01" and head[16:20] == b"\x01\x00\x3e\x00", "invalid cached ELF object")
        rows.append((obj.relative_to(cache).as_posix(), obj.stat().st_size, digest(obj), role))
    if windows:
        verify_windows_objects(scoped / "objects", unsupported)
    return seed, cache, rows


def inspect_declaration_container(path):
    """Recognize bounded, definition-free COFF only for quarantine, never code."""
    body = path.read_bytes()
    require(len(body) >= 20, "truncated declaration cache container")
    machine, sections, _, pointer, count, optional, _ = struct.unpack_from("<HHIIIHH", body)
    require(machine == 0x8664 and sections == 0 and optional == 0 and pointer >= 20 and count > 0,
            "unsupported declaration cache header")
    symbols_end = pointer + count * 18
    require(symbols_end + 4 <= len(body), "declaration symbol table outside file")
    string_size = struct.unpack_from("<I", body, symbols_end)[0]
    require(string_size >= 4 and symbols_end + string_size <= len(body), "declaration string table outside file")
    index = 0
    while index < count:
        offset = pointer + index * 18
        value, section, kind, storage, auxiliary = struct.unpack_from("<IhHBB", body, offset + 8)
        require(index + auxiliary < count, "declaration auxiliary records outside table")
        external = section == 0 and storage == 2 and value == 0 and kind in (0, 32) and auxiliary == 0
        debug_file = section == -2 and storage == 103 and value == 0 and kind == 0
        require(external or debug_file, "declaration container has definitions/common/unknown symbols")
        name = body[offset:offset + 8]
        if name[:4] == b"\0\0\0\0":
            name_offset = struct.unpack_from("<I", name, 4)[0]
            require(4 <= name_offset < string_size and
                    body.find(b"\0", symbols_end + name_offset, symbols_end + string_size) >= 0,
                    "declaration symbol name outside string table")
        index += 1 + auxiliary
    require(index == count, "declaration symbol inventory mismatch")


def copy_reusable_cache(cache, destination, rows):
    """Preserve originals; only strict code inputs enter the private reuse dir."""
    markers = list(cache.glob("*/.cache_scope"))
    require(len(markers) == 1, "cache copy requires one original ownership marker")
    destination.mkdir(parents=True, exist_ok=False)
    for marker in markers:
        target = destination / marker.relative_to(cache)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(marker, target)
    copied = 0
    quarantined = 0
    for relative, _, sha, role in rows:
        if role == "unsupported-declaration-container":
            quarantined += 1
            continue
        require(role == "reusable-native-object-input", "unknown cache input role")
        target = destination / relative
        require(target.resolve(strict=False).is_relative_to(destination.resolve()), "cache copy escapes destination")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(cache / relative, target)
        require(digest(target) == sha, "private cache copy differs from retained input")
        copied += 1
    return copied, quarantined


def verify_windows_image(seed):
    perl = shutil.which("perl")
    require(perl is not None, "strict Windows native image owner requires Perl")
    library = Path(__file__).resolve().parent
    run([perl, "-I" + library.as_posix(), "-MBootstrapNativeImage=verify_native_image", "-e",
         "verify_native_image($ARGV[0], 'Windows_NT', 'x86_64');", seed.as_posix()], library)


def verify_windows_objects(directory, unsupported=()):
    perl = shutil.which("perl")
    require(perl is not None, "strict Windows object owner requires Perl")
    library = Path(__file__).resolve().parent
    # One bounded owner invocation avoids a subprocess per object and avoids
    # exceeding Windows' command-line length with the retained inventory.
    require(all(re.fullmatch("[0-9a-f]{16}\\.o", name) is not None for name in unsupported), "invalid quarantined cache key")
    code = ('my $d = shift; my %q = map {$_ => 1} @ARGV; opendir(my $h, $d) or die "object directory unavailable"; '
            'for my $n (sort readdir($h)) { next if $n eq "." or $n eq ".."; '
            'next if $q{$n}; '
            'verify_native_object("$d/$n", "x86_64-pc-windows-gnu"); } closedir($h);')
    run([perl, "-I" + library.as_posix(), "-MBootstrapNativeImage=verify_native_object", "-e", code,
         directory.as_posix(), *unsupported], library)


def inspect_windows_sdk(plan, git_read, root_text):
    # Git Bash converts argv paths, but does not convert environment values.
    match = re.match(r"^/([A-Za-z])/(.*)$", root_text)
    if match:
        root_text = match[1] + ":/" + match[2]
    root = Path(root_text)
    require(root_text and root.is_absolute(), "canonical SDK root must be absolute")
    root = root.resolve(strict=True)
    name = "llvm-mingw-20260922-ucrt-x86_64"
    require(root.name == name, "unexpected canonical SDK root")
    source = git_read("show", "HEAD:scripts/setup/bootstrap-prereqs.shs")
    require(re.findall(r'^LLVM_MINGW_PIN_VERSION="([^"]+)"$', source, re.M) == ["20260922"], "SDK version source pin mismatch")
    require(re.findall(r'^LLVM_MINGW_PIN_SHA256="([^"]+)"$', source, re.M) == [plan["sdk_package_sha256"]], "SDK package source pin mismatch")
    archive = root.parent / "downloads" / (name + ".zip")
    dll = root / "bin/libunwind.dll"
    require(archive.is_file() and not archive.is_symlink() and dll.is_file() and not dll.is_symlink(), "canonical SDK ZIP or DLL missing")
    require(digest(archive) == plan["sdk_package_sha256"], "actual SDK ZIP hash mismatch")
    member = name + "/bin/libunwind.dll"
    with zipfile.ZipFile(archive) as package:
        entries = [entry for entry in package.infolist() if entry.filename == member]
        require(len(entries) == 1 and 64 <= entries[0].file_size <= 1048576, "SDK x64 DLL entry missing, duplicated or oversized")
        with package.open(entries[0]) as stream:
            body = stream.read(1048577)
    require(len(body) == entries[0].file_size and len(body) == dll.stat().st_size, "SDK DLL extent mismatch")
    require(hashlib.sha256(body).hexdigest() == plan["sdk_libunwind_sha256"] and dll.read_bytes() == body, "SDK DLL package bytes mismatch")
    require(body[:2] == b"MZ", "SDK DLL is not PE")
    pe = struct.unpack_from("<I", body, 0x3c)[0]
    require(pe <= len(body) - 26 and body[pe:pe + 4] == b"PE\0\0", "invalid SDK PE header")
    machine, = struct.unpack_from("<H", body, pe + 4)
    flags, magic = struct.unpack_from("<HH", body, pe + 22)
    require(machine == 0x8664 and magic == 0x20b and flags & 0x2000, "SDK DLL must be PE32+ AMD64 DLL")
    return {"sdk_root": str(root), "sdk_zip": str(archive), "sdk_zip_sha256": digest(archive),
            "dll_path": str(dll), "dll_zip_entry": member, "dll_sha256": hashlib.sha256(body).hexdigest(),
            "dll_bytes": len(body), "machine": "AMD64", "loaded_module_identity": "NOT_OBSERVED"}


def inspect_windows_runtime(root, plan, workspace):
    runtime = root / "producer/runtime"
    require(digest(runtime / "retention.sdn") == plan["runtime_retention_sha256"], "runtime retention record mismatch")
    require(digest(runtime / "toolchain.txt") == plan["runtime_toolchain_sha256"], "retained toolchain identity mismatch")
    fields = {}
    for line in (runtime / "retention.sdn").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        key, value = line.split(": ", 1)
        require(key not in fields, "duplicate runtime retention field")
        fields[key] = json.loads(value) if value.startswith('"') else value
    require(fields.get("schema") == "phase-ladder-cargo-runtime-retention-v1" and fields.get("status") == "complete"
            and fields.get("retention_complete") == "true" and fields.get("source_revision") == plan["origin_source"]
            and fields.get("producer_sha256") == plan["producer_sha256"]
            and fields.get("environment_SIMPLE_WINDOWS_ABI") == "gnu", "runtime retention contract mismatch")
    retained = []
    count = int(fields["file_count"])
    require(1 <= count <= 64, "runtime inventory count exceeds bound")
    for index in range(count):
        relative = fields[f"file_{index}_relative"]
        require(re.fullmatch(r"[A-Za-z0-9_./-]+", relative) is not None
                and not relative.startswith("/") and ".." not in relative.split("/"), "unsafe retained runtime path")
        path = runtime / relative
        require(path.is_file() and not path.is_symlink() and digest(path) == fields[f"file_{index}_sha256"], "runtime file identity mismatch")
        if relative.startswith("cargo-inputs/"):
            require(digest(workspace / "src/compiler_rust" / relative.removeprefix("cargo-inputs/")) == digest(path),
                    "retained Cargo input differs from checkout")
        retained.append(path)
    expected_files = {"retention.sdn", "toolchain.txt"} | {p.relative_to(runtime).as_posix() for p in retained}
    require({p.relative_to(runtime).as_posix() for p in runtime.rglob("*") if p.is_file()} == expected_files,
            "unlisted retained runtime file")
    archive = runtime / "libsimple_native_all.a"
    require(digest(archive) == plan["runtime_archive_sha256"], "runtime archive plan mismatch")
    with archive.open("rb") as stream:
        require(stream.read(8) == b"!<arch>\n", "runtime is not an archive")
    siblings = [p.name.casefold() for p in retained if p.suffix.lower() in (".a", ".lib", ".dll")]
    require(len(siblings) == len(set(siblings)), "runtime sibling basename collision")
    return runtime, retained


def verify_origin(plan, origin, job, artifact):
    require(origin["id"] == plan["origin_run"] and origin["head_sha"] == plan["origin_source"]
            and origin["workflow_id"] == plan["origin_workflow"],
            "origin run mismatch")
    # A failed Linux job is sufficient; its independent Windows sibling may
    # still be live. Never require or infer a whole-run successful conclusion.
    require(job["id"] == plan["origin_job"] and job["run_id"] == plan["origin_run"] and job["name"] == plan["origin_job_name"]
            and job["status"] == "completed" and job["conclusion"] == "failure", "origin job must be the pinned failed job")
    require(artifact["id"] == plan["origin_artifact"] and artifact["name"] == plan["origin_artifact_name"] and not artifact["expired"]
            and artifact["workflow_run"]["id"] == plan["origin_run"]
            and artifact["workflow_run"]["head_sha"] == plan["origin_source"]
            and artifact["digest"] == plan["origin_artifact_digest"], "origin artifact mismatch")


def admit(args):
    global COMMAND_LOG_ROOT, COMMAND_INDEX
    workspace = args.workspace.resolve(strict=True)
    plan_path = args.plan.resolve(strict=True)
    require(plan_path.is_relative_to(workspace) and not args.plan.is_symlink(), "plan must belong to checkout")
    # Establish a contained, exclusively owned evidence destination before any
    # local source/history command, including commands that can fail early.
    for destination in (args.producer_destination, args.cache_destination, args.evidence):
        private_destination(destination, workspace)
    args.evidence.mkdir(parents=True)
    COMMAND_LOG_ROOT = args.evidence / "commands"
    COMMAND_LOG_ROOT.mkdir()
    COMMAND_INDEX = 0
    plan = read_plan(plan_path)
    check_ambient_runtime()
    require(args.platform == plan["platform"] and args.threads == plan["threads"], "invocation differs from reviewed plan")
    if args.platform == "windows-x86_64":
        require(os.name == "nt" and os.environ.get("SIMPLE_WINDOWS_ABI") == "gnu", "Windows GNU requires native Windows Python and GNU ABI")
    require(os.environ.get("SIMPLE_CACHE_SCOPE", "").strip() in ("", "default"), "retained cache belongs to default lane")
    git = shutil.which("git")
    gh = shutil.which("gh")
    require(git is not None and gh is not None, "git and gh are required")
    def git_read(*argv):
        return run([git, *argv], workspace)
    relative_plan = plan_path.relative_to(workspace).as_posix()
    require(git_read("ls-files", "--error-unmatch", relative_plan) == relative_plan, "plan must be committed")
    require(not git_read("status", "--porcelain", "--untracked-files=all", "--", "config/bootstrap.sdn", relative_plan),
            "config/plan must be clean")
    materialization_sha = None
    if args.platform == "windows-x86_64":
        require(args.materialization_receipt is not None, "Windows continuation requires materialization receipt")
        materialization_sha = materialized_source_binding(workspace, args.materialization_receipt, git_read("rev-parse", "HEAD"), git_read)
    else:
        check_linux_sources(git_read("status", "--porcelain", "--untracked-files=all", "--", "src", ":(glob)**/*.spl"),
                            git_read("ls-files", "--others", "--ignored", "--exclude-standard", "--", ":(glob)**/*.spl"))
    require(git_read("rev-parse", "HEAD:src") == plan["expected_new_src_tree"], "reviewed source subtree mismatch")
    require(git_read("rev-parse", "HEAD:config/bootstrap.sdn") == plan["expected_config_blob"], "config mismatch")
    old = plan["origin_source"]
    git_read("merge-base", "--is-ancestor", old, "HEAD")
    require(git_read("rev-parse", old + ":src/compiler_rust") == git_read("rev-parse", "HEAD:src/compiler_rust"),
            "retained seed source changed")
    if plan["schema"] == "ladder-diagnostic-seed-continuation-v2":
        check_v2_source_delta(git_read, plan)
    else:
        check_source_delta(git_read, old, plan["changed_source_path"])
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    require(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo) is not None, "repository identity missing")
    def api(endpoint):
        return json.loads(run([gh, "api", f"repos/{repo}/{endpoint}"], workspace))
    origin = api(f"actions/runs/{plan['origin_run']}")
    job = api(f"actions/jobs/{plan['origin_job']}")
    artifact = api(f"actions/artifacts/{plan['origin_artifact']}")
    verify_origin(plan, origin, job, artifact)
    downloaded = args.evidence / "origin-artifact"
    archive = args.evidence / "origin-artifact.zip"
    with archive.open("xb") as output:
        result = subprocess.run([gh, "api", "--allow-escape-sequences", f"repos/{repo}/actions/artifacts/{plan['origin_artifact']}/zip"],
                                cwd=workspace, stdout=output, stderr=subprocess.PIPE, timeout=300)
    record(args.evidence / "zip-download.sdn", {"exit_status": result.returncode, "stdout_zip_bytes": archive.stat().st_size,
           "stdout_zip_sha256": digest(archive), "stderr_bytes": len(result.stderr),
           "stderr_sha256": hashlib.sha256(result.stderr).hexdigest(),
           "stderr_head_hex": result.stderr[:2048].hex(), "stderr_tail_hex": result.stderr[-2048:].hex()})
    require(result.returncode == 0, "exact artifact ZIP download failed")
    extract_verified_zip(archive, downloaded, plan["origin_artifact_digest"])
    seed, cache, rows = inspect_artifact(downloaded, plan)
    retained_runtime = inspect_windows_runtime(downloaded, plan, workspace) if args.platform == "windows-x86_64" else None
    if args.platform == "windows-x86_64" and plan["schema"] == "ladder-diagnostic-seed-continuation-v2":
        record(args.evidence / "sdk-dependency.sdn", inspect_windows_sdk(plan, git_read, os.environ.get("SIMPLE_MINGW_ROOT", "")))
    args.producer_destination.parent.mkdir(parents=True, exist_ok=True)
    args.cache_destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(seed, args.producer_destination)
    args.producer_destination.chmod(0o555)
    copied_objects, quarantined_entries = copy_reusable_cache(cache, args.cache_destination, rows)
    if retained_runtime:
        runtime, files = retained_runtime
        shutil.copytree(runtime, args.producer_destination.parent / "runtime")
        # Preserve the canonical seed-sibling lookup, including any DLLs named
        # by the immutable retention inventory. Cargo inputs remain evidence.
        for path in files:
            if path.suffix.lower() in (".a", ".lib", ".dll"):
                shutil.copy2(path, args.producer_destination.parent / path.name)
    require(digest(args.producer_destination) == plan["producer_sha256"], "private producer copy mismatch")
    with (args.evidence / "retained-objects.sdn").open("w", encoding="utf-8") as stream:
        stream.write("objects:\n")
        for path, size, sha, role in rows:
            stream.write(f"  - path: {json.dumps(path)}\n    bytes: {size}\n    sha256: {json.dumps(sha)}\n    cache_input_role: {json.dumps(role)}\n")
    record(args.evidence / "cache-input-selection.sdn", {"original_entries_preserved": len(rows),
           "reusable_native_object_inputs_copied": copied_objects, "unsupported_declaration_entries_quarantined": quarantined_entries,
           "quarantined_originals": str(downloaded / "cache/seed-phase1"),
           "quarantined_entries_are_module_passes": False, "source_module_exclusions": False,
           "rebuild_policy": "canonical compiler processes complete original source inventory; absent cache entries rebuild normally"})
    record(args.evidence / "admission.sdn", {"status": "DIAGNOSTIC_UNADMITTED", "origin_run": plan["origin_run"],
           "origin_job": plan["origin_job"], "origin_artifact": plan["origin_artifact"], "origin_source": old,
           "current_source": git_read("rev-parse", "HEAD"), "src_tree": plan["expected_new_src_tree"],
           "producer_sha256": plan["producer_sha256"], "retained_objects": len(rows),
           "cache_objects_copied": copied_objects, "unsupported_cache_entries_quarantined": quarantined_entries,
           "actual_artifact_zip_sha256": digest(archive), "materialization_sha256": materialization_sha,
           "cache_reuse_claimed": False, "runtime_bytes_preserved": retained_runtime is not None,
           "selected_link_runtime_identity": "not observed; canonical linker owner remains authoritative",
           "coverage": "diagnostic input collection only; canonical compiler validates reuse; no phase admission"})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--workspace", type=Path, required=True)
    parser.add_argument("--platform", required=True)
    parser.add_argument("--threads", type=int, required=True)
    parser.add_argument("--producer-destination", type=Path, required=True)
    parser.add_argument("--cache-destination", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--materialization-receipt", type=Path)
    try:
        admit(parser.parse_args())
    except Exception as error:
        if COMMAND_LOG_ROOT is not None:
            record(COMMAND_LOG_ROOT.parent / "refusal.sdn", {"status": "REFUSED", "cause_class": type(error).__name__,
                   "error": str(error)[:4096], "compiler_verdict": "none"})
        print(f"diagnostic seed continuation refused: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
