#!/usr/bin/env python3
"""Build six real MCPGDB entries and its invocation-scoped native bundle.

The caller must first qualify the pinned P3+ producer. Runtime input evidence
is a bounded owned-source pool/selection-owner snapshot, not archive admission.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ENTRIES = {"server": "main", "runner_debug": "debug_runner", "runner_exec": "debug_exec_runner",
           "runner_session": "debug_session_runner", "runner_state": "debug_state_runner",
           "runner_clangd": "clangd_runner"}
WINDOWS_OS_IMPORTS = frozenset(("advapi32.dll", "bcrypt.dll", "crypt32.dll", "dbghelp.dll", "gdi32.dll",
    "imm32.dll", "iphlpapi.dll", "kernel32.dll", "kernelbase.dll", "msvcrt.dll", "netapi32.dll", "ntdll.dll",
    "ole32.dll", "oleaut32.dll", "psapi.dll", "rpcrt4.dll", "secur32.dll", "shell32.dll", "shlwapi.dll",
    "ucrtbase.dll", "user32.dll", "userenv.dll", "version.dll", "winmm.dll", "ws2_32.dll"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def pin(path, expected):
    path = path.resolve(strict=True)
    require(path.is_file() and re.fullmatch("[0-9a-f]{64}", expected), "invalid file pin")
    require(digest(path) == expected, "file SHA mismatch: " + str(path))
    return path


def reject_windows_system_dependency(dependency, system_root):
    name = dependency.name.casefold()
    require(name not in WINDOWS_OS_IMPORTS and not name.startswith(("api-ms-win-", "ext-ms-win-")) and
            not (system_root / "System32" / dependency.name).exists(),
            "explicit GDB dependency may not impersonate an OS/KnownDLL/API-set provider")


def receipt(path):
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if "=" in line:
            key, value = line.split("=", 1)
            require(key not in result, "duplicate receipt field")
            result[key] = value
    return result


def bounded(root, evidence, name, argv, seconds, env, expected_status=0, cwd=None, child_environment=None):
    """Use the existing Windows Job/POSIX process-group collector unchanged."""
    common = {"output-parent": str(evidence), "log-leaf": name + ".log",
              "receipt-leaf": name + ".env", "max-bytes": "33554432",
              "timeout-seconds": str(seconds), "term-grace-seconds": "10"}
    descriptor = None
    if os.name == "nt":
        helper = root / "scripts/bootstrap/run-process-group-bounded-log-windows.py"
        command = [sys.executable, str(helper)]
        common.update({"helper-sha256": digest(helper), "root-exit-policy": "wait-job"})
    else:
        require(sys.platform.startswith("linux"), "bundle owner currently supports Windows/Linux")
        helper = root / "scripts/bootstrap/run-process-group-bounded-log.pl"
        descriptor = os.open(evidence, os.O_RDONLY | os.O_DIRECTORY)
        common["output-parent"] = f"/proc/{os.getpid()}/fd/{descriptor}"
        command = ["perl", helper.as_posix()]
    helper_sha = digest(helper)
    child_argv = list(map(str, argv))
    if child_environment is not None:
        # The host Python collector must not inherit a foreign PYTHONHOME.
        # Its existing clean-prefix parser supplies only the native child's env.
        child_argv = ["env", "-i", *(key + "=" + value for key, value in child_environment.items()), *child_argv]
        if os.name == "nt":
            common["command-environment"] = "clean-prefix"
    (evidence / (name + ".argv.sdn")).write_text("argv:\n" + "".join(
        "  - " + json.dumps(str(arg)) + "\n" for arg in argv), encoding="utf-8")
    try:
        run = subprocess.run([*command, *(f"--{key}={value}" for key, value in common.items()),
                              "--", *child_argv], cwd=root if cwd is None else cwd, env=env,
                             **({"pass_fds": (descriptor,)} if descriptor is not None else {}))
    finally:
        if descriptor is not None:
            os.close(descriptor)
    proof = receipt(evidence / (name + ".env"))
    require(run.returncode == expected_status and proof.get("status") == "complete" and
            proof.get("raw_status") == str(expected_status),
            name + " failed; retain native log/receipt")
    require(proof.get("log_sha256") == digest(evidence / (name + ".log")), name + " log SHA mismatch")
    require(digest(helper) == helper_sha, "bounded collector changed")
    if os.name == "nt":
        require(proof.get("native_exit_status") == str(expected_status) and proof.get("helper_sha256") == helper_sha,
                name + " native Windows receipt mismatch")


def source_pool(root):
    paths = subprocess.check_output(["git", "ls-files", "-z", "--", "src/runtime", "src/compiler",
                                    "src/app", "src/lib", "src/compositions/kernel_llvm_cranelift"], cwd=root).split(b"\0")
    files, rows, total = set(), [], 0
    for raw in paths:
        if not raw:
            continue
        relative = raw.decode("utf-8")
        # This is explicitly an owned-source pool, not a claim to cover external
        # headers or to select the final runtime archive's exact link closure.
        if relative.startswith("src/runtime/vendor/") or relative in (
                "src/runtime/miniaudio.h", "src/runtime/stb_image.h", "src/runtime/stb_truetype.h"):
            continue
        path = root / relative
        require(path.is_file(), "missing runtime pool input: " + relative)
        files.add(path)
    # Include real ignored materialized SPL aliases consumed by the loader,
    # rather than pretending Git's tracked path list is the complete input set.
    for relative in ("src/compiler", "src/app", "src/lib", "src/compositions/kernel_llvm_cranelift"):
        for path in (root / relative).rglob("*.spl"):
            require(path.resolve().is_relative_to(root.resolve()), "physical SPL source escapes checkout")
            if path.is_file():
                files.add(path)
    for path in sorted(files):
        require(path.resolve().is_relative_to(root.resolve()), "source pool input escapes checkout")
        total += path.stat().st_size
        require(len(rows) < 131072 and total <= 2147483648, "consumed source-pool bound exceeded")
        rows.append((path.relative_to(root).as_posix(), digest(path)))
    require(rows, "empty runtime source pool")
    return rows


def source_binding(root, revision, materialization, evidence, label, environment, provider_mode=False):
    require(re.fullmatch("[0-9a-f]{40}", revision), "source revision must be an immutable Git SHA")
    observed = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    require(observed == revision, "source HEAD differs from pinned revision")
    alias_sha = "not-Windows"
    if os.name == "nt":
        require(materialization is not None, "canonical Windows materialization receipt required")
        materialization = materialization.resolve(strict=True)
        require(materialization.stat().st_size <= 1048576, "materialization receipt exceeds bound")
        spec = importlib.util.spec_from_file_location("mcpgdb_materialization_reader",
            root / "scripts/bootstrap/collect-windows-phase2-objects.py")
        reader = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(reader)
        alias_sha, _ = reader.parse_materialization(materialization, root, revision)
    # Git/MSYS Perl's FindBin rejects native backslash script/root arguments.
    # Keep the existing process owner so an early refusal retains bounded output.
    bounded(root, evidence, label, ["perl", "-I", (root / "scripts/bootstrap/lib").as_posix(),
                                   (root / "scripts/bootstrap/product-overlay.pl").as_posix(),
                                   "source-check", root.as_posix()], 30, environment)
    owners = ["scripts/check/build-phase4-mcpgdb-bundle.py", "scripts/check/phase4-tool-binary-acceptance.py",
              "scripts/bootstrap/product-overlay.pl", "scripts/bootstrap/lib/BootstrapProductOverlay.pm",
              "scripts/bootstrap/collect-windows-phase2-objects.py"]
    if provider_mode:
        owners.append("scripts/check/phase4-gdb-provider.py")
    for relative in owners:
        expected = subprocess.check_output(["git", "rev-parse", "HEAD:" + relative], cwd=root, text=True).strip()
        actual = subprocess.check_output(["git", "hash-object", "--", relative], cwd=root, text=True).strip()
        require(expected == actual, "source guard/recipe bytes differ from pinned HEAD: " + relative)
    snapshot = source_pool(root)
    if os.name == "nt":
        require(digest(materialization) == alias_sha, "materialization receipt changed")
    tree = subprocess.check_output(["git", "rev-parse", "HEAD^{tree}"], cwd=root, text=True).strip()
    return {"revision": revision, "tree": tree, "materialization_sha256": alias_sha,
            "files": snapshot, "scope": "observed HEAD/materialized bytes; not formal native SCV admission"}


def windows_gdb_imports(root, evidence, rows, readobj, environment):
    """Bind static non-system PE imports; API sets remain explicit OS contracts."""
    provided = {path.name.casefold(): path for role, path in rows if role == "gdb" or role.startswith("dll_gdb_")}
    require(len(provided) == len(rows), "case-insensitive GDB filename collision")
    pending = list(provided.values())
    seen, imports = set(), []
    system = Path(os.environ["SystemRoot"]) / "System32"
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        require(len(seen) < 128, "GDB static import closure bound exceeded")
        seen.add(path)
        label = "gdb-imports-" + str(len(seen))
        bounded(root, evidence, label, [readobj, "--coff-imports", path], 60, environment)
        text = (evidence / (label + ".log")).read_text(encoding="utf-8", errors="replace")
        require("Format: COFF-" in text, "GDB import inspection did not identify PE/COFF")
        names = re.findall(r"(?im)^\s*Name:\s+([A-Za-z0-9_.+-]+\.dll)\s*$", text)
        require(path != dict(rows)["gdb"] or bool(names), "GDB executable import list was empty/unrecognized")
        for name in names:
            key = name.casefold()
            if key in provided:
                dependency = provided[key]
                imports.append((str(path), name, "explicit-pinned-file", digest(dependency)))
                pending.append(dependency)
            elif key.startswith(("api-ms-win-", "ext-ms-win-")):
                imports.append((str(path), name, "windows-api-set", "OS-contract"))
            else:
                dependency = system / name
                require(key in WINDOWS_OS_IMPORTS and dependency.is_file(),
                        "unresolved unpinned non-system GDB import: " + name)
                imports.append((str(path), name, "system32", digest(dependency)))
    (evidence / "gdb-static-imports.sdn").write_text(
        'scope: "static PE imports; dynamic modules and persistent debugging remain unqualified"\nimports:\n' + "".join(
            f"  - image: {json.dumps(image)}\n    name: {json.dumps(name)}\n    provider: {json.dumps(kind)}\n    sha256_or_contract: {json.dumps(value)}\n"
            for image, name, kind, value in imports), encoding="utf-8")


def restore_provider(root, manifest, manifest_sha, tree_sha, output):
    """Reuse the signed provider owner's verifier and preserve its full layout."""
    spec = importlib.util.spec_from_file_location("mcpgdb_gdb_provider", root / "scripts/check/phase4-gdb-provider.py")
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    manifest = pin(manifest, manifest_sha)
    data = reader.read_provider(manifest, manifest_sha, tree_sha)
    require(len(data["native_dlls"]) <= 114, "GDB closure exceeds native bundle row bound")
    destination = output / "gdb-provider"
    destination.mkdir()
    for row in data["files"]:
        source = reader.contained(manifest.parent, row["path"])
        copied = reader.contained(destination, row["path"])
        copied.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, copied)
    shutil.copy2(manifest, destination / "provider.sdn")
    reader.read_provider(destination / "provider.sdn", manifest_sha, tree_sha, root=destination)
    return reader, data, destination


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--compiler-sha256", required=True)
    parser.add_argument("--source-revision", required=True)
    parser.add_argument("--materialization-receipt", type=Path)
    parser.add_argument("--phase", type=int, choices=(3, 4), required=True)
    parser.add_argument("--gdb", type=Path)
    parser.add_argument("--gdb-sha256")
    parser.add_argument("--gdb-dll", action="append", default=[], metavar="SHA256=PATH")
    parser.add_argument("--gdb-provider-manifest", type=Path)
    parser.add_argument("--gdb-provider-manifest-sha256")
    parser.add_argument("--gdb-provider-tree-sha256")
    parser.add_argument("--readobj", type=Path)
    parser.add_argument("--readobj-sha256")
    parser.add_argument("--target", required=True)
    parser.add_argument("--abi", choices=("gnu", "msvc"), required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    compiler = pin(args.compiler, args.compiler_sha256)
    phase_files = [path for path in (compiler.parent / "PHASE", compiler.parent.parent / "PHASE") if path.is_file()]
    require(len(phase_files) == 1 and phase_files[0].read_text(encoding="ascii").strip() == str(args.phase),
            "producer PHASE file must uniquely match the caller's admitted P3+ phase")
    require(args.target in ("x86_64-pc-windows-gnu", "x86_64-pc-windows-msvc", "x86_64-unknown-linux-gnu"),
            "unsupported bundle target")
    require(args.abi == ("msvc" if args.target.endswith("-msvc") else "gnu"), "target/ABI mismatch")
    require((os.name == "nt") == ("windows" in args.target), "bundle target must execute on this host")
    require(len(args.gdb_dll) <= 114, "native manifest dependency bound exceeded")
    provider_mode = args.gdb_provider_manifest is not None
    if provider_mode:
        require(os.name == "nt" and args.gdb is None and args.gdb_sha256 is None and not args.gdb_dll,
                "provider manifest mode is Windows-only and excludes direct GDB/DLL inputs")
        require(args.gdb_provider_manifest_sha256 and args.gdb_provider_tree_sha256, "both provider pins required")
    else:
        require(args.gdb is not None and args.gdb_sha256 is not None and
                args.gdb_provider_manifest_sha256 is None and args.gdb_provider_tree_sha256 is None,
                "explicit GDB path/SHA or a fully pinned provider manifest is required")
    gdb = pin(args.gdb, args.gdb_sha256) if not provider_mode else None
    output = args.output.resolve()
    require(not output.exists(), "output already exists; preserve previous attempt")
    output.mkdir(parents=True)
    evidence = output / "evidence"
    evidence.mkdir()
    environment = os.environ.copy()
    before = source_binding(root, args.source_revision, args.materialization_receipt,
                            evidence, "source-before-overlay", environment, provider_mode)
    cc = environment.get("CC") or environment.get("SIMPLE_CC")
    require(bool(cc), "explicit target C compiler environment is required")
    cc_path = Path(shutil.which(cc) or cc).resolve(strict=True)
    require(cc_path.is_file(), "target C compiler is not a regular executable")
    cc_sha = digest(cc_path)
    environment.update(CC=str(cc_path), SIMPLE_CC=str(cc_path), SIMPLE_NO_STUB_FALLBACK="1",
                       SIMPLE_WINDOWS_ABI=args.abi, SIMPLE_LINKER_FLAVOR=args.abi,
                       SIMPLE_LIB=str(root / "src"), SIMPLE_PROJECT_ROOT=str(root))
    bounded(root, evidence, "target-cc-version", [cc_path, "--version"], 60, environment)
    rows, commands, build_failures = [], [], []
    # No ambient GDB discovery or implicit replacement. Explicit dependency bytes
    # are retained and bound; actual MI execution remains the acceptance boundary.
    provider_reader = provider_data = provider_root = None
    private = output / "private"
    private.mkdir()
    if provider_mode:
        provider_reader, provider_data, provider_root = restore_provider(root, args.gdb_provider_manifest,
            args.gdb_provider_manifest_sha256, args.gdb_provider_tree_sha256, output)
        copied_gdb = provider_reader.contained(provider_root, provider_data["gdb_relative"])
        gdb_dir = copied_gdb.parent
        rows.append(("gdb", copied_gdb))
        for index, relative in enumerate(provider_data["native_dlls"]):
            dependency = provider_reader.contained(provider_root, relative)
            reject_windows_system_dependency(dependency, Path(os.environ["SystemRoot"]))
            rows.append(("dll_gdb_" + str(index), dependency))
    else:
        gdb_dir = output / "gdb"
        gdb_dir.mkdir()
        copied_gdb = gdb_dir / gdb.name
        shutil.copy2(gdb, copied_gdb)
        require(digest(copied_gdb) == args.gdb_sha256, "copied GDB differs from its approved pin")
        rows.append(("gdb", copied_gdb))
        for index, item in enumerate(args.gdb_dll):
            expected, path = item.split("=", 1)
            dependency = pin(Path(path), expected)
            if os.name == "nt":
                reject_windows_system_dependency(dependency, Path(os.environ["SystemRoot"]))
            copied = gdb_dir / dependency.name
            require(not copied.exists(), "duplicate GDB dependency filename")
            shutil.copy2(dependency, copied)
            require(digest(copied) == expected, "copied GDB dependency differs from its approved pin")
            rows.append(("dll_gdb_" + str(index), copied))
    # Explicit native child env: no token dump or ambient Python/DLL lookup.
    provider_environment = {key: os.environ[key] for key in ("SystemRoot", "WINDIR", "OS") if key in os.environ}
    provider_environment.update(TMP=str(private), TEMP=str(private), TMPDIR=str(private))
    if os.name == "nt":
        require(args.readobj is not None and args.readobj_sha256 is not None, "Windows GDB requires explicit pinned readobj")
        readobj = pin(args.readobj, args.readobj_sha256)
        provider_environment["PATH"] = str(gdb_dir) + os.pathsep + str(Path(os.environ["SystemRoot"]) / "System32")
        if provider_mode:
            require(provider_data["environment.path_relative"] == provider_data["prefix_relative"] + "/bin" and
                    provider_data["environment.pythonhome_relative"] == provider_data["prefix_relative"] and
                    provider_data["environment.python_no_user_site"] == "1" and
                    provider_data["environment.python_dont_write_bytecode"] == "1" and
                    provider_data["environment.clear_pythonpath"] is True and
                    provider_data["environment.clear_pythonstartup"] is True, "provider portable environment contract mismatch")
            provider_environment.update(PYTHONHOME=str(provider_reader.contained(provider_root, provider_data["prefix_relative"])),
                                        PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1")
        windows_gdb_imports(root, evidence, rows, readobj, environment)
        require(digest(readobj) == args.readobj_sha256, "PE import tool changed")
    else:
        provider_environment["PATH"] = str(gdb_dir) + ":/usr/bin:/bin"
    bounded(root, evidence, "gdb-version", [copied_gdb, "--version"], 60, environment, cwd=private,
            child_environment=provider_environment)
    version = (evidence / "gdb-version.log").read_text(encoding="utf-8", errors="replace")
    require("GNU gdb" in version or "GNU GDB" in version, "real GDB version output missing")
    for role, stem in ENTRIES.items():
        entry = root / "src/app/mcpgdb" / (stem + ".spl")
        binary = output / (stem + (".exe" if "windows" in args.target else ""))
        cache = output / "cache" / role
        temporary = output / "tmp" / role
        temporary.mkdir(parents=True)
        command = [compiler, "native-build", "--source", "src/compositions/kernel_llvm_cranelift",
                   "--source", "src/compiler", "--source", "src/app", "--source", "src/lib",
                   "--source", "src/app/mcpgdb", "--entry-closure", "--entry", entry,
                   "--target", args.target, "--mode", "one-binary", "--runtime-bundle", "core-c-bootstrap",
                   "--threads", "2", "--cache-dir", cache, "--output", binary]
        commands.append([str(value) for value in command])
        local_env = dict(environment, TMPDIR=str(temporary), TMP=str(temporary), TEMP=str(temporary),
                         SIMPLE_FILE_WORKERS="1", SIMPLE_NATIVE_BUILD_CACHE_DIR=str(cache),
                         SIMPLE_FRONTEND_CACHE_DIR=str(cache / "frontend"),
                         SIMPLE_HIR_CACHE_DIR=str(cache / "hir"),
                         SIMPLE_RT_OBJ_CACHE_DIR=str(cache / "rt-obj"))
        (evidence / (role + ".cache-roots.sdn")).write_text(
            'schema: "mcpgdb-owned-cache-roots-v1"\n' + "".join(
                key.lower() + ": " + json.dumps(local_env[key]) + "\n" for key in
                ("SIMPLE_NATIVE_BUILD_CACHE_DIR", "SIMPLE_FRONTEND_CACHE_DIR", "SIMPLE_HIR_CACHE_DIR", "SIMPLE_RT_OBJ_CACHE_DIR")),
            encoding="utf-8")
        try:
            bounded(root, evidence, role, command, 2700, local_env)
            require(binary.is_file() and binary.stat().st_size > 0, "native output missing: " + role)
            with binary.open("rb") as stream:
                require(stream.read(4).startswith((b"MZ", b"\x7fELF")), "output is not a native executable")
        except Exception as failure:
            require(digest(compiler) == args.compiler_sha256, "producer changed during failed entry build")
            build_failures.append((role, str(failure)))
            continue
        require(digest(compiler) == args.compiler_sha256, "producer changed during bundle build")
        rows.append((role, binary))
        if role != "server":
            copied_entry = output / "entries" / entry.name
            copied_entry.parent.mkdir(exist_ok=True)
            shutil.copy2(entry, copied_entry)
            rows.append(("entry_" + role.removeprefix("runner_"), copied_entry))
    (evidence / "build-failures.sdn").write_text("failures:\n" + "".join(
        f"  - role: {json.dumps(role)}\n    error: {json.dumps(error)}\n" for role, error in build_failures), encoding="utf-8")
    require(not build_failures, "one or more native bundle entries failed; independent logs retained")
    require(source_binding(root, args.source_revision, args.materialization_receipt,
                           evidence, "source-after-overlay", environment, provider_mode) == before,
            "consumed source/materialization binding changed during six builds")
    require(digest(cc_path) == cc_sha, "target C compiler changed during six builds")
    runtime_input = output / "runtime-input.sdn"
    observed_cache = []
    for role in ENTRIES:
        cache_root = output / "cache" / role / "rt-obj"
        for path in sorted(cache_root.rglob("*")):
            if path.is_file():
                require(len(observed_cache) < 8192, "observed runtime-cache entry bound exceeded")
                observed_cache.append((str(path.relative_to(output)), digest(path)))
    runtime_input.write_text('scope: "consumed tracked and physical SPL inputs plus owned runtime pool; not selected archive admission"\n'
        + 'profile: "core-c-bootstrap"\n' + f'producer_phase: {args.phase}\nproducer_phase_file_sha256: {json.dumps(digest(phase_files[0]))}\n'
        + f'target_cc: {json.dumps(str(cc_path))}\ntarget_cc_sha256: {json.dumps(cc_sha)}\n'
        + f'no_stub_fallback: true\nabi: {json.dumps(args.abi)}\nsimple_lib: {json.dumps(str(root / "src"))}\n'
        + 'source_pool_pre_post_equal: true\nsource_pool:\n' + "".join(
            f"  - path: {json.dumps(path)}\n    sha256: {json.dumps(value)}\n" for path, value in before["files"])
        + f'source_revision: {json.dumps(before["revision"])}\nsource_tree: {json.dumps(before["tree"])}\n'
        + f'materialization_sha256: {json.dumps(before["materialization_sha256"])}\nsource_binding_scope: {json.dumps(before["scope"])}\n'
        + "actual_builds:\n" + "".join("  - role: " + json.dumps(role) + "\n    argv:\n" + "".join(
            "      - " + json.dumps(value) + "\n" for value in argv) for role, argv in zip(ENTRIES, commands))
        + "observed_runtime_cache_files:\n" + "".join(
            f"  - path: {json.dumps(path)}\n    sha256: {json.dumps(value)}\n" for path, value in observed_cache), encoding="utf-8")
    if provider_mode:
        with runtime_input.open("a", encoding="utf-8") as stream:
            stream.write(f'gdb_provider_manifest_sha256: {json.dumps(args.gdb_provider_manifest_sha256)}\n'
                         f'gdb_provider_tree_sha256: {json.dumps(args.gdb_provider_tree_sha256)}\n'
                         'gdb_provider_data_scope: "full verified private prefix, including Python/GDB data; no persistent debugger admission"\n')
    rows.extend((("producer", compiler), ("runtime_input", runtime_input)))
    require(len(rows) >= 14 and len({str(path) for _, path in rows}) == len(rows), "bundle role/path contract")
    manifest = output / "native-bundle.sdn"
    manifest.write_text("mcpgdb_native_bundle_v1 |role, path, sha256, target, abi, root|\n" + "".join(
        "  " + ", ".join(json.dumps(value) for value in (role, str(path), digest(path), args.target, args.abi, str(output))) + "\n"
        for role, path in rows), encoding="utf-8")
    context = dict(provider_environment, MCPGDB_NATIVE_MANIFEST=str(manifest), MCPGDB_NATIVE_MANIFEST_SHA256=digest(manifest),
                   MCPGDB_PRIVATE_ROOT=str(output / "private"), MCPGDB_NATIVE_TARGET=args.target,
                   MCPGDB_NATIVE_ABI=args.abi, MCPGDB_NATIVE_ROOT=str(output))
    before_acceptance = [(path, digest(path)) for _, path in rows] + [(manifest, digest(manifest))]
    child_env_argv = ["--child-env=" + key + "=" + value for key, value in context.items()]
    bounded(root, evidence, "offline-acceptance", [sys.executable, root / "scripts/check/phase4-tool-binary-acceptance.py",
            "--binary", output / ("main.exe" if "windows" in args.target else "main"), "--kind", "mcp",
            "--profile", "mcpgdb", "--evidence", evidence / "offline-acceptance.sdn", *child_env_argv], 180, environment,
            cwd=private)
    # The exact real frontend must reject mismatched manifest bytes before any
    # backend process starts. A crash/timeout is not an acceptable negative.
    invalid_context = dict(context, MCPGDB_NATIVE_MANIFEST_SHA256="0" * 64)
    bounded(root, evidence, "reject-manifest-digest", [dict(rows)["server"]], 60,
            environment, expected_status=1, cwd=private, child_environment=invalid_context)
    rejection = (evidence / "reject-manifest-digest.log").read_text(encoding="utf-8", errors="replace")
    require("admitted artifact bytes differ" in rejection, "native manifest digest rejection diagnostic missing")
    require(all(digest(path) == expected for path, expected in before_acceptance), "bundle changed during native acceptance")
    require(digest(compiler) == args.compiler_sha256, "producer changed")
    if provider_mode:
        provider_reader.read_provider(provider_root / "provider.sdn", args.gdb_provider_manifest_sha256,
                                      args.gdb_provider_tree_sha256, root=provider_root)
    else:
        require(digest(gdb) == args.gdb_sha256, "source GDB changed")
    print("PASS provisional MCPGDB native offline scope; no full debugger/clangd or selected-runtime-archive admission")


if __name__ == "__main__":
    main()
