#!/usr/bin/env python3
"""Fixed RC71 private diagnostic. Never a qualified producer/admission adapter."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import struct
import subprocess
import sys
import tarfile
import time
import zipfile

SOURCE = "8d226d6a95bdcd854be5c912e1ffa54781485a84"
TAG = "rc-1.0.0-rc.71"
PACKAGE = "simple-bootstrap-1.0.0-rc.71-x86_64-pc-windows-msvc"
LLVM = "clang+llvm-23.1.1-x86_64-pc-windows-msvc"
SDK = "llvm-mingw-20260922-ucrt-x86_64"
SDK_SHA = "e3ad77d117a4bea19a7a3b333341824d79a5a371004a10e25b8504e7b3047666"
BINARY_SHA = "3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f"
ENTRY = "examples/10_tooling/trace32_tools/t32_cli/main.spl"
ENTRY_SHA = "c7123faf944cff1bcc929cac5e6047d67a1eec7bfdcbafc516a2f4190fe682df"
ASSETS = (
    ("ormastes/simple", TAG, 811445072, "simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe", 63191552, BINARY_SHA),
    ("ormastes/simple", TAG, 811445085, PACKAGE + ".spk", 281339578, "805385cfe6000850f00d4a0c9e9d787d59317b0a7c56ec3283882e23146da545"),
    ("ormastes/simple", TAG, 811445069, "PROVENANCE.sdn", 1168, "c3479075d3d17ac954fc098ed48dbc821067bc8d1306a4abe58a9d8356adb4d6"),
    ("ormastes/simple", TAG, 811445117, "win-msvc-config.sdn", 619, "c8b6634a7653afd3eb248fb5d2c8c7a52363b3a9b2250035557d843e7dce5b8c"),
    ("llvm/llvm-project", "llvmorg-23.1.1", 550474890, LLVM + ".tar.zst", 489740247, "c8a12d754b5050c5668b56a5425c806792d46c70f7244b1216046164aa4b6462"),
)
FLAGS = {"producer_only", "single_unit_diagnostic"}
DEFAULTS = {**dict.fromkeys(FLAGS, False), "jobs": 24}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def record(path, fields):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(f"{key}: {json.dumps(value)}\n" for key, value in fields.items()), encoding="utf-8")


def validate_mode(inputs, event):
    require(event == "workflow_dispatch" and inputs.get("rc71_diagnostic") is True, "explicit workflow_dispatch RC71 diagnostic required")
    require(set(inputs) == set(DEFAULTS) | {"rc71_diagnostic"}, "unexpected/missing diagnostic inputs")
    for name, expected in DEFAULTS.items():
        value = inputs[name]
        if name == "jobs" and type(value) is str and value == "24":
            value = 24
        require(type(value) is type(expected) and value == expected, "RC71 diagnostic rejects mixed selector/input: " + name)


def verify_asset(metadata, asset):
    _, _, identity, name, size, sha = asset
    require(metadata.get("id") == identity and metadata.get("name") == name and metadata.get("size") == size and metadata.get("digest") == "sha256:" + sha and metadata.get("state") == "uploaded", "fixed published asset identity changed")


def resolve_git_bash(selected_git):
    require(selected_git is not None, "selected native Git is unavailable")
    git = Path(selected_git)
    require(git.is_absolute() and git.name.casefold() == "git.exe" and git.is_file() and not git.is_symlink(), "selected native Git image is invalid")
    git = git.resolve(strict=True)
    if git.parent.name.casefold() == "bin" and git.parent.parent.name.casefold() == "mingw64":
        root = git.parent.parent.parent
    else:
        require(git.parent.name.casefold() in ("bin", "cmd"), "selected Git has no supported Git-for-Windows layout")
        root = git.parent.parent
    images = {"git": git, "bash": root / "bin/bash.exe", "runtime_bash": root / "usr/bin/bash.exe",
              "sh": root / "usr/bin/sh.exe", "cygpath": root / "usr/bin/cygpath.exe", "msys_dll": root / "usr/bin/msys-2.0.dll"}
    for path in images.values():
        require(path.is_file() and not path.is_symlink() and not path.is_junction() and path.resolve().is_relative_to(root), "selected Git MSYS image missing/escaping: " + str(path))
    return root, images


def validate_git_bash_probe(output, root, cygpath):
    fields = {}
    for line in output.decode("utf-8").splitlines():
        name, separator, value = line.partition("=")
        require(separator and name not in fields, "invalid Git Bash probe record")
        fields[name] = value
    require(set(fields) == {"family", "root", "cygpath"} and re.fullmatch(r"(?:MINGW(?:32|64)|MSYS)_NT-.+", fields["family"]), "selected Bash is not the required MSYS shell; WSL is unsupported")
    reported = Path(fields["cygpath"])
    if reported.suffix.casefold() != ".exe":
        reported = reported.with_name(reported.name + ".exe")
    require(Path(fields["root"]).resolve(strict=True) == root and reported.resolve(strict=True) == cygpath, "selected Bash/cygpath belong to a different Git installation")


def verify_shell_images(images, expected):
    require(all(digest(path) == expected[name] for name, path in images.items()), "selected Git/MSYS images changed")


def git_bash_argv(images, *arguments):
    return [str(images["bash"]), "--noprofile", "--norc", *arguments]


def git_shell_overrides(root, ambient_path):
    prefix = (root / "usr/bin").as_posix() + ";" + (root / "bin").as_posix()
    return {"PATH": prefix + ";" + ambient_path, "BASH_ENV": "", "ENV": ""}


def safe_name(name, seen):
    parts = name.rstrip("/").split("/")
    devices = {"con", "prn", "aux", "nul", *("com" + str(n) for n in range(1, 10)), *("lpt" + str(n) for n in range(1, 10))}
    require(name and not any(character in name for character in "\\:\x00\r\n") and not name.startswith("/") and all(part.casefold() not in ("", ".", "..", ".git") and not part.endswith((".", " ")) and part.split(".")[0].casefold() not in devices for part in parts), "unsafe/embedded-Git archive path")
    folded = name.rstrip("/").casefold()
    require(folded not in seen, "duplicate/case-colliding archive entry")
    seen.add(folded)


def extract_tar(archive, destination, maximum):
    require(not destination.exists(), "private extraction destination already exists")
    with tarfile.open(archive, "r:*") as source:
        rows = source.getmembers()
        require(len(rows) <= 110000 and sum(row.size for row in rows) <= maximum, "archive extraction bound exceeded")
        seen = set()
        for row in rows:
            safe_name(row.name, seen)
            require(row.isfile() or row.isdir(), "nonregular tar member")
        destination.mkdir()
        source.extractall(destination, filter="data")
    return [row.name for row in rows if row.isfile()]


def verify_sdk_zip(archive, sdk):
    require(digest(archive) == SDK_SHA, "actual canonical MinGW ZIP changed")
    with zipfile.ZipFile(archive) as source:
        rows = source.infolist()
        require(len(rows) <= 100000 and sum(row.file_size for row in rows) <= 8 * 1024**3, "MinGW extraction bound exceeded")
        seen = set()
        for row in rows:
            safe_name(row.filename, seen)
            mode = row.external_attr >> 16
            require(not mode or stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR), "nonregular MinGW ZIP member")
            require(row.filename.split("/")[0] == SDK, "unexpected MinGW prefix")
            if not row.is_dir():
                actual = sdk.parent / row.filename
                require(actual.is_file() and not actual.is_symlink(), "canonical MinGW payload absent")
                with source.open(row) as payload:
                    sha = hashlib.file_digest(payload, "sha256").hexdigest()
                require(actual.stat().st_size == row.file_size and digest(actual) == sha, "installed MinGW differs from pinned ZIP")


def sampled_resources(pid):
    # No command lines/environment are read. Coverage is sampled PPID closure,
    # NOT complete Job accounting or a kernel-enforced aggregate memory cap.
    query = "$p=@(Get-CimInstance Win32_Process | Select-Object ProcessId,ParentProcessId,WorkingSetSize,KernelModeTime,UserModeTime);$o=Get-CimInstance Win32_OperatingSystem;@{processes=$p;available=([long]$o.FreePhysicalMemory*1024)}|ConvertTo-Json -Depth 4 -Compress"
    raw = subprocess.check_output(["powershell.exe", "-NoProfile", "-Command", query], timeout=15)
    state = json.loads(raw)
    members = {pid}
    for _ in range(10):
        children = {row["ProcessId"] for row in state["processes"] if row["ParentProcessId"] in members}
        if children.issubset(members):
            break
        members.update(children)
    owned = [row for row in state["processes"] if row["ProcessId"] in members]
    return len(owned), sum(int(row["WorkingSetSize"]) for row in owned), sum(int(row["KernelModeTime"]) + int(row["UserModeTime"]) for row in owned), state["available"]


class Jobs:
    def __init__(self, checkout, evidence):
        self.checkout, self.evidence = checkout, evidence
        self.helper = checkout / "scripts/bootstrap/run-process-group-bounded-log-windows.py"
        self.sha = digest(self.helper)

    def run(self, label, command, timeout=300, cwd=None, child_env=None, host_overrides=None):
        print("RC71 private diagnostic command: " + label, flush=True)
        directory = self.evidence / label
        directory.mkdir()
        require(digest(self.helper) == self.sha, "bounded owner changed")
        args = [sys.executable, str(self.helper), "--output-parent", str(directory), "--log-leaf", "output.log", "--receipt-leaf", "owner.env", "--helper-sha256", self.sha, "--max-bytes", "16777216", "--timeout-seconds", str(timeout), "--term-grace-seconds", "5", "--root-exit-policy", "wait-job"]
        if child_env is not None:
            require(not any(name in child_env for name in ("GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN")), "secret-bearing child environment refused")
            args += ["--command-environment", "clean-prefix", "--", "env", "-i"] + [name + "=" + value for name, value in sorted(child_env.items())] + list(command)
        else:
            args += ["--", *command]
        host_env = dict(os.environ)
        host_env.update(host_overrides or {})
        with (directory / "supervisor.stdout").open("xb") as out, (directory / "supervisor.stderr").open("xb") as err, (directory / "resources.sdn").open("x") as samples:
            process = subprocess.Popen(args, cwd=cwd or self.checkout, env=host_env, stdout=out, stderr=err)
            samples.write("schema: rc71-observed-process-resources-v1\ncoverage: sampled-ppid-closure-depth10-not-job-memory-accounting\nsamples |elapsed_ms, processes, rss_bytes, cpu_100ns, available_bytes|\n")
            started = time.monotonic()
            try:
                while process.poll() is None:
                    count, rss, cpu, available = sampled_resources(process.pid)
                    samples.write(f"  {int((time.monotonic()-started)*1000)}, {count}, {rss}, {cpu}, {available}\n")
                    samples.flush()
                    require(rss <= 8 * 1024**3 and available >= 2 * 1024**3, "observed resource policy exceeded")
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        pass
            finally:
                if process.poll() is None:
                    # Closing this sole collector process closes its Job handle;
                    # the unchanged owner sets KILL_ON_JOB_CLOSE for descendants.
                    record(directory / "supervisor-stop.sdn", {"status": "FAILED", "reason": "supervisor/resource-monitor exception; no PASS receipt inferred"})
                    process.terminate()
                    try:
                        process.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait(timeout=15)
        fields = dict(line.split("=", 1) for line in (directory / "owner.env").read_text().splitlines())
        require(process.returncode == 0 and fields.get("schema") == "simple-bounded-process-log-v1" and fields.get("status") == "complete" and fields.get("reason") == "child-exit" and fields.get("raw_status") == "0" and fields.get("native_exit_status") == "0" and fields.get("cleanup_status") == "not-needed" and fields.get("process_group") == "windows-job" and fields.get("root_exit_policy") == "wait-job", "owned command failed/timed out: " + label)
        require(fields.get("helper_sha256") == self.sha and fields.get("log_sha256") == digest(directory / "output.log"), "owned receipt hash changed")
        require(fields.get("command_environment") == ("clean-prefix" if child_env is not None else "inherited"), "unexpected child environment mode")
        return (directory / "output.log").read_bytes()


def native_environment(package, binary, host, sdk, temp):
    names = ("SystemRoot", "WINDIR", "COMSPEC", "USERPROFILE", "APPDATA", "LOCALAPPDATA", "HOME", "USERNAME", "NUMBER_OF_PROCESSORS", "PROCESSOR_ARCHITECTURE")
    result = {name: os.environ[name] for name in names if name in os.environ}
    result.update(SIMPLE_ASSET_ROOT=package.as_posix(), SIMPLE_PROJECT_ROOT=package.as_posix(), SIMPLE_LIB=(package / "src").as_posix(), SIMPLE_BINARY=binary.as_posix(), SIMPLE_LLVM_PATH=(host / "bin/LLVM-C.dll").as_posix(), SIMPLE_LLVM_MINGW_ROOT=sdk.as_posix(), SIMPLE_NO_STUB_FALLBACK="1", SIMPLE_NATIVE_BUILD_THREADS="1", TEMP=temp.as_posix(), TMP=temp.as_posix(), PATH=(host / "bin").as_posix() + ";" + (sdk / "bin").as_posix() + ";C:/Windows/System32;C:/Windows;C:/Program Files/Git/bin;C:/Program Files/Git/usr/bin")
    return result


def source_walk_error(error):
    raise RuntimeError("source inventory enumeration failed: " + str(error))


def freeze_files(package, evidence):
    rows, started = [], time.monotonic()
    for directory, dirs, files in os.walk(package, onerror=source_walk_error):
        dirs[:] = sorted(name for name in dirs if name != ".git")
        for name in sorted(files):
            path = Path(directory) / name
            require(not path.is_symlink() and time.monotonic() - started <= 600, "source freeze unsafe/timed out")
            rows.append((path.relative_to(package).as_posix(), path.stat().st_size, digest(path)))
    rows.sort()
    body = "".join(f"{sha} {size} {name}\n" for name, size, sha in rows)
    (evidence / "source-files.sha256").write_text(body, encoding="utf-8", newline="\n")
    return rows, hashlib.sha256(body.encode()).hexdigest()


def verify_frozen(package, rows):
    started = time.monotonic()
    expected = {name for name, _, _ in rows}
    for name, size, sha in rows:
        path = package / name
        require(time.monotonic() - started <= 600 and path.is_file() and not path.is_symlink() and path.stat().st_size == size and digest(path) == sha, "frozen source changed/timed out: " + name)
    # The original rows are ALL checked above, including published files under
    # these roots. Only NEW state under the existing SCV-owned derived roots
    # may appear after compilation; new ordinary/ignored sources cannot enter
    # the later tool while retaining the original frozen source identity.
    for directory, dirs, files in os.walk(package, followlinks=False, onerror=source_walk_error):
        require(time.monotonic() - started <= 600, "source membership check timed out")
        for name in dirs:
            path = Path(directory) / name
            require(not path.is_symlink() and not path.is_junction(), "new source directory alias: " + str(path))
        if Path(directory) == package:
            dirs[:] = [name for name in dirs if name not in (".git", "build", ".simple")]
        for name in files:
            path = Path(directory) / name
            relative = path.relative_to(package).as_posix()
            require(relative in expected, "new nonderived source input: " + relative)


def inspect_output(jobs, label, binary, sdk):
    body = binary.read_bytes()
    require(len(body) >= 64 and body[:2] == b"MZ", "native output is not PE")
    offset = struct.unpack_from("<I", body, 60)[0]
    require(offset <= len(body) - 26 and body[offset:offset + 4] == b"PE\0\0" and struct.unpack_from("<H", body, offset + 4)[0] == 0x8664 and struct.unpack_from("<H", body, offset + 24)[0] == 0x20b, "native output is not x86_64 PE32+")
    imports = jobs.run(label, [str(sdk / "bin/llvm-readobj.exe"), "--file-headers", "--coff-imports", str(binary)], 30)
    record(jobs.evidence / (label + ".sdn"), {"scope": "actual static import inventory; no general runtime admission", "binary_sha256": digest(binary), "binary_bytes": len(body), "readobj_sha256": digest(sdk / "bin/llvm-readobj.exe"), "imports": re.findall(r"(?im)^\s*Name: ([^\r\n]+)", imports.decode(errors="replace"))})


def execute(checkout, evidence):
    require(os.name == "nt" and os.environ.get("GITHUB_REPOSITORY") == "ormastes/simple", "fixed Windows repository diagnostic only")
    require(not any(os.environ.get(key) for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES")), "ambient Git storage override refused")
    disk_free = shutil.disk_usage(checkout).free
    record(evidence / "preflight.sdn", {"actual_free_disk_bytes": disk_free, "minimum_free_disk_bytes": 20 * 1024**3, "minimum_available_memory_bytes": 2 * 1024**3, "observed_rss_stop_bytes": 8 * 1024**3, "resource_coverage": "sampled PPID closure, not kernel Job memory accounting", "canonical_admission": "none"})
    require(disk_free >= 20 * 1024**3, "private provisioning needs20GiB free; actual bytes=" + str(disk_free))
    private = evidence.parent / "private"
    require(not private.exists(), "diagnostic private root must be fresh")
    private.mkdir()
    downloads = private / "downloads"
    downloads.mkdir()
    jobs = Jobs(checkout, evidence)
    git_root, git_images = resolve_git_bash(shutil.which("git"))
    git_hashes = {name: digest(path) for name, path in git_images.items()}
    git_path = (git_root / "usr/bin").as_posix() + ";" + (git_root / "bin").as_posix()
    shell_overrides = git_shell_overrides(git_root, os.environ.get("PATH", ""))
    probe = r'''set -eu
printf 'family=%s\n' "$(uname -s)"
printf 'root=%s\n' "$(cygpath -m /)"
printf 'cygpath=%s\n' "$(cygpath -m "$(command -v cygpath)")"
'''
    output = jobs.run("git-bash-probe", git_bash_argv(git_images, "-c", probe), 30, host_overrides=shell_overrides)
    validate_git_bash_probe(output, git_root, git_images["cygpath"])
    verify_shell_images(git_images, git_hashes)
    record(evidence / "git-shell.sdn", {"schema": "rc71-selected-git-bash-v1", "git_root": str(git_root), "probe_log_sha256": digest(evidence / "git-bash-probe/output.log"), "startup_hooks": "BASH_ENV and ENV cleared; no profile/rc", "fallback": "none; no bare Bash/WSL", **{name + "_path": str(path) for name, path in git_images.items()}, **{name + "_sha256": sha for name, sha in git_hashes.items()}})
    # The canonical Windows runner environment supplies the actual MSVC SDK.
    vc, win = Path(os.environ.get("VCToolsInstallDir", "")), Path(os.environ.get("WindowsSdkDir", ""))
    version = os.environ.get("WindowsSDKVersion", "").strip("/\\")
    require((vc / "include/vcruntime.h").is_file() and (win / "Include" / version / "ucrt/stdio.h").is_file(), "canonical MSVC developer SDK unavailable")
    record(evidence / "runner-sdk.sdn", {"vc_tools": str(vc), "windows_sdk": str(win), "windows_sdk_version": version, "image_version": os.environ.get("ImageVersion", "UNKNOWN"), "vcruntime_header_sha256": digest(vc / "include/vcruntime.h"), "stdio_header_sha256": digest(win / "Include" / version / "ucrt/stdio.h")})
    for index, asset in enumerate(ASSETS):
        repo, tag, identity, name, size, sha = asset
        metadata = json.loads(jobs.run(f"asset-{index}-metadata", ["gh", "api", f"repos/{repo}/releases/assets/{identity}"]))
        verify_asset(metadata, asset)
        jobs.run(f"asset-{index}-download", ["gh", "release", "download", tag, "--repo", repo, "--pattern", name, "--dir", str(downloads)], 600)
        require((downloads / name).stat().st_size == size and digest(downloads / name) == sha, "downloaded asset payload mismatch")
    require("source_commit: " + SOURCE in (downloads / "PROVENANCE.sdn").read_text() and "cli_role: full_cli" in (downloads / "PROVENANCE.sdn").read_text(), "published source/fullCLI declaration mismatch")
    files = extract_tar(downloads / (PACKAGE + ".spk"), private / "package", 2 * 1024**3)
    package = private / "package" / PACKAGE
    binary = downloads / ASSETS[0][3]
    require(digest(package / "bin/simple.exe") == BINARY_SHA and digest(package / ENTRY) == ENTRY_SHA, "packaged compiler/T32 entry changed")
    staging = private / "llvm-staging"
    staging.mkdir()
    jobs.run("llvm-decompress", ["7z", "x", str(downloads / (LLVM + ".tar.zst")), "-o" + str(staging), "-y"], 300)
    llvm_tar = staging / (LLVM + ".tar")
    require(llvm_tar.is_file() and llvm_tar.stat().st_size <= 12 * 1024**3 and list(staging.iterdir()) == [llvm_tar], "unexpected LLVM decompression payload")
    extract_tar(llvm_tar, private / "llvm", 12 * 1024**3)
    host = private / "llvm" / LLVM
    for name in ("clang-cl.exe", "lld-link.exe"):
        output = jobs.run(name + "-version", [str(host / "bin" / name), "--version"], 30)
        require(b"23.1.1" in output, "host LLVM version mismatch")
    # Reuse the existing source-pinned installer; audit its complete private
    # extracted payload against that exact ZIP before any native build.
    setup = checkout / "scripts/setup/bootstrap-prereqs.shs"
    setup_source = setup.read_text()
    require('LLVM_MINGW_PIN_VERSION="20260922"' in setup_source and 'LLVM_MINGW_PIN_SHA256="' + SDK_SHA + '"' in setup_source, "canonical MinGW installer pin changed")
    install = 'set -eu; export SIMPLE_TOOLCHAINS_ROOT="$(cygpath -u "$DIAG_TOOLCHAINS_ROOT")"; sh scripts/setup/bootstrap-prereqs.shs install-llvm-mingw'
    verify_shell_images(git_images, git_hashes)
    jobs.run("mingw-install", git_bash_argv(git_images, "-c", install), 600, host_overrides={**shell_overrides, "DIAG_TOOLCHAINS_ROOT": str(private / "toolchains"), "SIMPLE_WINDOWS_ABI": "gnu"})
    verify_shell_images(git_images, git_hashes)
    sdk = private / "toolchains" / SDK
    verify_sdk_zip(private / "toolchains/downloads" / (SDK + ".zip"), sdk)
    target_version = jobs.run("target-clang-version", [str(sdk / "bin/clang.exe"), "--version"], 30)
    require(b"23.1.2" in target_version, "pinned target SDK version mismatch")
    record(evidence / "prerequisites.sdn", {"schema": "rc71-private-prerequisites-v1", "producer_sha256": BINARY_SHA, "spk_sha256": ASSETS[1][5], "host_llvm_archive_sha256": ASSETS[4][5], "host_llvm_version": "23.1.1", "host_llvm_dll_sha256": digest(host / "bin/LLVM-C.dll"), "target_sdk_zip_sha256": SDK_SHA, "target_clang_version": "23.1.2", "target_cc_sha256": digest(sdk / "bin/clang.exe"), "target_linker_sha256": digest(sdk / "bin/ld.lld.exe"), "target_readobj_sha256": digest(sdk / "bin/llvm-readobj.exe"), "target_libunwind_sha256": digest(sdk / "bin/libunwind.dll"), "runtime_owner": "matching published core-c-bootstrap C sources; not a Rust/archive fallback", "canonical_admission": "none"})
    # Exact upstream objects are read only for byte comparison. The private
    # package receives an honest NEW commit, never a fabricated upstream HEAD.
    jobs.run("fetch-exact-source", ["git", "fetch", "--no-tags", "--depth=1", "origin", SOURCE], 300)
    runtime_tree = jobs.run("runtime-upstream-tree", ["git", "ls-tree", "-r", SOURCE, "--", "src/runtime"])
    runtime_count = 0
    for line in runtime_tree.decode().splitlines():
        metadata, name = line.split("\t")
        mode, kind, sha = metadata.split()
        if kind != "blob" or not name.endswith((".c", ".h", ".inc")):
            continue
        body = (package / name).read_bytes()
        require(hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest() == sha, "published runtime source differs from upstream: " + name)
        runtime_count += 1
    require(runtime_count == 609, "runtime source inventory incomplete")
    hello = package / "examples/10_tooling/rc71_private_hello/hello.spl"
    hello.parent.mkdir()
    hello.write_text('fn main():\n    print "rc71-private-mingw-hello"\n', encoding="utf-8", newline="\n")
    git = ["git", "-C", str(package)]
    jobs.run("source-git-init", git + ["init", "--initial-branch=rc71-private"])
    for key, value in (("core.autocrlf", "false"), ("core.symlinks", "false"), ("core.longpaths", "true"), ("core.hooksPath", "NUL")):
        jobs.run("source-config-" + key, git + ["config", "--local", key, value])
    (package / ".git/info/exclude").write_text("/build/\n/.simple/\n")
    jobs.run("source-git-add", git + ["add", "--force", "--all", "--", "."], 600)
    jobs.run("source-git-commit", git + ["-c", "user.name=Private RC71 Diagnostic", "-c", "user.email=private-diagnostic@localhost", "-c", "commit.gpgsign=false", "commit", "-m", "Derived immutable RC71 SPK plus owned Hello; NOT upstream8d"], 600)
    commit = jobs.run("source-derived-commit", git + ["rev-parse", "HEAD"]).decode().strip()
    tree = jobs.run("source-derived-tree", git + ["rev-parse", "HEAD^{tree}"]).decode().strip()
    index = jobs.run("source-index", git + ["ls-files", "-z"])
    expected = {name.removeprefix(PACKAGE + "/") for name in files} | {hello.relative_to(package).as_posix()}
    require(set(index.decode().split("\0")) - {""} == expected, "published inputs missing from private source index")
    require(not jobs.run("source-clean-status", git + ["status", "--porcelain", "--untracked-files=all"]), "private source snapshot is dirty")
    rows, tree_sha = freeze_files(package, evidence)
    record(evidence / "source.sdn", {"schema": "rc71-private-derived-source-v1", "upstream_declared_source": SOURCE, "spk_sha256": ASSETS[1][5], "derived_local_commit": commit, "derived_local_tree": tree, "source_tree_sha256": tree_sha, "source_files": len(rows), "runtime_c_header_files_exact_upstream": runtime_count, "new_owned_fixture": hello.relative_to(package).as_posix(), "source_exclusions": "none", "canonical_admission": "none"})
    temp = private / "tmp"
    temp.mkdir()
    environment = native_environment(package, binary, host, sdk, temp)
    environment["PATH"] = (host / "bin").as_posix() + ";" + (sdk / "bin").as_posix() + ";" + git_path + ";C:/Windows/System32;C:/Windows"
    # Run the unchanged canonical transition inside the Job. Formal Stage4 and
    # runtime-archive variables are deliberately absent, as its owner requires.
    transition = checkout / "scripts/setup/windows-msvc-to-mingw-target-env.shs"
    script = private / "compile.sh"
    script.write_text('set -eu\n. "$RC71_TRANSITION"\ntest "$SIMPLE_LLVM_PATH" = "$RC71_HOST_DLL"\ntest "$SIMPLE_NATIVE_BUILD_TARGET" = x86_64-pc-windows-gnu\nexec "$SIMPLE_BINARY" native-build "$@"\n', newline="\n")
    environment.update(RC71_TRANSITION=transition.as_posix(), RC71_HOST_DLL=(host / "bin/LLVM-C.dll").as_posix())
    outputs = evidence / "outputs"
    outputs.mkdir()
    common = ["--backend", "llvm", "--target", "x86_64-pc-windows-gnu", "--runtime-bundle", "core-c-bootstrap", "--mode", "one-binary", "--threads", "1"]
    shell = git_bash_argv(git_images, script.as_posix())
    hello_output = outputs / "hello.exe"
    verify_shell_images(git_images, git_hashes)
    jobs.run("hello-compile", shell + [hello.as_posix(), *common, "--cache-dir", str(private / "hello-cache"), "--output", str(hello_output)], 600, package, environment)
    verify_shell_images(git_images, git_hashes)
    require(hello_output.is_file(), "Hello compiler emitted no output")
    hello_hash = digest(hello_output)
    inspect_output(jobs, "hello-pe-imports", hello_output, sdk)
    output_environment = dict(environment)
    output_environment["PATH"] = (sdk / "bin").as_posix() + ";C:/Windows/System32;C:/Windows"
    result = jobs.run("hello-output", [str(hello_output)], 30, package, output_environment)
    require(result in (b"rc71-private-mingw-hello\n", b"rc71-private-mingw-hello\r\n") and digest(hello_output) == hello_hash, "actual Hello output/bytes mismatch")
    verify_frozen(package, rows)
    record(evidence / "hello.sdn", {"status": "PASS_DIAGNOSTIC_ONLY", "output_sha256": hello_hash, "output_bytes": hello_output.stat().st_size, "native_exit_status": 0, "marker": "rc71-private-mingw-hello", "canonical_admission": "none"})
    # Exact existing matrix entry and its complete declared source roots.
    tool = outputs / "t32_cli.exe"
    roots = ["src/compiler", "src/app", "src/lib", "examples/10_tooling/trace32_tools", str(Path(ENTRY).parent)]
    args = [part for source in roots for part in ("--source", source)]
    verify_shell_images(git_images, git_hashes)
    jobs.run("t32-cli-compile", shell + args + ["--entry-closure", "--entry", ENTRY, *common, "--cache-dir", str(private / "t32-cache"), "--output", str(tool)], 1800, package, environment)
    verify_shell_images(git_images, git_hashes)
    require(tool.is_file(), "T32CLI compiler emitted no output")
    tool_hash = digest(tool)
    inspect_output(jobs, "t32-cli-pe-imports", tool, sdk)
    jobs.run("t32-cli-acceptance", [sys.executable, str(checkout / "scripts/check/phase4-tool-binary-acceptance.py"), "--binary", str(tool), "--kind", "cli", "--profile", "t32_cli", "--timeout", "30", "--evidence", str(evidence / "t32-cli-acceptance.sdn")], 120, package, output_environment)
    require(digest(tool) == tool_hash, "T32CLI changed during acceptance")
    verify_frozen(package, rows)
    record(evidence / "result.sdn", {"schema": "rc71-private-tool-diagnostic-v1", "status": "PASS_DIAGNOSTIC_ONLY", "producer_sha256": BINARY_SHA, "producer_source_claim": SOURCE, "derived_source_commit": commit, "derived_source_tree_sha256": tree_sha, "target": "x86_64-pc-windows-gnu", "hello_sha256": hello_hash, "t32_cli_sha256": tool_hash, "t32_cli_bytes": tool.stat().st_size, "scope": "one native Hello and actual T32CLI existing three offline CLI checks", "canonical_admission": "none", "publication": "none"})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--validate-mode", action="store_true")
    args = parser.parse_args()
    checkout = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    evidence = checkout / "build/phase4-rc71-diagnostic/evidence"
    evidence.mkdir(parents=True, exist_ok=True)
    record(evidence / "attempt.sdn", {"schema": "rc71-private-diagnostic-attempt-v1", "workflow_source": os.environ.get("GITHUB_SHA", "UNKNOWN"), "run": os.environ.get("GITHUB_RUN_ID", "UNKNOWN"), "status": "DIAGNOSTIC_UNADMITTED", "published_source_claim": SOURCE, "target": "x86_64-pc-windows-gnu", "canonical_admission": "none"})
    try:
        validate_mode(json.loads(os.environ["RC71_INPUTS"]), os.environ["GITHUB_EVENT_NAME"])
        if args.validate_mode:
            record(evidence / "mode.sdn", {"status": "EXPLICIT_DIAGNOSTIC_ONLY", "workflow_source": os.environ.get("GITHUB_SHA", "UNKNOWN"), "run": os.environ.get("GITHUB_RUN_ID", "UNKNOWN"), "producer_canonical_admission": "none"})
        else:
            execute(checkout, evidence)
    except Exception as error:
        record(evidence / "result.sdn", {"schema": "rc71-private-tool-diagnostic-v1", "status": "FAILED_DIAGNOSTIC", "error": str(error), "canonical_admission": "none", "publication": "none"})
        print("RC71 diagnostic stopped: " + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
