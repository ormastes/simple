#!/usr/bin/env python3
"""Native Hello cache-lane runner, called by the cross-language compile admission gate.

Compilation uses direct argv, an isolated project and per-project output/cache.
The dependency cache is prepopulated by separately checked warmups. No claim
of actual cache restoration is inferred from speed.
"""
import argparse
import hashlib
import http.client
import json
import os
from pathlib import Path
import random
import re
import shlex
import shutil
import socket
import statistics
import subprocess
import sys
import tempfile
import time

from startup_process_measure import run_sample, stop_child

LANGUAGES = ("simple", "c", "go")
LANES = ("cold_project", "warm_unchanged", "changed_input")
BUN_TARGET_VERSION = "1.4.5"
GO_TARGET_VERSION = "1.27.4"
PACKAGING_LEVELS = ("static", "shared")


def physical_tool_path(path, windows=(os.name == "nt")):
    # MSYS command -v can omit .exe even for an existing Windows executable.
    # Prefer a real explicitly named file; otherwise try the executable suffix.
    path = path.resolve()
    if windows and not path.is_file() and not path.suffix:
        candidate = path.with_suffix(".exe")
        if candidate.is_file():
            return candidate
    return path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expected(lane):
    return b"Hello Edited\n" if lane == "changed_input" else b"Hello World\n"


def source(language, marker, lane):
    greeting = expected(lane).decode().rstrip("\n")
    if language == "simple":
        return (
            f"# {marker}\nfn main() -> i64:\n"
            f'    print "{greeting}"\n    0\n'
        )
    if language == "go":
        return (
            f'// {marker}\npackage main\nimport "fmt"\n'
            f'func main() {{ fmt.Println("{greeting}") }}\n'
        )
    return f'''/* {marker} */
#include <stdio.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
int main(void) {{
#ifdef _WIN32
    if (_setmode(_fileno(stdout), _O_BINARY) < 0) return 1;
#endif
    if (fputs("{greeting}\\n", stdout) < 0) return 1;
    return fflush(stdout) == EOF;
}}
'''


def create_project(parent, round_id, language):
    project = parent / f"{round_id}-{language}"
    project.mkdir()
    (project / "src").mkdir()
    (project / "tmp").mkdir()
    (project / "cache").mkdir()
    (project / "storage-cache").mkdir()
    (project / "user").mkdir()
    return project


def source_path(project, language):
    return project / {"simple": "src/main.spl", "c": "hello.c", "go": "hello.go"}[language]


def prepare_source(project, language, marker, lane):
    path = source_path(project, language)
    path.write_bytes(source(language, marker, lane).encode())
    if language == "simple":
        # Source admission and git work deliberately precede timing.
        if not (project / ".git").exists():
            subprocess.run(["git", "init", "-q"], cwd=project, check=True, capture_output=True)
        subprocess.run(["git", "add", "src/main.spl"], cwd=project, check=True, capture_output=True)
        subprocess.run(
            ["git", "-c", "user.name=Perf Fixture", "-c", "user.email=perf@example.invalid",
             "commit", "-qm", lane],
            cwd=project, check=True, capture_output=True,
        )
    return digest(path)


def command(language, compiler, project, artifact, simple_backend, simple_target):
    if language == "simple":
        target_args = ["--target", simple_target] if simple_target else []
        return [str(compiler), "native-build", *target_args, "--source", "src", "--entry", "src/main.spl",
                "--entry-closure", "--mode", "one-binary", "--backend", simple_backend,
                "--runtime-bundle", "core-c-bootstrap", "--threads", "2",
                "--cache-dir", str(project / "cache"), "--output", str(artifact)]
    if language == "go":
        return [str(compiler), "build", "-o", str(artifact), "hello.go"]
    return [str(compiler), "-O2", "hello.c", "-o", str(artifact)]


def compile_environment(root, project, shared):
    # Remove inherited experiments, hidden flags and accidental cross-run Go
    # cache state. The admitted source root and exact caches are recorded.
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("SIMPLE_", "GO"))}
    env.update({
        "TMPDIR": str(project / "tmp"),
        "TEMP": str(project / "tmp"),
        "TMP": str(project / "tmp"),
        "SIMPLE_LIB": str(root / "src"),
        "SIMPLE_PROJECT_ROOT": str(root),
        "SIMPLE_CACHE": str(project / "storage-cache"),
        "SIMPLE_USER_STORAGE_ROOT": str(project / "user"),
        "SIMPLE_WORKTREE_STORAGE_ROOT": str(project / "storage"),
        "SIMPLE_RT_OBJ_CACHE": "1",
        "SIMPLE_COMPILER_TRACE": "1",
        "SIMPLE_RT_OBJ_CACHE_DIR": str(shared / "runtime"),
        "SIMPLE_NO_STUB_FALLBACK": "1",
        "SIMPLE_NO_BOOTSTRAP_DELEGATE": "1",
        "GOCACHE": str(shared / "go-cache"),
        "GOTMPDIR": str(project / "tmp"),
        "GO111MODULE": "off",
        "GOTOOLCHAIN": "local",
        "GOMAXPROCS": "2",
    })
    return env


def windows_peak(process):
    # This is the direct compiler process only, not its descendant tree.
    if os.name != "nt":
        return None
    import ctypes
    from ctypes import wintypes

    class Counters(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD), ("faults", wintypes.DWORD)] + [
            (name, ctypes.c_size_t) for name in
            ("peak", "working", "quota_peak_paged", "quota_paged", "quota_peak_nonpaged",
             "quota_nonpaged", "pagefile", "pagefile_peak")]

    query = ctypes.WinDLL("psapi", use_last_error=True).GetProcessMemoryInfo
    query.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
    query.restype = wintypes.BOOL
    result = Counters()
    result.cb = ctypes.sizeof(result)
    if not query(int(process._handle), ctypes.byref(result), result.cb) or not result.peak:
        return None
    return int(result.peak)


def compile_direct(argv, cwd, env, timeout):
    """Only the direct compiler process; discovery, logs and git are outside."""
    start = time.monotonic_ns()
    with subprocess.Popen(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                          start_new_session=os.name == "posix") as child:
        try:
            stdout, stderr = child.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            if os.name == "nt":
                # Owned direct process tree only; never terminate another lane.
                try:
                    subprocess.run(["taskkill", "/T", "/F", "/PID", str(child.pid)],
                                   capture_output=True, timeout=15)
                except (OSError, subprocess.TimeoutExpired):
                    pass
            stop_child(child)
            raise
        elapsed = time.monotonic_ns() - start
        return elapsed, child.returncode, stdout, stderr, windows_peak(child)


def cache_lane_error(lane, source_sha256, prior_source_sha256, exact_restore, artifact_sha256=None, prior_artifact_sha256=None):
    if lane == "cold_project":
        return "unexpected-exact-restore-on-cold-project" if exact_restore else None
    if prior_source_sha256 is None:
        return "prior-source-identity-unavailable"
    if (source_sha256 == prior_source_sha256) != (lane == "warm_unchanged"):
        return "cache-lane-source-identity-mismatch"
    if exact_restore:
        if lane != "warm_unchanged":
            return "unexpected-exact-restore-on-changed-input"
        if not artifact_sha256 or artifact_sha256 != prior_artifact_sha256:
            return "exact-restored-artifact-identity-mismatch"
    return None


def runtime_objects(shared):
    directory = shared / "runtime"
    return {path.relative_to(directory).as_posix(): digest(path)
            for path in directory.rglob("*")
            if path.is_file() and path.suffix.lower() in (".o", ".obj", ".a", ".lib")}


def complete_runtime_hit(trace, shared, objects):
    root = (shared / "runtime").resolve()
    hits = []
    for line in trace.splitlines():
        if line.startswith(b"[RT-COMPILE] cache hit:"):
            return False
        match = re.fullmatch(rb"\[RT-COMPILE\] warm cache hit \(([1-9][0-9]*) entries\) dir=(.+)", line)
        if match:
            directory = Path(os.fsdecode(match[2])).resolve()
            if not directory.is_relative_to(root):
                return False
            count = sum((root / name).parent == directory for name in objects)
            hits.append(int(match[1]) <= count)
    return hits == [True]


def build_sample(language, compiler, project, shared, root, evidence, label, lane, timeout, simple_backend, simple_target):
    artifact = project / ("hello.exe" if os.name == "nt" else "hello")
    # Every build must produce a fresh output, even an exact cache restore.
    if artifact.exists():
        artifact.unlink()
    argv = command(language, compiler, project, artifact, simple_backend, simple_target)
    env = compile_environment(root, project, shared)
    row = {"label": label, "language": language, "lane": lane,
           "source_sha256": digest(source_path(project, language)),
           "argv": argv, "cwd": str(project),
           "project_cache": str(project / "cache"), "status": "failed"}
    measure_dependencies = language == "simple" and lane == "cold_project"
    before = runtime_objects(shared) if measure_dependencies else {}
    if measure_dependencies:
        row["runtime_objects_before"] = len(before)
        row["empty_app_cache"] = all(not any((project / name).iterdir())
                                     for name in ("cache", "storage-cache"))
    compiled = False
    try:
        elapsed, exit_code, stdout, stderr, peak = compile_direct(argv, project, env, timeout)
        (evidence / f"{label}.compile.stdout").write_bytes(stdout)
        (evidence / f"{label}.compile.stderr").write_bytes(stderr)
        compiled = True
        row.update(compile_ns=elapsed, exit=exit_code,
                   peak_working_set_bytes=peak,
                   memory_status="valid" if peak is not None else "unavailable",
                   exact_restore=b"exact final artifact restored" in stdout+stderr)
        if elapsed <= 0 or exit_code != 0 or not artifact.is_file() or artifact.stat().st_size == 0:
            return row
        if lane == "cold_project":
            error = cache_lane_error(lane, row["source_sha256"], None, row["exact_restore"])
            if error:
                row["error"] = error
                return row
        if measure_dependencies:
            row["runtime_objects_unchanged"] = runtime_objects(shared) == before
            row["runtime_cache_hit"] = complete_runtime_hit(stdout + b"\n" + stderr, shared, before)
        wanted = expected(lane)
        run_sample([str(artifact)], b"", wanted, b"", 0, 20)
        artifact_sha = digest(artifact)
        retained = evidence / (label + ".artifact" + (".exe" if os.name == "nt" else ""))
        shutil.copy2(artifact, retained)
        if digest(retained) != artifact_sha:
            raise ValueError("retained-artifact-hash-mismatch")
        row.update(status="complete", artifact_bytes=artifact.stat().st_size,
                   artifact_sha256=artifact_sha, retained_artifact=str(retained),
                   validated_stdout_sha256=hashlib.sha256(wanted).hexdigest(),
                   validated_stderr_bytes=0, validated_exit=0)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        if isinstance(error, subprocess.TimeoutExpired) and not compiled:
            (evidence / f"{label}.compile.stdout").write_bytes(error.stdout or b"")
            (evidence / f"{label}.compile.stderr").write_bytes(error.stderr or b"")
        row["error_phase"] = "artifact-validation" if compiled else "compile"
        row["error"] = type(error).__name__ + ": " + str(error)[:250]
    return row


def sdn_atom(value):
    # A missing field is empty, never numeric zero. Strings use escaped
    # quoted text; booleans and numbers preserve their scalar identity.
    return "" if value is None else json.dumps(value, ensure_ascii=False)


def receipt_table(name, fields, rows):
    lines = [f"{name} |" + ", ".join(fields) + "|"]
    for row in rows:
        lines.append("    " + ", ".join(sdn_atom(row.get(field)) for field in fields))
    return lines


def _split_sdn_row(line):
    fields = []
    cur = []
    in_quotes = False
    escaped = False
    for ch in line:
        if escaped:
            cur.append(ch)
            escaped = False
        elif ch == "\\" and in_quotes:
            cur.append(ch)
            escaped = True
        elif ch == '"':
            in_quotes = not in_quotes
            cur.append(ch)
        elif ch == "," and not in_quotes:
            fields.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    fields.append("".join(cur).strip())
    parsed = []
    for raw in fields:
        if raw.startswith('"') and raw.endswith('"') and len(raw) >= 2:
            try:
                parsed.append(json.loads(raw))
            except ValueError:
                parsed.append(raw[1:-1])
        else:
            parsed.append(raw)
    return parsed


def _unquote_sdn_scalar(raw):
    value = raw.strip()
    if value.startswith('"') and value.endswith('"') and len(value) >= 2:
        try:
            return json.loads(value)
        except ValueError:
            return value[1:-1]
    return value


def parse_sdn_document(text):
    """Parse key:value scalars and pipe-delimited SDN tables."""
    scalars = {}
    tables = {}
    current_table = None
    current_cols = []
    for raw_line in text.splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        table_match = re.match(r"^([A-Za-z0-9_]+)\s*\|([^|]+)\|\s*$", stripped)
        if table_match:
            current_table = table_match.group(1)
            current_cols = [col.strip() for col in table_match.group(2).split(",")]
            tables.setdefault(current_table, [])
            continue
        if current_table and raw_line[:1].isspace():
            values = _split_sdn_row(stripped)
            row = {}
            for idx, col in enumerate(current_cols):
                row[col] = values[idx] if idx < len(values) else ""
            tables[current_table].append(row)
            continue
        current_table = None
        if ":" in stripped:
            key, val = stripped.split(":", 1)
            scalars[key.strip()] = _unquote_sdn_scalar(val)
    return {"scalars": scalars, "tables": tables}


def _percentile_us(samples_us, pct):
    ordered = sorted(samples_us)
    if not ordered:
        return None
    idx = min(len(ordered) - 1, max(0, (len(ordered) * pct + 99) // 100 - 1))
    return ordered[idx]


def _median_us(samples_us):
    ordered = sorted(samples_us)
    if not ordered:
        return None
    return ordered[(len(ordered) - 1) // 2]


def _free_tcp_port():
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


def _measure_command_samples(argv, cwd, env, warmups, runs, timeout, expected_stdout=None, validate_artifact=None):
    """Run warmups + measured runs of direct argv, returning timing + peak RSS stats."""
    samples_us = []
    cold_us = None
    max_rss_kib = None
    last_artifact_bytes = 0
    for idx in range(warmups + runs):
        elapsed_ns, rc, stdout, stderr, peak_bytes = compile_direct(argv, cwd, env, timeout)
        if rc != 0:
            err_tail = (stderr or stdout or b"").decode("utf-8", "replace").strip().splitlines()
            detail = err_tail[-1][:120] if err_tail else f"exit_{rc}"
            return {"status": "failed", "samples": idx, "cold_us": None, "p50_us": None,
                    "p95_us": None, "peak_rss_kib": None, "artifact_bytes": 0,
                    "reason": f"exit_{rc}:{detail}"}
        if expected_stdout is not None and stdout.replace(b"\r\n", b"\n") != expected_stdout:
            return {"status": "failed", "samples": idx, "cold_us": None, "p50_us": None,
                    "p95_us": None, "peak_rss_kib": None, "artifact_bytes": 0,
                    "reason": "stdout-mismatch"}
        if validate_artifact is not None:
            ok, art_bytes, art_err = validate_artifact()
            if not ok:
                return {"status": "failed", "samples": idx, "cold_us": None, "p50_us": None,
                        "p95_us": None, "peak_rss_kib": None, "artifact_bytes": art_bytes,
                        "reason": art_err or "artifact-validation-failed"}
            last_artifact_bytes = art_bytes
        us = max(1, elapsed_ns // 1000)
        if cold_us is None:
            cold_us = us
        if peak_bytes is not None and peak_bytes > 0:
            kib = max(1, peak_bytes // 1024)
            max_rss_kib = kib if max_rss_kib is None else max(max_rss_kib, kib)
        if idx >= warmups:
            samples_us.append(us)
    return {
        "status": "complete",
        "samples": len(samples_us),
        "cold_us": cold_us,
        "p50_us": _median_us(samples_us),
        "p95_us": _percentile_us(samples_us, 95),
        "peak_rss_kib": max_rss_kib,
        "artifact_bytes": last_artifact_bytes,
        "reason": "measured",
    }


def factorial_packaging_specs(shared_linker="lld", runtime_c_profile="core"):
    """Return the 2x2x2 static/shared packaging factorial cell definitions."""
    specs = []
    idx = 1
    for compiler_pkg in PACKAGING_LEVELS:
        for linker_inv in PACKAGING_LEVELS:
            for runtime_link in PACKAGING_LEVELS:
                specs.append({
                    "cell_id": f"F{idx:02d}",
                    "compiler_packaging": compiler_pkg,
                    "linker_invocation": linker_inv,
                    "target_runtime_linkage": runtime_link,
                    "simple_linker": "internal" if linker_inv == "static" else shared_linker,
                    "simple_link_strategy": "latency" if linker_inv == "static" else "throughput",
                    "simple_runtime_c_profile": runtime_c_profile,
                    "simple_runtime_shared": "0" if runtime_link == "static" else "1",
                    "requested_mode": f"compiler={compiler_pkg};linker={linker_inv};runtime={runtime_link}",
                })
                idx += 1
    return specs


def detect_compiler_packaging(compiler_path, override=""):
    if override in PACKAGING_LEVELS:
        return override
    if compiler_path is None:
        return "unavailable"
    prov = Path(str(compiler_path) + ".provenance.env")
    if prov.is_file():
        text = prov.read_text(encoding="utf-8", errors="replace")
        if re.search(r"link_mode=.*(dynlib|shared)", text):
            return "shared"
    return "static"


def run_factorial_packaging_sweep(root, scratch, evidence, runs, warmups, timeout,
                                  simple_backend="llvm", simple_target="",
                                  static_compiler=None, shared_compiler=None,
                                  default_compiler=None, compiler_packaging_hint="",
                                  shared_linker="lld", runtime_c_profile="core",
                                  replay_manifest_dir=None):
    """Execute the 2x2x2 static/shared packaging factorial sweep without fabricating absent arms."""
    compilers = {"static": static_compiler, "shared": shared_compiler}
    if default_compiler is not None:
        detected = detect_compiler_packaging(default_compiler, compiler_packaging_hint)
        if detected in PACKAGING_LEVELS and compilers[detected] is None:
            compilers[detected] = default_compiler
    rows = []
    specs = factorial_packaging_specs(shared_linker=shared_linker, runtime_c_profile=runtime_c_profile)
    for spec in specs:
        cell_id = spec["cell_id"]
        compiler = compilers.get(spec["compiler_packaging"])
        base_row = dict(spec)
        if compiler is None or not Path(compiler).is_file():
            base_row.update({
                "effective_mode": "unavailable",
                "status": "unavailable",
                "samples": 0,
                "cold_us": None,
                "p50_us": None,
                "p95_us": None,
                "peak_rss_kib": None,
                "artifact_bytes": None,
                "reason": f"compiler-packaging-{spec['compiler_packaging']}-unavailable",
            })
            rows.append(base_row)
            continue

        compiler = physical_tool_path(Path(compiler))
        project = create_project(scratch / "factorial", cell_id, "simple")
        prepare_source(project, "simple", f"factorial-{cell_id}", "cold_project")
        artifact = project / ("hello.exe" if os.name == "nt" else "hello")
        argv = command("simple", compiler, project, artifact, simple_backend, simple_target)
        env = compile_environment(root, project, scratch / "factorial-shared")
        (scratch / "factorial-shared" / "runtime").mkdir(parents=True, exist_ok=True)
        manifest_path = (replay_manifest_dir / f"{cell_id}.link-replay.sdn") if replay_manifest_dir else (project / "link-replay.sdn")
        env.update({
            "SIMPLE_LINKER": spec["simple_linker"],
            "SIMPLE_LINK_STRATEGY": spec["simple_link_strategy"],
            "SIMPLE_RUNTIME_C_PROFILE": spec["simple_runtime_c_profile"],
            "SIMPLE_RUNTIME_SHARED": spec["simple_runtime_shared"],
            "SIMPLE_LINK_REPLAY_MANIFEST_OUT": str(manifest_path),
            "SIMPLE_SCV_INVENTORY_COLD_INIT": "0",
            "SIMPLE_SCV_FREEZE_FALLBACK": "1",
        })
        for _k in ("SIMPLE_LLVM_MINGW_ROOT", "SIMPLE_LLVM_BIN"):
            if os.environ.get(_k):
                env[_k] = os.environ[_k]

        samples_us = []
        cold_us = None
        max_rss_kib = None
        art_bytes = None
        effective_mode = spec["requested_mode"]
        failure_reason = None
        for idx in range(warmups + runs):
            if artifact.exists():
                artifact.unlink()
            try:
                elapsed_ns, rc, stdout, stderr, peak_bytes = compile_direct(argv, project, env, timeout)
            except (OSError, subprocess.TimeoutExpired) as exc:
                failure_reason = f"{type(exc).__name__}"
                break
            log = stdout + b"\n" + stderr
            (evidence / f"factorial-{cell_id}.log").write_bytes(log)
            if rc != 0 or not artifact.is_file() or artifact.stat().st_size == 0:
                failure_reason = f"compile-exit-{rc}"
                break
            try:
                run_sample([str(artifact)], b"", b"Hello World\n", b"", 0, 20)
            except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
                failure_reason = f"exec-validation:{type(exc).__name__}"
                break
            if b"fallback" in log.lower():
                effective_mode = f"fallback:{spec['requested_mode']}"
            us = max(1, elapsed_ns // 1000)
            if cold_us is None:
                cold_us = us
            if peak_bytes is not None and peak_bytes > 0:
                kib = max(1, peak_bytes // 1024)
                max_rss_kib = kib if max_rss_kib is None else max(max_rss_kib, kib)
            art_bytes = artifact.stat().st_size
            if idx >= warmups:
                samples_us.append(us)

        if failure_reason is None and len(samples_us) == runs:
            base_row.update({
                "effective_mode": effective_mode,
                "status": "complete",
                "samples": len(samples_us),
                "cold_us": cold_us,
                "p50_us": _median_us(samples_us),
                "p95_us": _percentile_us(samples_us, 95),
                "peak_rss_kib": max_rss_kib,
                "artifact_bytes": art_bytes,
                "reason": "measured",
            })
        else:
            base_row.update({
                "effective_mode": effective_mode,
                "status": "failed",
                "samples": len(samples_us),
                "cold_us": None,
                "p50_us": None,
                "p95_us": None,
                "peak_rss_kib": None,
                "artifact_bytes": None,
                "reason": failure_reason or "incomplete-samples",
            })
        rows.append(base_row)
    return rows


def parse_link_replay_manifest(path):
    """Parse SIMPLE_LINK_REPLAY_MANIFEST_OUT SDN manifest into tool, argv, inputs, and metadata."""
    manifest_path = Path(path)
    text = manifest_path.read_text(encoding="utf-8")
    doc = parse_sdn_document(text)
    scalars = doc["scalars"]
    tables = doc["tables"]

    argv = []
    for table_name in ("arguments", "argv"):
        if table_name in tables and tables[table_name]:
            for row in tables[table_name]:
                arg = row.get("value", row.get("arg", ""))
                if arg != "":
                    argv.append(str(arg))
            break
    if not argv and scalars.get("argv"):
        argv = shlex.split(scalars["argv"])

    linker_bin = scalars.get("linker_bin") or scalars.get("tool") or (argv[0] if argv else "")
    if argv and linker_bin and Path(argv[0]).name != Path(linker_bin).name and not Path(argv[0]).exists():
        argv = [linker_bin, *argv]
    elif not argv and linker_bin:
        argv = [linker_bin]

    inputs = []
    for row in tables.get("inputs", []):
        in_path = row.get("path", "")
        if not in_path:
            continue
        raw_bytes = row.get("bytes", "")
        inputs.append({
            "path": in_path,
            "sha256": row.get("sha256", ""),
            "bytes": int(raw_bytes) if str(raw_bytes).isdigit() else None,
        })

    return {
        "schema": scalars.get("schema", "unknown"),
        "manifest_path": str(manifest_path),
        "manifest_sha256": digest(manifest_path),
        "linker_bin": linker_bin,
        "linker_engine": scalars.get("linker_engine", Path(linker_bin).stem if linker_bin else "unknown"),
        "link_strategy": scalars.get("link_strategy", "auto"),
        "target": scalars.get("target", ""),
        "cwd": scalars.get("cwd", str(manifest_path.parent)),
        "expected_stdout": scalars.get("expected_stdout", ""),
        "argv": argv,
        "inputs": inputs,
    }


def rewrite_output_argv(argv, fresh_output):
    """Return a copy of argv with the output path redirected to fresh_output."""
    out_str = str(fresh_output)
    rewritten = []
    skip_next = False
    replaced = False
    for idx, arg in enumerate(argv):
        if skip_next:
            skip_next = False
            continue
        if arg in ("-o", "--output"):
            rewritten.extend([arg, out_str])
            skip_next = True
            replaced = True
        elif arg.startswith("-o") and len(arg) > 2:
            rewritten.append("-o" + out_str)
            replaced = True
        elif arg.startswith("--output="):
            rewritten.append("--output=" + out_str)
            replaced = True
        elif arg.upper().startswith("/OUT:"):
            rewritten.append("/OUT:" + out_str)
            replaced = True
        else:
            rewritten.append(arg)
    if not replaced:
        rewritten.extend(["-o", out_str])
    return rewritten


def replay_simple_link_manifest(manifest_path, out_dir, runs, warmups, timeout):
    """Replay raw linker argv from a SIMPLE_LINK_REPLAY_MANIFEST_OUT SDN file."""
    mpath = Path(manifest_path) if manifest_path else None
    if not mpath or not mpath.is_file():
        return {
            "lang": "simple", "linker_engine": "unavailable", "link_strategy": "unavailable",
            "status": "unavailable", "samples": 0, "cold_us": None, "p50_us": None,
            "p95_us": None, "peak_rss_kib": None, "artifact_bytes": None,
            "input_count": 0, "input_bytes": 0, "manifest_sha256": "unavailable",
            "reason": "link-replay-manifest-unavailable",
        }
    manifest = parse_link_replay_manifest(mpath)
    linker_bin = Path(manifest["linker_bin"]) if manifest["linker_bin"] else None
    if not linker_bin or not linker_bin.is_file() or not manifest["argv"]:
        return {
            "lang": "simple", "linker_engine": manifest["linker_engine"], "link_strategy": manifest["link_strategy"],
            "status": "unavailable", "samples": 0, "cold_us": None, "p50_us": None,
            "p95_us": None, "peak_rss_kib": None, "artifact_bytes": None,
            "input_count": len(manifest["inputs"]), "input_bytes": 0,
            "manifest_sha256": manifest["manifest_sha256"],
            "reason": "linker-binary-or-argv-missing",
        }

    total_input_bytes = 0
    for item in manifest["inputs"]:
        p = Path(item["path"])
        if not p.is_file():
            return {
                "lang": "simple", "linker_engine": manifest["linker_engine"], "link_strategy": manifest["link_strategy"],
                "status": "failed", "samples": 0, "cold_us": None, "p50_us": None,
                "p95_us": None, "peak_rss_kib": None, "artifact_bytes": None,
                "input_count": len(manifest["inputs"]), "input_bytes": 0,
                "manifest_sha256": manifest["manifest_sha256"],
                "reason": f"missing-replay-input:{p.name}",
            }
        if item["sha256"] and digest(p) != item["sha256"]:
            return {
                "lang": "simple", "linker_engine": manifest["linker_engine"], "link_strategy": manifest["link_strategy"],
                "status": "failed", "samples": 0, "cold_us": None, "p50_us": None,
                "p95_us": None, "peak_rss_kib": None, "artifact_bytes": None,
                "input_count": len(manifest["inputs"]), "input_bytes": 0,
                "manifest_sha256": manifest["manifest_sha256"],
                "reason": f"input-digest-mismatch:{p.name}",
            }
        total_input_bytes += p.stat().st_size

    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    cwd = Path(manifest["cwd"]) if Path(manifest["cwd"]).is_dir() else out_dir
    samples_us = []
    cold_us = None
    max_rss_kib = None
    art_bytes = None
    expected_bytes = (manifest["expected_stdout"].encode("utf-8") + b"\n") if manifest["expected_stdout"] else None

    for idx in range(warmups + runs):
        fresh_out = out_dir / f"replay_out_{idx}{'.exe' if os.name == 'nt' else ''}"
        if fresh_out.exists():
            fresh_out.unlink()
        replay_argv = rewrite_output_argv(manifest["argv"], fresh_out)
        elapsed_ns, rc, stdout, stderr, peak_bytes = compile_direct(replay_argv, cwd, dict(os.environ), timeout)
        if rc != 0 or not fresh_out.is_file() or fresh_out.stat().st_size == 0:
            return {
                "lang": "simple", "linker_engine": manifest["linker_engine"], "link_strategy": manifest["link_strategy"],
                "status": "failed", "samples": idx, "cold_us": None, "p50_us": None,
                "p95_us": None, "peak_rss_kib": None, "artifact_bytes": None,
                "input_count": len(manifest["inputs"]), "input_bytes": total_input_bytes,
                "manifest_sha256": manifest["manifest_sha256"],
                "reason": f"link-replay-exit-{rc}",
            }
        if expected_bytes is not None:
            try:
                run_sample([str(fresh_out)], b"", expected_bytes, b"", 0, 20)
            except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
                return {
                    "lang": "simple", "linker_engine": manifest["linker_engine"], "link_strategy": manifest["link_strategy"],
                    "status": "failed", "samples": idx, "cold_us": None, "p50_us": None,
                    "p95_us": None, "peak_rss_kib": None, "artifact_bytes": None,
                    "input_count": len(manifest["inputs"]), "input_bytes": total_input_bytes,
                    "manifest_sha256": manifest["manifest_sha256"],
                    "reason": f"replay-exec-failed:{type(exc).__name__}",
                }
        us = max(1, elapsed_ns // 1000)
        if cold_us is None:
            cold_us = us
        if peak_bytes is not None and peak_bytes > 0:
            kib = max(1, peak_bytes // 1024)
            max_rss_kib = kib if max_rss_kib is None else max(max_rss_kib, kib)
        art_bytes = fresh_out.stat().st_size
        if idx >= warmups:
            samples_us.append(us)

    return {
        "lang": "simple",
        "linker_engine": manifest["linker_engine"],
        "link_strategy": manifest["link_strategy"],
        "status": "complete",
        "samples": len(samples_us),
        "cold_us": cold_us,
        "p50_us": _median_us(samples_us),
        "p95_us": _percentile_us(samples_us, 95),
        "peak_rss_kib": max_rss_kib,
        "artifact_bytes": art_bytes,
        "input_count": len(manifest["inputs"]),
        "input_bytes": total_input_bytes,
        "manifest_sha256": manifest["manifest_sha256"],
        "reason": "measured-link-replay",
    }


def _go_replay_lanes(go_bin, root, scratch, runs, warmups, timeout):
    """Capture Go compile/link actions via profile_go_build_actions and replay each independently."""
    unavailable_compile = {
        "lang": "go", "action_kind": "compile", "status": "unavailable", "samples": 0,
        "cold_us": None, "p50_us": None, "p95_us": None, "peak_rss_kib": None,
        "artifact_bytes": None, "input_count": 0, "input_bytes": 0,
        "manifest_sha256": "unavailable", "reason": "toolchain-not-found",
    }
    unavailable_link = {
        "lang": "go", "linker_engine": "go-link", "link_strategy": "native", "status": "unavailable",
        "samples": 0, "cold_us": None, "p50_us": None, "p95_us": None,
        "peak_rss_kib": None, "artifact_bytes": None, "input_count": 0, "input_bytes": 0,
        "manifest_sha256": "unavailable", "reason": "toolchain-not-found",
    }
    if not go_bin or not Path(go_bin).is_file():
        return unavailable_compile, unavailable_link

    work_dir = scratch / "go_replay"
    work_dir.mkdir(parents=True, exist_ok=True)
    seed_go = work_dir / "seed.go"
    hello_go = work_dir / "hello.go"
    seed_go.write_text('package main\nimport "fmt"\nfunc main() { fmt.Println("Warm dependency seed") }\n', encoding="utf-8")
    hello_go.write_text('package main\nimport "fmt"\nfunc main() { fmt.Println("Hello, world!") }\n', encoding="utf-8")

    # Capture Go compile & link actions using a private GOCACHE + -toolexec action recorder.
    recorder = Path(__file__).with_name("profile_go_build_actions.py")
    action_dir = work_dir / "actions"
    action_dir.mkdir(exist_ok=True)
    cache_dir = work_dir / "gocache"
    tmp_dir = work_dir / "gotmp"
    tmp_dir.mkdir(exist_ok=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith("GO")}
    env.update({
        "GOCACHE": str(cache_dir),
        "GOTMPDIR": str(tmp_dir),
        "TMPDIR": str(tmp_dir),
        "TMP": str(tmp_dir),
        "TEMP": str(tmp_dir),
        "GOENV": "off",
        "GOFLAGS": "",
        "CGO_ENABLED": "0",
        "GO111MODULE": "off",
        "GOTOOLCHAIN": "local",
        "GOMAXPROCS": "2",
        "GO_HELLO_ACTION_DIR": str(action_dir),
    })
    wrapper = f'"{sys.executable}" "{recorder}" --record'
    ext = ".exe" if os.name == "nt" else ""
    seed_run = subprocess.run([str(go_bin), "build", "-o", str(work_dir / f"seed{ext}"), str(seed_go)],
                              cwd=work_dir, env=env, capture_output=True, timeout=timeout)
    if seed_run.returncode != 0:
        err = {"reason": f"go-seed-failed:{seed_run.returncode}"}
        return {**unavailable_compile, "status": "failed", **err}, {**unavailable_link, "status": "failed", **err}
    for p in action_dir.glob("*.sdn"):
        p.unlink()

    build_run = subprocess.run(
        [str(go_bin), "build", "-work", "-p=2", "-buildvcs=false", "-toolexec", wrapper,
         "-o", str(work_dir / f"hello{ext}"), str(hello_go)],
        cwd=work_dir, env=env, capture_output=True, timeout=timeout, text=True,
    )
    if build_run.returncode != 0:
        err = {"reason": f"go-capture-failed:{build_run.returncode}"}
        return {**unavailable_compile, "status": "failed", **err}, {**unavailable_link, "status": "failed", **err}

    compile_traces = sorted(action_dir.glob("*.compile.sdn"))
    link_traces = sorted(action_dir.glob("*.link.sdn"))
    if not compile_traces or not link_traces:
        err = {"reason": "go-action-trace-missing"}
        return {**unavailable_compile, "status": "unavailable", **err}, {**unavailable_link, "status": "unavailable", **err}

    def _replay_action(trace_path, kind):
        parsed = parse_sdn_document(trace_path.read_text(encoding="utf-8"))
        tool = parsed["scalars"].get("tool", "")
        cwd_str = parsed["scalars"].get("working_directory", str(work_dir))
        cwd_path = Path(cwd_str) if Path(cwd_str).is_dir() else work_dir
        args = [row.get("value", "") for row in parsed["tables"].get("arguments", [])]
        inputs = parsed["tables"].get("inputs", [])
        in_bytes = sum(int(r.get("bytes", 0)) for r in inputs if str(r.get("bytes", "")).isdigit())
        msha = digest(trace_path)
        if not tool or not Path(tool).is_file() or not args:
            return {"status": "failed", "samples": 0, "cold_us": None, "p50_us": None, "p95_us": None,
                    "peak_rss_kib": None, "artifact_bytes": None, "input_count": len(inputs),
                    "input_bytes": in_bytes, "manifest_sha256": msha, "reason": "invalid-go-action-trace"}
        samples_us = []
        cold_us = None
        max_rss_kib = None
        art_bytes = None
        for idx in range(warmups + runs):
            out_file = work_dir / f"replay_{kind}_{idx}{ext if kind == 'link' else '.a'}"
            if out_file.exists():
                out_file.unlink()
            argv = [tool, *rewrite_output_argv(args, out_file)]
            elapsed_ns, rc, _, _, peak_bytes = compile_direct(argv, cwd_path, env, timeout)
            if rc != 0 or not out_file.is_file() or out_file.stat().st_size == 0:
                return {"status": "failed", "samples": idx, "cold_us": None, "p50_us": None, "p95_us": None,
                        "peak_rss_kib": None, "artifact_bytes": None, "input_count": len(inputs),
                        "input_bytes": in_bytes, "manifest_sha256": msha, "reason": f"go-{kind}-replay-exit-{rc}"}
            if kind == "link":
                try:
                    run_sample([str(out_file)], b"", b"Hello, world!\n", b"", 0, 20)
                except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
                    return {"status": "failed", "samples": idx, "cold_us": None, "p50_us": None, "p95_us": None,
                            "peak_rss_kib": None, "artifact_bytes": None, "input_count": len(inputs),
                            "input_bytes": in_bytes, "manifest_sha256": msha, "reason": f"go-link-exec:{type(exc).__name__}"}
            us = max(1, elapsed_ns // 1000)
            if cold_us is None:
                cold_us = us
            if peak_bytes is not None and peak_bytes > 0:
                kib = max(1, peak_bytes // 1024)
                max_rss_kib = kib if max_rss_kib is None else max(max_rss_kib, kib)
            art_bytes = out_file.stat().st_size
            if idx >= warmups:
                samples_us.append(us)
        return {"status": "complete", "samples": len(samples_us), "cold_us": cold_us,
                "p50_us": _median_us(samples_us), "p95_us": _percentile_us(samples_us, 95),
                "peak_rss_kib": max_rss_kib, "artifact_bytes": art_bytes,
                "input_count": len(inputs), "input_bytes": in_bytes,
                "manifest_sha256": msha, "reason": "measured-go-action-replay"}

    c_res = _replay_action(compile_traces[-1], "compile")
    l_res = _replay_action(link_traces[-1], "link")
    return ({"lang": "go", "action_kind": "compile", **c_res},
            {"lang": "go", "linker_engine": "go-link", "link_strategy": "native", **l_res})


def run_isolated_replay_lanes(root, scratch, runs, warmups, timeout,
                              simple_compiler=None, simple_backend="llvm", simple_target="",
                              link_replay_manifest=None, go_bin=None):
    """Run isolated compile-only and link-only replay lanes for Simple and Go."""
    compile_rows = []
    link_rows = []

    # 1) Simple compile-only (--emit-object)
    if simple_compiler is not None and Path(simple_compiler).is_file():
        compiler = physical_tool_path(Path(simple_compiler))
        project = create_project(scratch / "compile_only", "simple", "simple")
        prepare_source(project, "simple", "compile-only", "cold_project")
        env = compile_environment(root, project, scratch / "compile_only_shared")
        (scratch / "compile_only_shared" / "runtime").mkdir(parents=True, exist_ok=True)
        env.update({"SIMPLE_SCV_INVENTORY_COLD_INIT": "0", "SIMPLE_SCV_FREEZE_FALLBACK": "1"})
        for _k in ("SIMPLE_LLVM_MINGW_ROOT", "SIMPLE_LLVM_BIN"):
            if os.environ.get(_k):
                env[_k] = os.environ[_k]
        target_args = ["--target", simple_target] if simple_target else []
        samples_us = []
        cold_us = None
        max_rss_kib = None
        art_bytes = None
        fail_reason = None
        for idx in range(warmups + runs):
            obj_path = project / f"hello_{idx}.o"
            if obj_path.exists():
                obj_path.unlink()
            argv = [str(compiler), "native-build", *target_args, "--source", "src",
                    "--entry", "src/main.spl", "--entry-closure", "--emit-object",
                    "--backend", simple_backend, "--threads", "1",
                    "--cache-dir", str(project / "cache"), "--output", str(obj_path)]
            try:
                elapsed_ns, rc, _, _, peak_bytes = compile_direct(argv, project, env, timeout)
            except (OSError, subprocess.TimeoutExpired) as exc:
                fail_reason = type(exc).__name__
                break
            if rc != 0 or not obj_path.is_file() or obj_path.stat().st_size == 0:
                fail_reason = f"emit-object-exit-{rc}"
                break
            us = max(1, elapsed_ns // 1000)
            if cold_us is None:
                cold_us = us
            if peak_bytes is not None and peak_bytes > 0:
                kib = max(1, peak_bytes // 1024)
                max_rss_kib = kib if max_rss_kib is None else max(max_rss_kib, kib)
            art_bytes = obj_path.stat().st_size
            if idx >= warmups:
                samples_us.append(us)
        if fail_reason is None and len(samples_us) == runs:
            compile_rows.append({
                "lang": "simple", "action_kind": "emit-object", "status": "complete",
                "samples": len(samples_us), "cold_us": cold_us,
                "p50_us": _median_us(samples_us), "p95_us": _percentile_us(samples_us, 95),
                "peak_rss_kib": max_rss_kib, "artifact_bytes": art_bytes,
                "input_count": 1, "input_bytes": source_path(project, "simple").stat().st_size,
                "manifest_sha256": digest(source_path(project, "simple")), "reason": "measured-compile-only",
            })
        else:
            compile_rows.append({
                "lang": "simple", "action_kind": "emit-object", "status": "failed",
                "samples": len(samples_us), "cold_us": None, "p50_us": None, "p95_us": None,
                "peak_rss_kib": None, "artifact_bytes": None, "input_count": 1,
                "input_bytes": source_path(project, "simple").stat().st_size,
                "manifest_sha256": digest(source_path(project, "simple")),
                "reason": fail_reason or "incomplete-samples",
            })
    else:
        compile_rows.append({
            "lang": "simple", "action_kind": "emit-object", "status": "unavailable",
            "samples": 0, "cold_us": None, "p50_us": None, "p95_us": None,
            "peak_rss_kib": None, "artifact_bytes": None, "input_count": 0, "input_bytes": 0,
            "manifest_sha256": "unavailable", "reason": "compiler-not-found",
        })

    # 2) Simple link-only replay consuming SIMPLE_LINK_REPLAY_MANIFEST_OUT
    link_rows.append(replay_simple_link_manifest(link_replay_manifest, scratch / "simple_link_replay", runs, warmups, timeout))

    # 3) Go compile-only and link-only replay
    go_compile, go_link = _go_replay_lanes(go_bin, root, scratch, runs, warmups, timeout)
    compile_rows.append(go_compile)
    link_rows.append(go_link)

    return compile_rows, link_rows


def generate_minimal_web_app_sources(base_dir):
    """Create minimal equivalent Bun and Go web app fixtures for build + first-200 probing."""
    base = Path(base_dir)
    bun_dir = base / "bun"
    go_dir = base / "go"
    bun_dir.mkdir(parents=True, exist_ok=True)
    go_dir.mkdir(parents=True, exist_ok=True)

    (bun_dir / "hello.ts").write_text('console.log("hello");\n', encoding="utf-8")
    (bun_dir / "server.ts").write_text(
        'const port = Number(process.env.PORT || "0");\n'
        'const server = Bun.serve({\n'
        '  hostname: "127.0.0.1",\n'
        '  port,\n'
        '  fetch(req) {\n'
        '    const url = new URL(req.url);\n'
        '    if (url.pathname === "/health") {\n'
        '      return new Response(\'{"status":"ok","runtime":"bun"}\', { headers: { "content-type": "application/json" } });\n'
        '    }\n'
        '    if (url.pathname === "/api/items") {\n'
        '      return new Response(\'[{"id":1,"name":"alpha"},{"id":2,"name":"beta"}]\', { headers: { "content-type": "application/json" } });\n'
        '    }\n'
        '    return new Response("<!doctype html><html><body><h1>Simple Web Bench</h1></body></html>", { headers: { "content-type": "text/html" } });\n'
        '  },\n'
        '});\n'
        'console.log(`READY port=${server.port}`);\n',
        encoding="utf-8",
    )
    (go_dir / "main.go").write_text(
        'package main\n'
        'import ("fmt"; "net"; "net/http"; "os")\n'
        'func main() {\n'
        '  port := os.Getenv("PORT")\n'
        '  if port == "" { port = "0" }\n'
        '  ln, err := net.Listen("tcp", "127.0.0.1:" + port)\n'
        '  if err != nil { panic(err) }\n'
        '  mux := http.NewServeMux()\n'
        '  mux.HandleFunc("/health", func(w http.ResponseWriter, r *http.Request) {\n'
        '    w.Header().Set("Content-Type", "application/json")\n'
        '    w.Write([]byte(`{"status":"ok","runtime":"go"}`))\n'
        '  })\n'
        '  mux.HandleFunc("/api/items", func(w http.ResponseWriter, r *http.Request) {\n'
        '    w.Header().Set("Content-Type", "application/json")\n'
        '    w.Write([]byte(`[{"id":1,"name":"alpha"},{"id":2,"name":"beta"}]`))\n'
        '  })\n'
        '  mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {\n'
        '    w.Header().Set("Content-Type", "text/html")\n'
        '    w.Write([]byte("<!doctype html><html><body><h1>Simple Web Bench</h1></body></html>"))\n'
        '  })\n'
        '  fmt.Printf("READY port=%d\\n", ln.Addr().(*net.TCPAddr).Port)\n'
        '  http.Serve(ln, mux)\n'
        '}\n',
        encoding="utf-8",
    )
    return {"bun_hello": bun_dir / "hello.ts", "bun_server": bun_dir / "server.ts", "go_server": go_dir / "main.go"}


def measure_web_app_first_200(argv, cwd, env, warmups, runs, timeout, expected_health_body, artifact_bytes=0):
    """Measure process launch to first verified HTTP 200 /health + /api/items response."""
    samples_us = []
    cold_us = None
    max_rss_kib = None
    for idx in range(warmups + runs):
        port = _free_tcp_port()
        proc_env = dict(env, PORT=str(port))
        start_ns = time.monotonic_ns()
        with subprocess.Popen(argv, cwd=cwd, env=proc_env, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                              start_new_session=os.name == "posix") as child:
            try:
                deadline = start_ns + int(timeout * 1_000_000_000)
                first_200_ns = None
                while time.monotonic_ns() < deadline:
                    if child.poll() is not None:
                        _, err = child.communicate(timeout=5)
                        return {"status": "failed", "samples": idx, "cold_us": None, "p50_us": None,
                                "p95_us": None, "peak_rss_kib": None, "artifact_bytes": artifact_bytes,
                                "reason": f"server-exited-{child.returncode}:{err.decode('utf-8','replace')[:80]}"}
                    try:
                        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=1.0)
                        conn.request("GET", "/health")
                        resp = conn.getresponse()
                        body = resp.read()
                        conn.close()
                        if resp.status == 200 and body == expected_health_body:
                            conn2 = http.client.HTTPConnection("127.0.0.1", port, timeout=1.0)
                            conn2.request("GET", "/api/items")
                            resp2 = conn2.getresponse()
                            body2 = resp2.read()
                            conn2.close()
                            if resp2.status == 200 and body2 == b'[{"id":1,"name":"alpha"},{"id":2,"name":"beta"}]':
                                first_200_ns = time.monotonic_ns() - start_ns
                                break
                    except OSError:
                        pass
                    time.sleep(0.005)
                if first_200_ns is None:
                    return {"status": "failed", "samples": idx, "cold_us": None, "p50_us": None,
                            "p95_us": None, "peak_rss_kib": None, "artifact_bytes": artifact_bytes,
                            "reason": "first-200-timeout"}
                peak = windows_peak(child)
                if peak is not None and peak > 0:
                    kib = max(1, peak // 1024)
                    max_rss_kib = kib if max_rss_kib is None else max(max_rss_kib, kib)
                us = max(1, first_200_ns // 1000)
                if cold_us is None:
                    cold_us = us
                if idx >= warmups:
                    samples_us.append(us)
            finally:
                stop_child(child)
    return {
        "status": "complete",
        "samples": len(samples_us),
        "cold_us": cold_us,
        "p50_us": _median_us(samples_us),
        "p95_us": _percentile_us(samples_us, 95),
        "peak_rss_kib": max_rss_kib,
        "artifact_bytes": artifact_bytes,
        "reason": "measured-http-200",
    }


def run_bun_and_go_web_matrix(scratch, runs, warmups, timeout, bun_bin=None, go_bin=None):
    """Measure Bun 1.4.5 (run, build, build --compile, web app) and Go 1.27.4 comparators."""
    fixtures = generate_minimal_web_app_sources(scratch / "web_fixtures")
    rows = []
    ext = ".exe" if os.name == "nt" else ""

    bun_bin_resolved = None
    if bun_bin:
        p = Path(bun_bin)
        if p.is_file():
            bun_bin_resolved = physical_tool_path(p)
        else:
            found = shutil.which(str(bun_bin)) or shutil.which(p.name)
            if found:
                bun_bin_resolved = physical_tool_path(Path(found))
    if bun_bin_resolved and bun_bin_resolved.is_file():
        bun_bin = bun_bin_resolved
        bun_ver = subprocess.check_output([str(bun_bin), "--version"], text=True).strip()
        bun_env = dict(os.environ)

        # 1. bun run
        res = _measure_command_samples(
            [str(bun_bin), "run", str(fixtures["bun_hello"])],
            fixtures["bun_hello"].parent, bun_env, warmups, runs, timeout,
            expected_stdout=b"hello\n",
            validate_artifact=lambda: (True, fixtures["bun_hello"].stat().st_size, ""),
        )
        rows.append({"workload": "bun_run_hello", "peer": "bun", "phase": "run",
                     "peer_version": bun_ver, "checksum": "hello", **res})

        # 2. bun build (bundle)
        bundle_js = scratch / "web_fixtures" / "bun" / "hello.bundle.js"
        res = _measure_command_samples(
            [str(bun_bin), "build", str(fixtures["bun_hello"]), "--outfile", str(bundle_js)],
            fixtures["bun_hello"].parent, bun_env, 0, max(1, min(runs, 3)), timeout,
            validate_artifact=lambda: (bundle_js.is_file() and bundle_js.stat().st_size > 0,
                                       bundle_js.stat().st_size if bundle_js.is_file() else 0, "missing-bundle"),
        )
        rows.append({"workload": "bun_build_bundle", "peer": "bun", "phase": "compile",
                     "peer_version": bun_ver, "checksum": "none", **res})

        # 3. bun build --compile (standalone)
        compiled_exe = scratch / "web_fixtures" / "bun" / f"hello_bun{ext}"
        res = _measure_command_samples(
            [str(bun_bin), "build", str(fixtures["bun_hello"]), "--compile", "--outfile", str(compiled_exe)],
            fixtures["bun_hello"].parent, bun_env, 0, max(1, min(runs, 3)), timeout,
            validate_artifact=lambda: (compiled_exe.is_file() and compiled_exe.stat().st_size > 0,
                                       compiled_exe.stat().st_size if compiled_exe.is_file() else 0, "missing-compiled-exe"),
        )
        rows.append({"workload": "bun_build_compile", "peer": "bun", "phase": "compile",
                     "peer_version": bun_ver, "checksum": "none", **res})

        if compiled_exe.is_file():
            res = _measure_command_samples(
                [str(compiled_exe)], compiled_exe.parent, bun_env, warmups, runs, timeout,
                expected_stdout=b"hello\n",
                validate_artifact=lambda: (True, compiled_exe.stat().st_size, ""),
            )
            rows.append({"workload": "bun_compiled_run", "peer": "bun", "phase": "startup",
                         "peer_version": bun_ver, "checksum": "hello", **res})

        # 4. bun minimal web app build + first-200
        web_bundle = scratch / "web_fixtures" / "bun" / "server.bundle.js"
        res = _measure_command_samples(
            [str(bun_bin), "build", str(fixtures["bun_server"]), "--outfile", str(web_bundle)],
            fixtures["bun_server"].parent, bun_env, 0, max(1, min(runs, 3)), timeout,
            validate_artifact=lambda: (web_bundle.is_file() and web_bundle.stat().st_size > 0,
                                       web_bundle.stat().st_size if web_bundle.is_file() else 0, "missing-web-bundle"),
        )
        rows.append({"workload": "web_app_build", "peer": "bun", "phase": "compile",
                     "peer_version": bun_ver, "checksum": "none", **res})

        if web_bundle.is_file():
            res = measure_web_app_first_200(
                [str(bun_bin), "run", str(web_bundle)], web_bundle.parent, bun_env,
                warmups, runs, timeout, b'{"status":"ok","runtime":"bun"}',
                artifact_bytes=web_bundle.stat().st_size,
            )
            rows.append({"workload": "web_app_first_200", "peer": "bun", "phase": "startup",
                         "peer_version": bun_ver, "checksum": "http200-ok", **res})
    else:
        for wk, ph in (("bun_run_hello", "run"), ("bun_build_bundle", "compile"),
                       ("bun_build_compile", "compile"), ("bun_compiled_run", "startup"),
                       ("web_app_build", "compile"), ("web_app_first_200", "startup")):
            rows.append({
                "workload": wk, "peer": "bun", "phase": ph, "peer_version": "unavailable",
                "status": "unavailable", "samples": 0, "cold_us": None, "p50_us": None,
                "p95_us": None, "peak_rss_kib": None, "artifact_bytes": None,
                "checksum": "none", "reason": "toolchain-not-found",
            })

    if go_bin and Path(go_bin).is_file():
        go_bin = physical_tool_path(Path(go_bin))
        go_ver = subprocess.check_output([str(go_bin), "version"], text=True).strip()
        go_exe = scratch / "web_fixtures" / "go" / f"web_go{ext}"
        go_env = dict(os.environ, CGO_ENABLED="0", GO111MODULE="off", GOTOOLCHAIN="local", GOMAXPROCS="2")
        res = _measure_command_samples(
            [str(go_bin), "build", "-buildvcs=false", "-o", str(go_exe), str(fixtures["go_server"])],
            fixtures["go_server"].parent, go_env, 0, max(1, min(runs, 3)), timeout,
            validate_artifact=lambda: (go_exe.is_file() and go_exe.stat().st_size > 0,
                                       go_exe.stat().st_size if go_exe.is_file() else 0, "missing-go-web-exe"),
        )
        rows.append({"workload": "web_app_build", "peer": "go", "phase": "compile",
                     "peer_version": go_ver, "checksum": "none", **res})
        if go_exe.is_file():
            res = measure_web_app_first_200(
                [str(go_exe)], go_exe.parent, go_env,
                warmups, runs, timeout, b'{"status":"ok","runtime":"go"}',
                artifact_bytes=go_exe.stat().st_size,
            )
            rows.append({"workload": "web_app_first_200", "peer": "go", "phase": "startup",
                         "peer_version": go_ver, "checksum": "http200-ok", **res})
    else:
        for wk, ph in (("web_app_build", "compile"), ("web_app_first_200", "startup")):
            rows.append({
                "workload": wk, "peer": "go", "phase": ph, "peer_version": "unavailable",
                "status": "unavailable", "samples": 0, "cold_us": None, "p50_us": None,
                "p95_us": None, "peak_rss_kib": None, "artifact_bytes": None,
                "checksum": "none", "reason": "toolchain-not-found",
            })

    return rows


def write_tsv_rows(path, cols, rows):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = []
    for row in rows:
        vals = []
        for col in cols:
            v = row.get(col)
            if v is None:
                vals.append("unavailable")
            else:
                vals.append(str(v).replace("\t", " ").replace("\r", " ").replace("\n", " "))
        lines.append("\t".join(vals))
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + ("\n" if lines else ""))


def sdn_receipt_to_json(sdn_path, json_path):
    """Convert a full-matrix SDN receipt into structured JSON with null for unavailable numerics."""
    doc = parse_sdn_document(Path(sdn_path).read_text(encoding="utf-8"))
    int_fields = {
        "runs", "warmups", "compile_runs", "runtime_bytes", "samples",
        "cold_us", "p50_us", "p95_us", "peak_rss_kib", "artifact_bytes",
        "scratch_bytes", "wall_us", "start_ms", "end_ms", "pid",
        "start_monotonic_ms", "end_monotonic_ms", "workers", "union_ms",
        "unattributed_ms", "count", "input_count", "input_bytes",
    }

    def _coerce(row):
        out = {}
        for k, v in row.items():
            if k in int_fields:
                if v in ("", "unavailable", None):
                    out[k] = None
                elif str(v).lstrip("-").isdigit():
                    out[k] = int(v)
                else:
                    out[k] = v
            else:
                out[k] = v
        return out

    payload = {}
    for k, v in doc["scalars"].items():
        if k == "format":
            payload[k] = "json"
        elif k in int_fields and str(v).lstrip("-").isdigit():
            payload[k] = int(v)
        else:
            payload[k] = v
    payload["format"] = "json"
    for table_name, rows in doc["tables"].items():
        payload[table_name] = [_coerce(row) for row in rows]
    Path(json_path).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def write_receipt(path, report, json_export, output_format="sdn"):
    # SDN table form is the primary receipt. JSON is an explicit
    # interoperability export for external analysis tools.
    metadata = [{"key": key, "value": value} for key, value in report.items()
                if isinstance(value, (str, bool, int, float)) or value is None]
    for section in ("simple_profile", "language_cache_policy"):
        metadata.extend({"key": f"{section}.{key}", "value": value}
                        for key, value in report[section].items())
    lines = receipt_table("metadata", ("key", "value"), metadata)
    lines += [""] + receipt_table("unavailable", ("language",),
                                   [{"language": value} for value in report["unavailable"]])
    sample_fields = (
        "label", "language", "lane", "build_state", "warmup", "status", "error_phase", "error",
        "compile_ns", "exit", "memory_status", "peak_working_set_bytes",
        "runtime_objects_before", "runtime_objects_unchanged", "runtime_cache_hit", "empty_app_cache",
        "source_sha256", "prior_source_sha256", "artifact_bytes", "artifact_sha256",
        "prior_artifact_sha256", "retained_artifact", "validated_stdout_sha256",
        "validated_stderr_bytes", "validated_exit", "exact_restore", "cwd", "project_cache",
    )
    lines += [""] + receipt_table("samples", sample_fields, report["rows"])
    commands = [{"label": row["label"], "ordinal": i, "arg": arg}
                for row in report["rows"] for i, arg in enumerate(row["argv"])]
    lines += [""] + receipt_table("commands", ("label", "ordinal", "arg"), commands)
    if "summary" in report:
        fields = ("language", "lane", "status", "samples", "p50_ns", "p95_ns",
                  "peak_working_set_bytes", "artifact_bytes_min", "artifact_bytes_max", "exact_restores")
        lines += [""] + receipt_table("summary", fields, report["summary"])
        lines += [""] + receipt_table("comparisons", ("lane", "reference", "time_ratio_simple_over_reference_p50", "time_ratio_simple_over_reference_p95"),
                                      report["comparisons"])
    if output_format == "json":
        temporary = path.with_suffix(".tmp")
        temporary.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        temporary.replace(path)
        return
    temporary = path.with_suffix(".tmp")
    temporary.write_text("\n".join(lines) + "\n", encoding="utf-8")
    temporary.replace(path)
    if json_export:
        path.with_suffix(".json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


def selftest():
    # These are orchestration/control assertions, not language timings.
    with tempfile.TemporaryDirectory() as directory:
        parent = Path(directory)
        a = create_project(parent, "r1", "c")
        b = create_project(parent, "r2", "c")
        assert a != b and (a / "cache").is_dir() and (b / "cache").is_dir()
        cold = prepare_source(a, "c", "r1", "cold_project")
        assert digest(source_path(a, "c")) == cold
        warm = digest(source_path(a, "c"))
        changed = prepare_source(a, "c", "r1", "changed_input")
        assert warm == cold and changed != cold
        assert prepare_source(b, "c", "r2", "cold_project") != cold
        assert expected("cold_project") == expected("warm_unchanged")
        assert expected("changed_input") != expected("warm_unchanged")
        assert cache_lane_error("cold_project", cold, None, True) == "unexpected-exact-restore-on-cold-project"
        assert cache_lane_error("warm_unchanged", changed, warm, False) == "cache-lane-source-identity-mismatch"
        assert cache_lane_error("changed_input", warm, warm, False) == "cache-lane-source-identity-mismatch"
        assert cache_lane_error("warm_unchanged", warm, warm, False) is None
        assert cache_lane_error("changed_input", changed, warm, True, "new", "old") == "unexpected-exact-restore-on-changed-input"
        assert cache_lane_error("warm_unchanged", warm, warm, True, "new", "old") == "exact-restored-artifact-identity-mismatch"
        assert cache_lane_error("warm_unchanged", warm, warm, True, "old", "old") is None
        real = [sys.executable, "-c", "import sys; sys.stdout.buffer.write(b'Hello World\\n')"]
        elapsed, code, out, err, _ = compile_direct(real, a, dict(os.environ), 10)
        assert elapsed > 0 and (code, out, err) == (0, expected("cold_project"), b"")
        run_sample(real, b"", expected("cold_project"), b"", 0, 10)
        try:
            run_sample(real, b"", expected("changed_input"), b"", 0, 10)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted stale output")
        receipt = parent / "selftest.sdn"
        report = {"schema": "control", "simple_profile": {}, "language_cache_policy": {},
                  "rows": [{"label": "test,quoted", "argv": ["a b", 'c"d'], "status": "unavailable"}],
                  "unavailable": ["simple"]}
        write_receipt(receipt, report, False)
        text = receipt.read_text()
        assert '"test,quoted"' in text and '"a b"' in text and '"c\\\"d"' in text
        assert not receipt.with_suffix(".json").exists()
        write_receipt(receipt, report, True)
        assert json.loads(receipt.with_suffix(".json").read_text()) == report
        assert (a / "user").is_dir() and (b / "user").is_dir()
        discovered = parent / "gcc"
        actual = discovered.with_suffix(".exe")
        actual.write_bytes(b"tool-identity")
        assert physical_tool_path(discovered, windows=True) == actual.resolve()
        assert digest(physical_tool_path(discovered, windows=True)) == digest(actual)
        assert physical_tool_path(discovered, windows=False) == discovered.resolve()
        assert qualification_status([], set(), True) == "unavailable"
        assert qualification_status([{"status": "complete"}], set(), True) == "partial-controls"
        assert qualification_status([{"status": "complete"}] * 9, set(), True) == "complete"
        assert qualification_status([{"status": "complete"}], set(), False) == "failed"
        assert post_provenance(parent, parent / "absent.env", Path(sys.executable),
                               parent, 10) == "failed"
    with tempfile.TemporaryDirectory() as temporary:
        shared = Path(temporary)
        runtime = shared / "runtime"
        runtime.mkdir()
        assert runtime_objects(shared) == {}
        (runtime / "unused.log").write_bytes(b"log")
        assert runtime_objects(shared) == {}
        obj = runtime / "core.obj"
        obj.write_bytes(b"before")
        original = runtime_objects(shared)
        assert original == {"core.obj": digest(obj)}
        obj.write_bytes(b"after")
        assert runtime_objects(shared) != original
        marker = b"[RT-COMPILE] warm cache hit (1 entries) dir=" + os.fsencode(runtime)
        assert complete_runtime_hit(marker, shared, original)
        assert not complete_runtime_hit(b"[RT-COMPILE] cache hit: core.c", shared, original)
        assert not complete_runtime_hit(marker.replace(b"1 entries", b"2 entries"), shared, original)
        assert not complete_runtime_hit(marker + b"-other", shared, original)
        assert not complete_runtime_hit(marker, shared, {})
        assert not complete_runtime_hit(marker + b"\n" + marker, shared, original)
        assert not complete_runtime_hit(marker + b"\n[RT-COMPILE] cache hit: core.c", shared, original)

        # W5 controls: 2x2x2 factorial specs, replay manifest parsing & execution,
        # minimal web app HTTP-200 probe, and SDN-default / explicit-JSON export.
        specs = factorial_packaging_specs()
        assert len(specs) == 8
        assert len({(s["compiler_packaging"], s["linker_invocation"], s["target_runtime_linkage"]) for s in specs}) == 8
        assert all(s["simple_runtime_c_profile"] == "core" for s in specs)
        assert any(s["simple_linker"] == "internal" and s["simple_link_strategy"] == "latency" and s["simple_runtime_shared"] == "0" for s in specs)
        assert any(s["simple_linker"] == "lld" and s["simple_link_strategy"] == "throughput" and s["simple_runtime_shared"] == "1" for s in specs)

        f_rows = run_factorial_packaging_sweep(
            shared, shared / "fac_scratch", shared / "fac_ev", 1, 0, 10,
            static_compiler=None, shared_compiler=None, default_compiler=None,
        )
        assert len(f_rows) == 8 and all(r["status"] == "unavailable" and r["p50_us"] is None for r in f_rows)

        # Replay manifest fixture using python as the mock linker producing a runnable script/exe wrapper.
        replay_dir = shared / "replay_test"
        replay_dir.mkdir()
        obj_file = replay_dir / "main.o"
        obj_file.write_bytes(b"OBJ")
        linker_script = replay_dir / "mock_linker.py"
        linker_script.write_text(
            "import pathlib, sys\n"
            "out = pathlib.Path(sys.argv[sys.argv.index('-o') + 1])\n"
            "out.write_text('#!/usr/bin/env python3\\nprint(\"Hello Replay\")\\n', encoding='utf-8')\n"
            "out.chmod(0o755)\n",
            encoding="utf-8",
        )
        manifest_file = replay_dir / "simple-link-replay.sdn"
        manifest_file.write_text(
            "schema: simple-link-replay-manifest-v1\n"
            f'linker_bin: "{sys.executable}"\n'
            'linker_engine: "internal"\n'
            'link_strategy: "latency"\n'
            f'cwd: "{replay_dir.as_posix()}"\n'
            'expected_stdout: "Hello Replay"\n\n'
            "arguments |index, value|\n"
            f'    0, "{sys.executable}"\n'
            f'    1, "{linker_script.as_posix()}"\n'
            '    2, "-o"\n'
            '    3, "placeholder.out"\n\n'
            "inputs |path, sha256, bytes|\n"
            f'    "{obj_file.as_posix()}", "{digest(obj_file)}", {obj_file.stat().st_size}\n',
            encoding="utf-8",
        )
        parsed_m = parse_link_replay_manifest(manifest_file)
        assert parsed_m["linker_engine"] == "internal" and parsed_m["link_strategy"] == "latency"
        assert len(parsed_m["inputs"]) == 1 and len(parsed_m["argv"]) == 4
        assert rewrite_output_argv(["ld", "-o", "old", "a.o"], "new") == ["ld", "-o", "new", "a.o"]
        assert rewrite_output_argv(["ld", "--output=old"], "new") == ["ld", "--output=new"]

        absent_replay = replay_simple_link_manifest(None, replay_dir / "absent_out", 1, 0, 10)
        assert absent_replay["status"] == "unavailable" and absent_replay["reason"] == "link-replay-manifest-unavailable"

        # Test actual replay execution with a Windows/POSIX runnable python shim as linker output
        shim_linker = replay_dir / "exe_linker.py"
        shim_linker.write_text(
            "import pathlib, sys\n"
            "out = pathlib.Path(sys.argv[sys.argv.index('-o') + 1])\n"
            "out.write_bytes(b'HELLO_BIN')\n",
            encoding="utf-8",
        )
        exe_manifest = replay_dir / "exe-replay.sdn"
        exe_manifest.write_text(
            "schema: simple-link-replay-manifest-v1\n"
            f'linker_bin: "{sys.executable}"\n'
            'linker_engine: "lld"\n'
            'link_strategy: "throughput"\n'
            f'cwd: "{replay_dir.as_posix()}"\n\n'
            "arguments |index, value|\n"
            f'    0, "{sys.executable}"\n'
            f'    1, "{shim_linker.as_posix()}"\n'
            '    2, "-o"\n'
            '    3, "old.bin"\n\n'
            "inputs |path, sha256, bytes|\n"
            f'    "{obj_file.as_posix()}", "{digest(obj_file)}", {obj_file.stat().st_size}\n',
            encoding="utf-8",
        )
        good_replay = replay_simple_link_manifest(exe_manifest, replay_dir / "good_out", 2, 1, 10)
        assert good_replay["status"] == "complete" and good_replay["samples"] == 2
        assert good_replay["artifact_bytes"] == 9 and good_replay["input_bytes"] == 3

        # Web app HTTP-200 probe selftest using stdlib http.server
        web_fixtures = generate_minimal_web_app_sources(replay_dir / "web")
        assert web_fixtures["bun_server"].is_file() and web_fixtures["go_server"].is_file()
        py_srv = replay_dir / "py_srv.py"
        py_srv.write_text(
            "import http.server, os\n"
            "class H(http.server.BaseHTTPRequestHandler):\n"
            "  def do_GET(self):\n"
            "    body = b'{\"status\":\"ok\",\"runtime\":\"py\"}' if self.path == '/health' else b'[{\"id\":1,\"name\":\"alpha\"},{\"id\":2,\"name\":\"beta\"}]'\n"
            "    self.send_response(200); self.send_header('Content-Length', str(len(body))); self.end_headers(); self.wfile.write(body)\n"
            "  def log_message(self, *a): pass\n"
            "http.server.HTTPServer(('127.0.0.1', int(os.environ['PORT'])), H).serve_forever()\n",
            encoding="utf-8",
        )
        web_res = measure_web_app_first_200(
            [sys.executable, str(py_srv)], replay_dir, dict(os.environ), 0, 1, 10,
            b'{"status":"ok","runtime":"py"}', artifact_bytes=123,
        )
        assert web_res["status"] == "complete" and web_res["p50_us"] > 0 and web_res["artifact_bytes"] == 123

        # SDN -> JSON export verification
        sdn_in = replay_dir / "sample.sdn"
        json_out = replay_dir / "sample.json"
        sdn_in.write_text(
            'schema: "cross-language-full-matrix-v1"\nformat: "sdn"\nruns: 3\n\n'
            'factorial_matrix |cell_id, status, p50_us|\n'
            '    "F01", "unavailable", unavailable\n',
            encoding="utf-8",
        )
        sdn_receipt_to_json(sdn_in, json_out)
        converted = json.loads(json_out.read_text(encoding="utf-8"))
        assert converted["format"] == "json" and converted["runs"] == 3
        assert converted["factorial_matrix"][0]["p50_us"] is None
    print("cross_language_hello_cache_contract=true controls=49")
    return 0


def post_provenance(root, receipt, compiler, evidence, timeout):
    """Run the same content-bound verifier as admission, outside timing."""
    helper = Path(__file__).with_name("cross-language-compile-provenance.shs")
    shell = shutil.which("sh")
    if not shell:
        return "unavailable-shell"
    try:
        result = subprocess.run(
            [shell, "-c", '. "$1"; cross_language_compile_verify_provenance "$2" "$3" "$4"',
             "sh", helper.as_posix(), root.as_posix(), receipt.resolve().as_posix(),
             compiler.as_posix()], capture_output=True, timeout=max(timeout, 600))
    except (OSError, subprocess.TimeoutExpired) as error:
        (evidence / "post-provenance.stderr").write_text(str(error), encoding="utf-8")
        return "failed"
    (evidence / "post-provenance.stdout").write_bytes(result.stdout)
    (evidence / "post-provenance.stderr").write_bytes(result.stderr)
    return "passed" if result.returncode == 0 else "failed"


def qualification_status(summaries, failed, identity_stable):
    if failed or not identity_stable:
        return "failed"
    complete = sum(row["status"] == "complete" for row in summaries)
    if not complete:
        return "unavailable"
    return "complete" if complete == len(LANGUAGES) * len(LANES) else "partial-controls"


def run_w5_matrix(args):
    """Run W5 extensions (2x2x2 factorial, compile/link replay, Bun 1.4.5 / Go 1.27.4 web comparators)."""
    root = args.root.resolve()
    scratch = args.scratch.resolve()
    evidence = args.evidence.resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    evidence.mkdir(parents=True, exist_ok=True)

    static_compiler = args.simple_static_compiler
    shared_compiler = args.simple_shared_compiler
    default_compiler = args.simple

    if args.w5_lane in ("all", "factorial"):
        replay_dir = evidence / "link_replay_manifests"
        replay_dir.mkdir(parents=True, exist_ok=True)
        factorial_rows = run_factorial_packaging_sweep(
            root, scratch, evidence, args.runs, args.warmups, args.timeout,
            simple_backend=args.simple_backend, simple_target=args.simple_target,
            static_compiler=static_compiler, shared_compiler=shared_compiler,
            default_compiler=default_compiler,
            compiler_packaging_hint=args.compiler_packaging,
            shared_linker=args.shared_linker,
            runtime_c_profile=args.runtime_c_profile,
            replay_manifest_dir=replay_dir,
        )
        write_tsv_rows(
            args.factorial_tsv or (scratch / "factorial_matrix.tsv"),
            ("cell_id", "compiler_packaging", "linker_invocation", "target_runtime_linkage",
             "simple_linker", "simple_link_strategy", "simple_runtime_c_profile", "simple_runtime_shared",
             "requested_mode", "effective_mode", "status", "samples", "cold_us", "p50_us", "p95_us",
             "peak_rss_kib", "artifact_bytes", "reason"),
            factorial_rows,
        )

    if args.w5_lane in ("all", "replay"):
        manifest_candidate = args.link_replay_manifest
        if not manifest_candidate:
            captured = sorted((evidence / "link_replay_manifests").glob("*.link-replay.sdn"))
            if captured:
                manifest_candidate = captured[0]
        compile_rows, link_rows = run_isolated_replay_lanes(
            root, scratch, args.runs, args.warmups, args.timeout,
            simple_compiler=default_compiler or static_compiler or shared_compiler,
            simple_backend=args.simple_backend, simple_target=args.simple_target,
            link_replay_manifest=manifest_candidate, go_bin=args.go,
        )
        write_tsv_rows(
            args.compile_replay_tsv or (scratch / "compile_only_replay.tsv"),
            ("lang", "action_kind", "status", "samples", "cold_us", "p50_us", "p95_us",
             "peak_rss_kib", "artifact_bytes", "input_count", "input_bytes", "manifest_sha256", "reason"),
            compile_rows,
        )
        write_tsv_rows(
            args.link_replay_tsv or (scratch / "link_only_replay.tsv"),
            ("lang", "linker_engine", "link_strategy", "status", "samples", "cold_us", "p50_us", "p95_us",
             "peak_rss_kib", "artifact_bytes", "input_count", "input_bytes", "manifest_sha256", "reason"),
            link_rows,
        )

    if args.w5_lane in ("all", "bun-web"):
        bun_web_rows = run_bun_and_go_web_matrix(
            scratch, args.runs, args.warmups, args.timeout, bun_bin=args.bun, go_bin=args.go,
        )
        write_tsv_rows(
            args.bun_web_tsv or (scratch / "bun_web_matrix.tsv"),
            ("workload", "peer", "phase", "peer_version", "status", "samples", "cold_us",
             "p50_us", "p95_us", "peak_rss_kib", "artifact_bytes", "checksum", "reason"),
            bun_web_rows,
        )
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--mode", choices=("cache-lanes", "w5-matrix", "sdn-to-json"), default="cache-lanes")
    parser.add_argument("--w5-lane", choices=("all", "factorial", "replay", "bun-web"), default="all")
    parser.add_argument("--root", type=Path)
    parser.add_argument("--scratch", type=Path)
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--runs", type=int, default=9)
    parser.add_argument("--warmups", type=int, default=2)
    parser.add_argument("--timeout", type=float, default=300)
    parser.add_argument("--simple-backend", choices=("llvm", "cranelift"), default="cranelift")
    parser.add_argument("--simple-target", default="")
    parser.add_argument("--provenance", type=Path)
    parser.add_argument("--format", choices=("sdn", "json"), default="sdn")
    parser.add_argument("--json-export", action="store_true")
    parser.add_argument("--simple-static-compiler", type=Path)
    parser.add_argument("--simple-shared-compiler", type=Path)
    parser.add_argument("--compiler-packaging", default="")
    parser.add_argument("--shared-linker", default="lld")
    parser.add_argument("--runtime-c-profile", default="core")
    parser.add_argument("--link-replay-manifest", type=Path)
    parser.add_argument("--factorial-tsv", type=Path)
    parser.add_argument("--compile-replay-tsv", type=Path)
    parser.add_argument("--link-replay-tsv", type=Path)
    parser.add_argument("--bun-web-tsv", type=Path)
    parser.add_argument("--sdn-in", type=Path)
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--bun", type=Path)
    for language in LANGUAGES:
        parser.add_argument("--" + language, type=Path)
    args = parser.parse_args()
    if args.selftest:
        return selftest()
    if args.mode == "sdn-to-json":
        if not args.sdn_in or not args.json_out:
            parser.error("sdn-to-json requires --sdn-in and --json-out")
        sdn_receipt_to_json(args.sdn_in, args.json_out)
        return 0
    if args.mode == "w5-matrix":
        if not args.root or not args.scratch or not args.evidence or args.runs < 1 or args.warmups < 0:
            parser.error("w5-matrix requires --root, --scratch, --evidence, >=1 run, >=0 warmups")
        return run_w5_matrix(args)
    if not args.root or not args.scratch or not args.evidence or args.runs < 3 or args.warmups < 1:
        parser.error("cache campaign requires paths, >=3 measured rounds and >=1 warmup")
    root, scratch, evidence = (p.resolve() for p in (args.root, args.scratch, args.evidence))
    # The calling shell owns Stage3/4 admission; this adapter additionally
    # binds the exact configured tool bytes to its gate's recorded hashes.
    tools = {}
    for line in (evidence / "toolchains.tsv").read_text().splitlines():
        fields = line.split("\t")
        if len(fields) >= 6:
            tools[fields[0]] = fields
    binaries = {}
    for language in LANGUAGES:
        binary = getattr(args, language)
        if binary is None and language in tools and tools[language][1] == "available":
            raise ValueError("admitted-tool-not-supplied:" + language)
        if binary is not None:
            if language not in tools or tools[language][1] != "available":
                raise ValueError("tool-not-admitted:" + language)
            if language == "simple" and tools[language][5] != "admitted-provenance":
                raise ValueError("simple-provenance-gate-missing")
            binary = physical_tool_path(binary)
            if digest(binary) != tools[language][3]:
                raise ValueError("compiler-tool-identity-mismatch:" + language)
            binaries[language] = binary
    provenance_sha = None
    if "simple" in binaries:
        if args.provenance is None or not args.provenance.is_file():
            raise ValueError("simple-provenance-receipt-missing")
        provenance_sha = digest(args.provenance)
    shared = scratch / "shared-compiler-cache"
    shared.mkdir()
    for cache in ("runtime", "go-cache"):
        (shared / cache).mkdir()
    project_root = scratch / "hello-projects"
    project_root.mkdir()
    initial_revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    report = {
        "schema": "cross-language-hello-cache-campaign-v1",
        "tool_gate": str(evidence / "toolchains.tsv"),
        "source_revision": initial_revision,
        "producer_source_root": str(root),
        "simple_provenance_sha256": provenance_sha,
        "memory_metric": "direct-process-peak-working-set-bytes" if os.name == "nt" else "unavailable",
        "cache_policy": "fresh project cache; shared dependency-cache prepopulation attempted via checked distinct warmups; unchanged input with output absent; changed input prepared before timing",
        "shared_cache": str(shared), "rows": [],
        "simple_profile": {"backend": args.simple_backend, "target": args.simple_target or "compiler-default", "runtime_bundle": "core-c-bootstrap", "mode": "one-binary", "threads": 2},
        "language_cache_policy": {
            "simple": "explicit isolated project cache, private user cache, shared runtime object cache; cold exact-restore marker rejected; warm recovery marker recorded, not required",
            "go": "unique source comment per project in shared GOCACHE; dependencies prewarmed, action-hit/miss not directly observed",
            "c": "direct O2 compile; no persistent project cache configured",
        },
        "unavailable": [language for language in LANGUAGES if language not in binaries],
    }
    path = evidence / ("hello-cache-campaign.json" if args.format == "json" else "hello-cache-campaign.sdn")
    def persist():
        write_receipt(path, report, args.json_export, output_format=args.format)
    persist()
    failed = set()
    for round_no in range(-args.warmups, args.runs):
        previous_sources = {}
        previous_artifacts = {}
        warmup = round_no < 0
        round_id = f"warmup-{abs(round_no)}" if warmup else f"round-{round_no}"
        projects = {lang: create_project(project_root, round_id, lang)
                    for lang in binaries if lang not in failed}
        for lane in (LANES[:1] if warmup else LANES):
            order = list(projects)
            random.Random(741+round_no*13+LANES.index(lane)).shuffle(order)
            for language in order:
                if language in failed:
                    continue
                project = projects[language]
                if lane != "warm_unchanged":
                    prepare_source(project, language, round_id, lane)
                label = f"{round_id}-{language}-{lane}"
                row = build_sample(language, binaries[language], project, shared, root,
                                   evidence, label, lane, args.timeout, args.simple_backend, args.simple_target)
                row["warmup"] = warmup
                row["build_state"] = lane
                if lane == "cold_project":
                    row["build_state"] = ("cold_app_cold_dependency_cache"
                                          if round_no == -args.warmups
                                          else "fresh_app_after_dependency_warmup")
                if lane != "cold_project":
                    row["prior_source_sha256"] = previous_sources[language]
                    row["prior_artifact_sha256"] = previous_artifacts[language]
                    if row["status"] == "complete":
                        error = cache_lane_error(
                            lane, row["source_sha256"], previous_sources[language],
                            row.get("exact_restore", False), row["artifact_sha256"], previous_artifacts[language]
                        )
                        if error:
                            row.update(status="failed", error=error)
                if row["status"] == "complete":
                    previous_sources[language] = row["source_sha256"]
                    previous_artifacts[language] = row["artifact_sha256"]
                report["rows"].append(row)
                persist()
                if row["status"] != "complete":
                    failed.add(language)
    # Canonical source/content validation is intentionally repeated only after
    # measurement, before any timing summary can be admitted.
    report["post_provenance"] = (
        post_provenance(root, args.provenance, binaries["simple"], evidence, args.timeout)
        if "simple" in binaries else "not-applicable"
    )
    summaries = []
    for language in LANGUAGES:
        for lane in LANES:
            rows = [r for r in report["rows"] if r["language"] == language and
                    r["lane"] == lane and not r["warmup"] and r["status"] == "complete"]
            summary = {"language": language, "lane": lane, "samples": len(rows)}
            if len(rows) == args.runs:
                times = sorted(r["compile_ns"] for r in rows)
                peaks = [r["peak_working_set_bytes"] for r in rows if r["memory_status"] == "valid"]
                summary.update(status="complete", p50_ns=statistics.median(times),
                               p95_ns=times[(95*len(times)+99)//100-1],
                               peak_working_set_bytes=max(peaks) if len(peaks) == len(rows) else None,
                               artifact_bytes_min=min(r["artifact_bytes"] for r in rows),
                               artifact_bytes_max=max(r["artifact_bytes"] for r in rows),
                               exact_restores=sum(r["exact_restore"] for r in rows) if language == "simple" else None)
            else:
                summary["status"] = "unavailable" if language not in binaries else "failed"
            summaries.append(summary)
    report["summary"] = summaries
    # Tool identity changes invalidate all measurements, even if outputs pass.
    report["identity_stable"] = (
        report["post_provenance"] in ("passed", "not-applicable")
        and all(digest(path) == tools[lang][3] for lang,path in binaries.items())
        and subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip() == initial_revision
        and (provenance_sha is None or digest(args.provenance) == provenance_sha)
    )
    comparisons = []
    if not report["identity_stable"]:
        for summary in summaries:
            if summary["status"] == "complete":
                summary["status"] = "invalid-tool-identity"
                for field in ("p50_ns", "p95_ns", "peak_working_set_bytes", "artifact_bytes_min", "artifact_bytes_max", "exact_restores"):
                    summary.pop(field, None)
    if report["identity_stable"]:
        for lane in LANES:
            matched = {r["language"]: r for r in summaries
                       if r["lane"] == lane and r["status"] == "complete"}
            if "simple" in matched:
                for reference in ("c", "go"):
                    if reference in matched:
                        comparisons.append({
                            "lane": lane, "reference": reference,
                            "time_ratio_simple_over_reference_p50":
                                matched["simple"]["p50_ns"] / matched[reference]["p50_ns"],
                            "time_ratio_simple_over_reference_p95":
                                matched["simple"]["p95_ns"] / matched[reference]["p95_ns"],
                        })
    report["comparisons"] = comparisons
    report["qualification_status"] = qualification_status(summaries, failed, report["identity_stable"])
    fresh = [row for row in report["rows"] if row["language"] == "simple"
             and row["lane"] == "cold_project" and not row["warmup"]]
    admitted = (report["identity_stable"] and len(fresh) == args.runs and
                all(row["status"] == "complete" and row["empty_app_cache"]
                    and row["runtime_objects_before"] > 0 and row["runtime_objects_unchanged"]
                    and row["runtime_cache_hit"] and not row["exact_restore"] for row in fresh))
    report["fresh_app_warm_library_target_ns"] = 500_000_000
    report["fresh_app_warm_library_status"] = "unqualified"
    if admitted:
        worst = max(row["compile_ns"] for row in fresh)
        report["fresh_app_warm_library_max_ns"] = worst
        report["fresh_app_warm_library_status"] = (
            "passed" if worst <= report["fresh_app_warm_library_target_ns"] else "failed")
    persist()
    lines = ["# Direct Hello cache-lane compile campaign", "",
             f"- Source revision: {initial_revision}",
             f"- Fresh app with warm libraries, 500 ms per build: {report['fresh_app_warm_library_status']}",
             f"- Qualification: {report['qualification_status']}",
             f"- Post-measurement provenance: {report['post_provenance']}",
             f"- Source/tool identity stable: {report['identity_stable']}",
             f"- Raw receipt: {path}",
             "- Direct compiler launch, fixture preparation and output validation outside timing.",
             f"- Memory metric: {report['memory_metric']}; direct process only, not compiler tree.",
             "- Small sample p95 is descriptive, not tail qualification.",
             "- Cache policy: " + report["cache_policy"],
             "- Simple profile: " + json.dumps(report["simple_profile"]),
             "", "| Language | Lane | Status | N | p50 ms | p95 ms | Peak working set B | Artifact B min/max | Simple exact restore markers |",
             "|---|---|---|---:|---:|---:|---:|---:|---:|"]
    for row in summaries:
        status = row["status"] if report["identity_stable"] else "invalid-tool-identity"
        p50 = f"{row['p50_ns']/1e6:.3f}" if status == "complete" else "unavailable"
        p95 = f"{row['p95_ns']/1e6:.3f}" if status == "complete" else "unavailable"
        peak = row.get("peak_working_set_bytes") if status == "complete" else None
        restores = row.get("exact_restores") if status == "complete" else None
        sizes = f"{row['artifact_bytes_min']}/{row['artifact_bytes_max']}" if status == "complete" else "unavailable"
        lines.append(f"| {row['language']} | {row['lane']} | {status} | {row['samples']} | {p50} | {p95} | {peak if peak is not None else 'unavailable'} | {sizes} | {restores if restores is not None else 'unavailable'} |")
    for comp in comparisons:
        lines.append(f"- {comp['lane']}: Simple/{comp['reference']} p50 time ratio {comp['time_ratio_simple_over_reference_p50']:.3f}")
    (evidence / "report.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"hello_cache_campaign={path}")
    if "simple" in binaries and report["fresh_app_warm_library_status"] != "passed":
        return 1 if report["fresh_app_warm_library_status"] == "failed" else 2
    return {"failed": 1, "unavailable": 2}.get(report["qualification_status"], 0)


if __name__ == "__main__":
    raise SystemExit(main())
