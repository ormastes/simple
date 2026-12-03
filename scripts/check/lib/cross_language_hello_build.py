#!/usr/bin/env python3
"""Native Hello cache-lane runner, called by the cross-language compile admission gate.

Compilation uses direct argv, an isolated project and per-project output/cache.
The dependency cache is prepopulated by separately checked warmups. No claim
of actual cache restoration is inferred from speed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

from startup_process_measure import run_sample, stop_child

LANGUAGES = ("simple", "c", "go")
LANES = ("cold_project", "warm_unchanged", "changed_input")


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


def write_receipt(path, report, json_export):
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
    print("cross_language_hello_cache_contract=true controls=38")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--root", type=Path)
    parser.add_argument("--scratch", type=Path)
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--runs", type=int, default=9)
    parser.add_argument("--warmups", type=int, default=2)
    parser.add_argument("--timeout", type=float, default=300)
    parser.add_argument("--simple-backend", choices=("llvm", "cranelift"), default="cranelift")
    parser.add_argument("--simple-target", default="")
    parser.add_argument("--provenance", type=Path)
    parser.add_argument("--json-export", action="store_true")
    for language in LANGUAGES:
        parser.add_argument("--" + language, type=Path)
    args = parser.parse_args()
    if args.selftest:
        return selftest()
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
    path = evidence / "hello-cache-campaign.sdn"
    def persist():
        write_receipt(path, report, args.json_export)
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
