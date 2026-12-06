"""Exercise the production shared parser cache through three fresh native builds."""
import argparse
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

from cross_language_hello_build import command, compile_environment, create_project, digest, post_provenance


LIBRARY = "src/greeting.spl"
TRACE = re.compile(r"SHARED_PARSE_CAS\t(HIT|STORE|RACE_HIT)\tkey=([a-f0-9]{64})"
                   r"\tpayload_sha256=([a-f0-9]{64})\tpath=([^\r\n]+)")


def library_witness(log, action):
    identities = {(key, payload) for row in log.splitlines() if (match := TRACE.fullmatch(row))
                  for event, key, payload, path in [match.groups()] if event == action and path == LIBRARY}
    if len(identities) != 1:
        raise ValueError(f"expected one distinct {action} identity for {LIBRARY}, found {len(identities)}")
    return identities.pop()


def timed_compile(argv, project, env, timeout):
    started = time.monotonic_ns()
    compiled = subprocess.run(argv, cwd=project, env=env, capture_output=True, timeout=timeout)
    return compiled, time.monotonic_ns() - started


def fresh_target_met(elapsed_ns):
    return 0 <= elapsed_ns <= 500_000_000


def build_project(args, parent, shared, label, library_text, action, compiler_id):
    project = create_project(parent, label, "simple")
    library = project / LIBRARY
    library.write_bytes(f'pub fn greeting() -> text:\n    "{library_text}"\n'.encode())
    (project / "src/main.spl").write_bytes(
        f'use greeting.{{greeting}}\nfn main() -> i64:\n    print "{label}"\n    print greeting()\n    0\n'.encode())
    path = LIBRARY.encode()
    authority = project / "authority.txt"
    authority.write_bytes(f"file-hex:{len(path)}:{path.hex()}:0:{digest(library)}\n".encode())
    (project / "frontend").mkdir()
    env = compile_environment(args.root, project, shared)
    env.update({
        "SIMPLE_SHARED_PARSE_SOURCE_ROOT": project.as_posix(),
        "SIMPLE_SHARED_PARSE_SOURCE_AUTHORITY_PATH": authority.as_posix(),
        "SIMPLE_SHARED_PARSE_SOURCE_AUTHORITY_DIGEST": digest(authority),
        "SIMPLE_SHARED_PARSE_CAS_ROOT": (shared / "parse").as_posix(),
        # A digest of the entire admitted compiler conservatively partitions parser versions.
        "SIMPLE_SHARED_PARSE_CAS_PARSER_IDENTITY": compiler_id,
        "SIMPLE_SHARED_PARSE_CAS_TRACE": "1",
        "SIMPLE_FRONTEND_CACHE_DIR": (project / "frontend").as_posix(),
    })
    artifact = project / ("app.exe" if os.name == "nt" else "app")
    argv = command("simple", args.compiler, project, artifact, args.backend, args.target)
    compiled, elapsed_ns = timed_compile(argv, project, env, args.timeout)
    log = (compiled.stdout + b"\n" + compiled.stderr).decode(errors="replace")
    if compiled.returncode or not artifact.is_file() or "exact final artifact restored" in log:
        raise ValueError(f"{label}: fresh native compilation failed\n{log[-1500:]}")
    witness = library_witness(log, action)
    ran = subprocess.run([str(artifact)], cwd=project, env=env, capture_output=True, timeout=args.timeout)
    if (ran.returncode, ran.stdout, ran.stderr) != (0, f"{label}\n{library_text}\n".encode(), b""):
        raise ValueError(f"{label}: freshly built application output mismatch")
    print(f"{label} {action} key={witness[0]} payload={witness[1]} compile_link_ns={elapsed_ns}")
    return witness, elapsed_ns



POST_MIR_HIT = re.compile(r"native-post-mir-cache-hit-v2 module=([^ ]+) artifact=([a-f0-9]{64})")
POST_MIR_ELIGIBLE = re.compile(r"native-post-mir-leaf-v2 eligible module=([^ ]+)")


def post_mir_trace(log):
    hits = {(match.group(1), match.group(2)) for line in log.splitlines()
            if (match := POST_MIR_HIT.fullmatch(line))}
    eligible = {match.group(1) for line in log.splitlines()
                if (match := POST_MIR_ELIGIBLE.fullmatch(line))}
    return hits, eligible


def post_mir_cache_rows(cache_root):
    files = sorted(path for path in cache_root.rglob("*.o") if path.is_file() and not path.is_symlink())
    if not files or len(files) > 10000:
        raise ValueError("missing or unbounded v2 native object namespace")
    return {path.relative_to(cache_root).as_posix(): (digest(path), path.stat().st_size,
            path.stat().st_ino, path.stat().st_mtime_ns) for path in files}


def post_mir_leaf_hit(prime, fresh, hits, eligible):
    if eligible != {"greeting"} or len(hits) != 1:
        raise ValueError("expected exactly the actual plain greeting leaf and one accepted cache hit")
    module, sha = next(iter(hits))
    if module != "greeting":
        raise ValueError("application or another module reused instead of greeting")
    paths = [path for path, row in prime.items() if row[0] == sha and fresh.get(path) == row]
    if len(paths) != 1:
        raise ValueError("accepted hit did not retain one exact prime library artifact")
    return sha, paths[0]


def build_post_mir_leaf_sequence(args, parent, shared):
    if os.name != "posix" or args.target != "x86_64-unknown-linux-gnu" or args.backend != "llvm":
        raise ValueError("post-MIR leaf v2 requires native Linux x64 LLVM")
    project = create_project(parent, "same-project-v2", "simple")
    (project / "frontend").mkdir()
    env = compile_environment(args.root, project, shared)
    env.update({"SIMPLE_NATIVE_POST_MIR_REUSE_V2": "1",
                "SIMPLE_FRONTEND_CACHE_DIR": str(project / "frontend")})
    subprocess.run(["git", "init", "-q", "--template="], cwd=project, env=env, check=True, capture_output=True)
    prime_rows = None
    fresh_ns = None
    library_path = project / LIBRARY
    original_digest = None
    for label, library_text in (("prime", "original"), ("fresh", "original"), ("edited", "changed")):
        library_path.write_bytes(f'pub fn greeting() -> text:\n    "{library_text}"\n'.encode())
        if label == "prime": original_digest = digest(library_path)
        if label == "fresh" and digest(library_path) != original_digest:
            raise ValueError("fresh app changed the shared library source")
        if label == "edited" and digest(library_path) == original_digest:
            raise ValueError("edited library did not change")
        (project / "src/main.spl").write_bytes(
            f'use greeting.{{greeting}}\nfn main() -> i64:\n    print "{label}"\n    print greeting()\n    0\n'.encode())
        subprocess.run(["git", "-c", "core.autocrlf=false", "add", "src"], cwd=project, env=env,
                       check=True, capture_output=True)
        subprocess.run(["git", "-c", "user.name=Perf Fixture", "-c", "user.email=perf@example.invalid",
                        "-c", "core.hooksPath=/dev/null", "commit", "-qm", label], cwd=project, env=env,
                       check=True, capture_output=True)
        artifact = project / label
        if artifact.exists(): raise ValueError("app output not fresh")
        argv = command("simple", args.compiler, project, artifact, args.backend, args.target)
        argv[argv.index("--threads") + 1] = "1"
        argv += ["--profile=release", "--opt-level=standard"]
        compiled, elapsed_ns = timed_compile(argv, project, env, args.timeout)
        log = (compiled.stdout + b"\n" + compiled.stderr).decode(errors="replace")
        if compiled.returncode or not artifact.is_file() or "exact final artifact restored" in log:
            raise ValueError(f"{label}: post-MIR v2 executable build failed\n{log[-1500:]}")
        ran = subprocess.run([str(artifact)], cwd=project, env=env, capture_output=True, timeout=args.timeout)
        if (ran.returncode, ran.stdout, ran.stderr) != (0, f"{label}\n{library_text}\n".encode(), b""):
            raise ValueError(f"{label}: post-MIR v2 execution oracle failed")
        rows = post_mir_cache_rows(project / "cache/post-mir-v2")
        hits, eligible = post_mir_trace(log)
        if eligible != {"greeting"}:
            raise ValueError(f"{label}: actual emitted plain-leaf eligibility not established")
        if label == "prime":
            if hits: raise ValueError("fresh private namespace unexpectedly reused an object")
            prime_rows = rows
        elif label == "fresh":
            object_sha, retained_path = post_mir_leaf_hit(prime_rows, rows, hits, eligible)
            fresh_ns = elapsed_ns
            print(f"post_mir_leaf_fresh HIT module=greeting artifact_sha256={object_sha} path={retained_path}")
        else:
            if hits: raise ValueError("edited library/application unexpectedly reused an object")
            print("post_mir_leaf_edited MISS module=greeting")
        print(f"post_mir_leaf_{label}_compile_link_ns={elapsed_ns} trace=true")
    if fresh_ns is None: raise ValueError("fresh v2 observation missing")
    print("post_mir_leaf_reuse=PASS")
    return fresh_ns

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--provenance", required=True, type=Path)
    parser.add_argument("--backend", choices=("llvm", "cranelift"), default="cranelift")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--diagnostic", action="store_true", help="Report a missed time target without failing the process")
    parser.add_argument("--post-mir-leaf-v2", action="store_true", help="Exercise isolated same-project final leaf object reuse; explicit traced experimental lane")
    args = parser.parse_args()
    args.compiler = args.compiler.resolve(strict=True)
    args.provenance = args.provenance.resolve(strict=True)
    compiler_id = digest(args.compiler)
    provenance_id = digest(args.provenance)
    with tempfile.TemporaryDirectory() as scratch:
        parent = Path(scratch).resolve()
        if post_provenance(args.root, args.provenance, args.compiler, parent, args.timeout) != "passed":
            raise ValueError("compiler failed Stage 3/4 provenance admission")
        shared = parent / "shared"
        (shared / "parse").mkdir(parents=True)
        (shared / "runtime").mkdir()
        if args.post_mir_leaf_v2:
            fresh_ns = build_post_mir_leaf_sequence(args, parent, shared)
            if digest(args.compiler) != compiler_id:
                raise ValueError("compiler continuity failed")
        else:
            builds = [build_project(args, parent, shared, label, value, action, compiler_id)
                      for label, value, action in (("prime", "original", "STORE"),
                                                  ("fresh", "original", "HIT"),
                                                  ("edited", "changed", "STORE"))]
            if builds[0][0] != builds[1][0] or builds[2][0][0] == builds[0][0][0] or digest(args.compiler) != compiler_id:
                raise ValueError("library identity or compiler continuity failed")
            fresh_ns = builds[1][1]
        if digest(args.provenance) != provenance_id or post_provenance(
                args.root, args.provenance, args.compiler, parent, args.timeout) != "passed":
            raise ValueError("compiler failed post-build provenance verification")
        met = fresh_target_met(fresh_ns)
        print("fresh_compile_link_target=" + ("PASS" if met else "FAIL") +
              f" compiler_sha256={compiler_id} provenance_sha256={provenance_id}")
        if not met and not args.diagnostic:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
