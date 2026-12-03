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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--provenance", required=True, type=Path)
    parser.add_argument("--backend", choices=("llvm", "cranelift"), default="cranelift")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--diagnostic", action="store_true", help="Report a missed time target without failing the process")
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
        builds = [build_project(args, parent, shared, label, value, action, compiler_id)
                  for label, value, action in (("prime", "original", "STORE"),
                                              ("fresh", "original", "HIT"),
                                              ("edited", "changed", "STORE"))]
        if builds[0][0] != builds[1][0] or builds[2][0][0] == builds[0][0][0] or digest(args.compiler) != compiler_id:
            raise ValueError("library identity or compiler continuity failed")
        if digest(args.provenance) != provenance_id or post_provenance(
                args.root, args.provenance, args.compiler, parent, args.timeout) != "passed":
            raise ValueError("compiler failed post-build provenance verification")
        met = fresh_target_met(builds[1][1])
        print("fresh_compile_link_target=" + ("PASS" if met else "FAIL") +
              f" compiler_sha256={compiler_id} provenance_sha256={provenance_id}")
        if not met and not args.diagnostic:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
