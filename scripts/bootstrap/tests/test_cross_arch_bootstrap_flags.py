"""Exercise scripts/bootstrap/cross-arch-bootstrap.shs argv and env with stubs.

Does not invoke a real compiler, Cargo, or network. Verifies that pure-Simple
cross builds match build-next-phase-ci.shs memory discipline (pruned source
roots, --low-memory, --cache-dir, file -> obj env) and propagate exit codes.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


REPO = Path(__file__).resolve().parents[3]
SLIM_ROOTS = [
    "src/compositions/kernel_llvm_cranelift",
    "src/compositions/cuda_disabled",
    "src/compositions/core_host_slim",
    "src/compiler",
    "src/app",
    "src/lib",
]


def _make_stub_repo(root: Path, compiler_exit: int = 0, write_out: bool = True) -> dict[str, Path]:
    scripts = root / "scripts/bootstrap"
    scripts.mkdir(parents=True)
    shutil.copyfile(
        REPO / "scripts/bootstrap/cross-arch-bootstrap.shs",
        scripts / "cross-arch-bootstrap.shs",
    )
    (root / "src/compiler_rust/target/bootstrap").mkdir(parents=True)
    (root / "src/compiler_rust/target/riscv64gc-unknown-linux-gnu/bootstrap").mkdir(parents=True)
    bin_dir = root / "stub-bin"
    bin_dir.mkdir()
    for name in ("cargo", "rustup"):
        tool = bin_dir / name
        tool.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8", newline="\n")
        tool.chmod(0o755)
    seed = root / "src/compiler_rust/target/bootstrap/simple"
    compiler = root / "fake-simple"
    stub_body = (
        "#!/bin/sh\n"
        'out=""\n'
        'prev=""\n'
        'for a in "$@"; do\n'
        '  printf "%s\\n" "$a" >> "$CAPTURE_ARGV"\n'
        '  if [ "$prev" = "--output" ]; then out="$a"; fi\n'
        '  prev="$a"\n'
        'done\n'
        '{\n'
        '  printf "SIMPLE_NATIVE_BUILD_RUST=%s\\n" "${SIMPLE_NATIVE_BUILD_RUST-unset}"\n'
        '  printf "SIMPLE_FILE_WORKERS=%s\\n" "${SIMPLE_FILE_WORKERS-unset}"\n'
        '  printf "SIMPLE_MONO_ROOT_DISCOVERY=%s\\n" "${SIMPLE_MONO_ROOT_DISCOVERY-unset}"\n'
        '  printf "SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=%s\\n" "${SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY-unset}"\n'
        '  printf "SIMPLE_CACHE_MAX_BYTES=%s\\n" "${SIMPLE_CACHE_MAX_BYTES-unset}"\n'
        '  printf "SIMPLE_BUILD_MEMORY_RESERVE_BYTES=%s\\n" "${SIMPLE_BUILD_MEMORY_RESERVE_BYTES-unset}"\n'
        '  printf "MALLOC_ARENA_MAX=%s\\n" "${MALLOC_ARENA_MAX-unset}"\n'
        '  printf "MALLOC_TRIM_THRESHOLD_=%s\\n" "${MALLOC_TRIM_THRESHOLD_-unset}"\n'
        '  printf "SIMPLE_HIR_SHARDING=%s\\n" "${SIMPLE_HIR_SHARDING-unset}"\n'
        '  printf "SIMPLE_MIR_SHARDING=%s\\n" "${SIMPLE_MIR_SHARDING-unset}"\n'
        '  printf "SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=%s\\n" "${SIMPLE_BOOTSTRAP_WHOLE_PROGRAM-unset}"\n'
        '} > "$CAPTURE_ENV"\n'
        + ('[ -n "$out" ] && { mkdir -p "$(dirname "$out")"; printf "stub" > "$out"; }\n' if write_out else "")
        + f"exit {compiler_exit}\n"
    )
    for exe in (seed, compiler):
        exe.write_text(stub_body, encoding="utf-8", newline="\n")
        exe.chmod(0o755)
    meminfo = root / "meminfo"
    meminfo.write_text("MemTotal:       16384000 kB\n", encoding="utf-8", newline="\n")
    return {
        "bin": bin_dir,
        "seed": seed,
        "compiler": compiler,
        "meminfo": meminfo,
        "argv": root / "captured.argv",
        "env": root / "captured.env",
    }


def _run(root: Path, fixtures: dict[str, Path], extra_args: list[str], extra_env: dict[str, str] | None = None):
    env = dict(os.environ)
    for k in (
        "SIMPLE_FILE_WORKERS",
        "SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY",
        "SIMPLE_CACHE_MAX_BYTES",
        "SIMPLE_BUILD_MEMORY_RESERVE_BYTES",
        "MALLOC_ARENA_MAX",
        "MALLOC_TRIM_THRESHOLD_",
        "SIMPLE_BOOTSTRAP_COMPOSITION",
        "SIMPLE_CROSS_CACHE_DIR",
    ):
        env.pop(k, None)
    env["PATH"] = str(fixtures["bin"]) + os.pathsep + env.get("PATH", "")
    env["SIMPLE_CROSS_SKIP_DEB_FETCH"] = "1"
    env["SIMPLE_CROSS_THREADS"] = "1"
    env["CI_MEMINFO_PATH"] = str(fixtures["meminfo"])
    env["CAPTURE_ARGV"] = str(fixtures["argv"])
    env["CAPTURE_ENV"] = str(fixtures["env"])
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        ["sh", "scripts/bootstrap/cross-arch-bootstrap.shs", "--target", "linux-riscv64", *extra_args],
        cwd=root,
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )


def _sources(argv: list[str]) -> list[str]:
    return [argv[i + 1] for i, tok in enumerate(argv) if tok == "--source"]


def _parse_env(path: Path) -> dict[str, str]:
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        k, v = line.split("=", 1)
        out[k] = v
    return out


class CrossArchBootstrapFlagsTest(unittest.TestCase):
    def test_pure_simple_cross_build_uses_low_memory_and_pruned_roots(self):
        with tempfile.TemporaryDirectory(prefix="cross-arch-flags-") as tmp:
            root = Path(tmp).resolve()
            fx = _make_stub_repo(root)
            cache_dir = root / "cache with spaces"
            res = _run(
                root,
                fx,
                ["--compiler", str(fx["compiler"]), "--phase", "2"],
                extra_env={
                    "SIMPLE_CROSS_CACHE_DIR": str(cache_dir),
                    "SIMPLE_HIR_SHARDING": "1",
                    "SIMPLE_MIR_SHARDING": "1",
                    "SIMPLE_BOOTSTRAP_WHOLE_PROGRAM": "1",
                },
            )
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            argv = fx["argv"].read_text(encoding="utf-8").splitlines()
            self.assertEqual(_sources(argv), SLIM_ROOTS)
            self.assertNotIn("src", _sources(argv))
            self.assertIn("--low-memory", argv)
            self.assertEqual(argv[argv.index("--cache-dir") + 1], str(cache_dir))
            self.assertTrue(cache_dir.is_dir())
            cap_env = _parse_env(fx["env"])
            self.assertEqual(cap_env["SIMPLE_NATIVE_BUILD_RUST"], "unset")
            self.assertEqual(cap_env["SIMPLE_FILE_WORKERS"], "1")
            self.assertEqual(cap_env["SIMPLE_MONO_ROOT_DISCOVERY"], "1")
            self.assertEqual(cap_env["SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY"], "1")
            self.assertEqual(cap_env["SIMPLE_CACHE_MAX_BYTES"], "12884901888")
            self.assertEqual(cap_env["SIMPLE_BUILD_MEMORY_RESERVE_BYTES"], "1073741824")
            self.assertEqual(cap_env["MALLOC_ARENA_MAX"], "2")
            self.assertEqual(cap_env["MALLOC_TRIM_THRESHOLD_"], "0")
            self.assertEqual(cap_env["SIMPLE_HIR_SHARDING"], "unset")
            self.assertEqual(cap_env["SIMPLE_MIR_SHARDING"], "unset")
            self.assertEqual(cap_env["SIMPLE_BOOTSTRAP_WHOLE_PROGRAM"], "unset")

    def test_default_composition_override(self):
        with tempfile.TemporaryDirectory(prefix="cross-arch-default-comp-") as tmp:
            root = Path(tmp).resolve()
            fx = _make_stub_repo(root)
            res = _run(
                root,
                fx,
                ["--compiler", str(fx["compiler"]), "--phase", "2"],
                extra_env={"SIMPLE_BOOTSTRAP_COMPOSITION": "default"},
            )
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            argv = fx["argv"].read_text(encoding="utf-8").splitlines()
            self.assertIn("src/os", _sources(argv))
            self.assertIn("src/plugins", _sources(argv))
            self.assertNotIn("src/compositions/core_host_slim", _sources(argv))

    def test_rust_seed_keeps_seed_flags_only(self):
        with tempfile.TemporaryDirectory(prefix="cross-arch-seed-") as tmp:
            root = Path(tmp).resolve()
            fx = _make_stub_repo(root)
            res = _run(root, fx, [])
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            argv = fx["argv"].read_text(encoding="utf-8").splitlines()
            self.assertEqual(_sources(argv), ["src/compositions/kernel_llvm_cranelift", "src"])
            self.assertNotIn("--low-memory", argv)
            self.assertNotIn("--cache-dir", argv)
            cap_env = _parse_env(fx["env"])
            self.assertEqual(cap_env["SIMPLE_NATIVE_BUILD_RUST"], "1")
            self.assertEqual(cap_env["SIMPLE_FILE_WORKERS"], "unset")

    def test_nonzero_exit_propagated_even_when_output_exists(self):
        with tempfile.TemporaryDirectory(prefix="cross-arch-rc-") as tmp:
            root = Path(tmp).resolve()
            fx = _make_stub_repo(root, compiler_exit=143, write_out=True)
            res = _run(root, fx, ["--compiler", str(fx["compiler"]), "--phase", "2"])
            self.assertEqual(res.returncode, 143, msg=res.stderr)
            self.assertIn("rc=143", res.stderr)


if __name__ == "__main__":
    unittest.main()
