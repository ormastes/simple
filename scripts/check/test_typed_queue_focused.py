"""Offline queue guard checks. Simulate the manager and compiler, never launch a CLI."""
import contextlib
import importlib.util
import io
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile


path = Path(__file__).with_name("check-typed-queue-incremental.py")
spec = importlib.util.spec_from_file_location("gate", path)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
run = subprocess.run


def fixture_git(root, *args):
    env = {key: value for key, value in os.environ.items() if not key.upper().startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    return run(["git", "-C", root, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "-c", "core.autocrlf=false", *args], check=True, capture_output=True, text=True, env=env).stdout.strip()


def commit_fixture(root):
    fixture_git(root, "add", "-f", ".")
    fixture_git(root, "commit", "-qm", "Synthetic queue sources")
    return fixture_git(root, "rev-parse", "HEAD")


class FocusedOracle(unittest.TestCase):
    def simulate_compile(self, argv, env, stdout, stderr):
        self.assertEqual(env["SIMPLE_NO_STUB_FALLBACK"], "1")
        self.assertEqual(env["SIMPLE_FILE_WORKERS"], "1")
        if len(argv) == 1:
            self.assertTrue(gate.positive(argv[0].stem))
            argv[0].with_suffix(".entered").write_bytes(b"entered")
            stdout.write(b"queue 7 64\n")
            return subprocess.CompletedProcess(argv, 0)

        check = argv[1] == "check"
        root = Path.cwd()
        if check:
            src = Path(argv[2])
        else:
            self.assertEqual(argv[1:4], ["native-build", "--refresh-source-authority", "--backend"])
            self.assertEqual(argv[4], "llvm")
            self.assertIn("--entry-closure", argv)
            src = argv[argv.index("--entry") + 1].relative_to(root)
            self.assertEqual(argv[argv.index("--source") + 1], root / src.parent)
            self.assertEqual(argv[-1], root / (src.stem + ".exe"))
            self.assertEqual([p for p in src.parent.glob("*.spl") if p.stem in gate.FOCUS[self.case]], [src])
            snapshot = root / "build/scv/snapshots" / ("scv-revision-v2-" + "c" * 64)
            stdout.write(b"[file-worker] workers=1 hir_ledger=hir mir_ledger=mir\n")
            self.compiled.append(src.stem)
        name = src.stem
        self.assertIn(f'"{name}.entered"', src.read_text())
        if self.case == "focused-api":
            self.assertTrue(src.with_name("nvme_queue_config.spl").is_file())
            self.assertTrue(src.with_name("queue_exports.spl").is_file())
        if gate.positive(name):
            if check:
                stdout.write(b"Semantic check passed with complete syntax and semantic coverage (1 file(s))\n")
            else:
                argv[-1].write_bytes(b"synthetic")
                stdout.write(b"[file-workers] 0 reused / 1 rebuilt / link=relinked\n")
                stdout.write((f"[file-worker-unit-reuse] unit={(snapshot / src).as_posix()} "
                              f"action=recompiled cache_key={'a' * 64}\n").encode())
            return subprocess.CompletedProcess(argv, 0)

        if name.startswith("sibling_"):
            suffix = name.split("_")[1]
            at = "20:34" if suffix == "qid" else "20:53"
            message = "unresolved type: " + suffix
            line = (f"{src.as_posix()}:0:0: error[E1011]: {message}" if check else
                    f"[hir-fatal] HIR lowering error in {name} ({(snapshot / src).as_posix()}:{at}): {message}")
        else:
            at = "20:34" if self.case == "focused-api" else "13:21"
            found = "i64" if name.endswith("raw") else "QueueDepth"
            message = f"type mismatch: expected QueueId, found {found}"
            line = (f"{src.as_posix()}:{at}: error[E1003]: {message}" if check else
                    f"[file-worker] first-error owner=w [typecheck] queue.{name}: {at}: {message}")
        stdout.write((line + "\n").encode())
        if not check:
            stdout.write(b"[file-worker] aggregate failure exit=1 failed_modules=1 blocked=; link blocked\n")
        return subprocess.CompletedProcess(argv, 1)

    def exercise(self, case):
        self.case, self.compiled = case, []
        hello = gate.helper("hello-sanity-buildrunner")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            for item in [gate.GUARD, gate.SCRIPT, gate.FIXTURE, *gate.API_INPUTS,
                         gate.SCRIPT.with_name("git_input_verifier.py"),
                         Path("scripts/bootstrap/hello-sanity-buildrunner.py"),
                         Path("scripts/bootstrap/hello-sanity-matrix.py")]:
                (root / item).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(item, root / item)
            for item in [*hello.RUNTIME_EXTERNAL_HEADERS, "src/lib/io_runtime.spl", "src/runtime/core.c",
                         "compiler.bin", "runner", "writer", "template", "runtime/core.a"]:
                (root / item).parent.mkdir(parents=True, exist_ok=True)
                (root / item).touch()
            hosted = root / "runtime/deps/libspl_hosted_runtime.rlib"
            hosted.parent.mkdir()
            hosted.write_bytes(b"runtime")
            (root / "runtime/hosted-runtime.env").write_text(
                "schema=simple-bootstrap-hosted-runtime-authority-v1\nstatus=frozen\n"
                "relative_path=deps/libspl_hosted_runtime.rlib\nsha256=" + hello.matrix_digest(hosted) + "\n")
            (root / "runtime/libsimple_native_all.a").touch()
            results = root / "results"
            results.mkdir()
            fixture_git(root, "init", "-q", "--object-format=sha1")
            args = SimpleNamespace(case=case, results_root=results, source_commit=commit_fixture(root),
                                   compiler=root / "compiler.bin", runner=root / "runner", writer=root / "writer",
                                   compiler_sha256=hello.matrix_digest(root / "compiler.bin"), template=root / "template",
                                   runtime=root / "runtime", memory_bytes=1024)

            def manager(argv, **kw):
                if argv[0] == "sh" or "--no-replace-objects" in argv:
                    return run(argv, **kw)
                if argv[0] == args.writer:
                    self.assertTrue((argv[4] / "runtime/deps/libspl_hosted_runtime.rlib").is_file())
                    self.assertFalse((argv[4] / "runtime/libsimple_native_all.a").exists())
                    self.assertEqual(argv[-4:], [gate.SCRIPT, "--worker", "--case", case])
                    self.assertIn("queue/" + gate.FOCUS[case][0] + "/", (argv[4] / "inputs.txt").read_text())
                    argv[argv.index("--manifest") + 1].write_bytes(b"job")
                elif argv[1] == "run":
                    stage = argv[argv.index("--source-root") + 1]
                    work = root / "work"
                    shutil.copytree(stage, work)
                    out = argv[argv.index("--output-root") + 1] / gate.BUNDLE
                    receipt = argv[argv.index("--state") + 1] / "receipts/queue.sdn"
                    with contextlib.chdir(work), patch.object(subprocess, "run", self.simulate_compile), \
                            patch.dict(os.environ, SIMPLE_NATIVE_BUILD_CACHE_DIR=str(work / ".builder-cache/native")):
                        gate.run_worker(case)
                        shutil.copyfile(gate.BUNDLE, out)
                    receipt.parent.mkdir()
                    receipt.write_text("SIMPLE-BUILD-RESULT-1\nqueue\n1\nidentity\nlocal\nOK\n0\n0\n0\n0\n1\n"
                                       + gate.BUNDLE + "\n" + hello.matrix_digest(out) + "\n")
                else:
                    self.assertEqual(argv[1], "verify")
                return subprocess.CompletedProcess(argv, 0, stdout=b"builder: verified tasks=1\n")

            with contextlib.chdir(root), patch.object(subprocess, "run", manager), \
                    contextlib.redirect_stdout(io.StringIO()):
                gate.managed(args)
            self.assertEqual(tuple(self.compiled), gate.FOCUS[case])
            evidence, = results.glob("typed-queue.*")
            identity = (evidence / "identity.sdn").read_text()
            self.assertIn(f'case: "{case}"', identity)
            self.assertIn('mode: "file-to-object"', identity)
            self.assertIn(f"executed_count: {len(self.compiled)}", identity)
            for file in ("job.sdn", "queue.sdn", gate.BUNDLE):
                self.assertTrue((evidence / file).is_file())
            if case == "focused-local":
                return
            with zipfile.ZipFile(evidence / gate.BUNDLE) as archive:
                files = {key: archive.read(key) for key in archive.namelist()}
            good = "queue_exports_valid.compile.log"
            bad = "sibling_qdepth.compile.log"
            stage, = (root / "build").glob("queue-incremental.*/source")
            for key, value in (("sibling_qid.exe", b""), ("sibling_qdepth.entered", b"entered"),
                               (good, files[good].replace(b"worker-unit-reuse", b"other")),
                               (bad, files[bad].replace(b"link blocked", b"linked")),
                               (bad, files[bad].replace(b"20:53", b"20:34")),
                               ("status.log", files["status.log"].replace(b"exit=1", b"exit=0"))):
                with self.subTest(key=key), tempfile.TemporaryDirectory(dir=root) as dest:
                    with zipfile.ZipFile(root / "bad.zip", "w") as archive:
                        for name, payload in {**files, key: value}.items():
                            archive.writestr(name, payload)
                    with self.assertRaises((ValueError, subprocess.CalledProcessError)):
                        gate.verify_focused(root / "bad.zip", case, stage, Path(dest))

    def test_exact_git_inputs(self):
        verifier = gate.helper("git_input_verifier", gate.SCRIPT.parent)
        git = Path(shutil.which("git")).resolve()
        digest = gate.helper("hello-sanity-buildrunner").matrix_digest(git)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            fixture_git(root, "init", "-q", "--object-format=sha1")
            source = root / "entry.spl"
            source.write_bytes(b"original\n")
            original = commit_fixture(root)
            source.write_bytes(b"replacement\n")
            replacement = commit_fixture(root)
            fixture_git(root, "replace", original, replacement)

            def verify(revision, name="entry.spl", **kwargs):
                verifier.verify_git_inputs(root, revision, root, [name], git, digest, **kwargs)

            with patch.dict(os.environ, GIT_DIR=str(root / "absent")):
                verify(replacement, require_head=True)
            with self.assertRaisesRegex(ValueError, "checkout differs"):
                verify(original, require_head=True)
            with self.assertRaisesRegex(ValueError, "staged source differs"):
                verify(original)
            with self.assertRaisesRegex(ValueError, "no tracked source"):
                verify(replacement, "untracked.spl")

    def test_private_native_caches(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = ["native-build", "--cache-dir", root / ".builder-cache/native"]
            env, command = gate.focused_context(root, "suffix", {}, base)
            self.assertEqual(command[2], Path(env["SIMPLE_NATIVE_BUILD_CACHE_DIR"]))
            (command[2] / "warm-artifact-v2").mkdir()
            other, second = gate.focused_context(root, "constructors", {}, base)
            self.assertFalse((second[2] / "warm-artifact-v2").exists())
            self.assertNotEqual(env["SIMPLE_CACHE"], other["SIMPLE_CACHE"])
            with self.assertRaises(FileExistsError):
                gate.focused_context(root, "suffix", {}, base)

    def test_local(self):
        self.exercise("focused-local")

    def test_api(self):
        self.exercise("focused-api")


if __name__ == "__main__":
    unittest.main()
