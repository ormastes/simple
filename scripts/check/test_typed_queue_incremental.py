"""Synthetic controls for the queue oracle. No compiler or runner is invoked."""
import contextlib
import io
import importlib.util
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from subprocess import CompletedProcess
from types import SimpleNamespace
import zipfile


path = Path(__file__).with_name("check-typed-queue-incremental.py")
spec = importlib.util.spec_from_file_location("gate", path)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
FIXTURE = gate.FIXTURE.resolve()
ERROR = "[typecheck] queue.typed_queue: 13:21: type mismatch: expected QueueId, found QueueDepth"
IMPORT_ERROR = "[typecheck] queue.typed_queue: 4:21: type mismatch: expected QueueDepth, found QueueId"


def receipt(source, warm, key="a", revision="c", imported=False):
    unit = (source.parent.parent / "build/scv/snapshots" / ("scv-revision-v2-" + revision * 64)
            / source.parent.name / source.name)
    counts = "1 reused / 0 rebuilt / link=reused" if warm else "0 reused / 1 rebuilt / link=relinked"
    action = "reused" if warm else "recompiled"
    rows = [(unit, key)]
    if imported:
        counts = counts.replace("1 ", "2 ")
        rows.append((unit.with_name("queue_api.spl"), "b"))
    return f"[file-workers] {counts}\n" + "".join(
        f"[file-worker-unit-reuse] unit={path.as_posix()} action={action} cache_key={digest * 64}\n"
        for path, digest in rows)


class QueueOracle(unittest.TestCase):
    def test_pinned_dispatch(self):
        hello = gate.helper("hello-sanity-buildrunner")
        matrix = gate.helper("hello-sanity-matrix")
        stages = []

        def simulate(argv, **kwargs):
            stages.append(argv[1])
            if argv[1] == "--job-from-inventory":
                command = [gate.SCRIPT, "--worker"]
                if args.case == "imported-api":
                    command.extend(["--case", "imported-api"])
                self.assertEqual(argv[argv.index("--") + 1:], command)
                paths = (argv[4] / "inputs.txt").read_text().splitlines()
                self.assertEqual(sorted(paths, key=str.lower), paths)
                self.assertIn("runtime/core.a", paths)
                self.assertIn(gate.CLI.name, paths)
                argv[argv.index("--manifest") + 1].touch()
            if argv[1] == "run":
                record = argv[argv.index("--state") + 1] / "receipts/queue.sdn"
                record.parent.mkdir()
                product = argv[argv.index("--output-root") + 1] / gate.BUNDLE
                with zipfile.ZipFile(product, "x") as z:
                    unit = Path.cwd() / "queue/typed_queue.spl"
                    original = gate.FIXTURE.read_text()
                    z.writestr("source.path", unit.as_posix())
                    z.writestr("original.spl", original)
                    z.writestr("edited.spl", gate.revisions(original)[0])
                    z.writestr("edited.log", ERROR)
                    for name in ("cold", "warm", "restored"):
                        z.writestr(name + ".log", receipt(unit, name == "warm"))
                        z.writestr(name + "-run.log", "queue 7 64\n")
                        z.writestr(name + ".entered", "entered")
                    z.writestr("status.log", "cold 0\ncold-run 0\nwarm 0\nwarm-run 0\n"
                               "edited 1\nrestored 0\nrestored-run 0\n")
                record.write_text("SIMPLE-BUILD-RESULT-1\nqueue\n1\nidentity\nlocal\nOK\n0\n-\n-\n-\n1\n"
                                  + gate.BUNDLE + "\n" + hello.matrix_digest(product) + "\n")
            if argv[1] == "verify" and change_runner:
                Path("runner").write_bytes(b"changed")
            return CompletedProcess(argv, 0, stdout=b"builder: verified tasks=1\n")

        with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp):
            Path("src/runtime").mkdir(parents=True)
            for item in (gate.SCRIPT, gate.FIXTURE, *hello.RUNTIME_EXTERNAL_HEADERS,
                         "src/lib/io_runtime.spl", "runtime/core.a", "candidate", "runner", "writer", "template"):
                Path(item).parent.mkdir(parents=True, exist_ok=True)
                Path(item).touch()
            gate.FIXTURE.write_bytes(FIXTURE.read_bytes())
            args = SimpleNamespace(compiler=Path("candidate"), runner="runner", writer="writer",
                                   template="template", runtime=Path("runtime"), memory_bytes=1024, case="local")
            with patch.object(gate, "helper", side_effect=[hello, matrix] * 3), \
                    patch.object(gate.subprocess, "run", simulate), contextlib.redirect_stdout(io.StringIO()):
                change_runner = False
                gate.managed(args)
                identity, = Path("build").glob("*/identity.sdn")
                for key in ("runner", "python", "manifest_writer", "template", "fixture", "script", "manifest"):
                    self.assertRegex(identity.read_text(), key + r'_sha256: "[a-f0-9]{64}"')
                change_runner = True
                with self.assertRaisesRegex(ValueError, "runner changed during execution"):
                    gate.managed(args)
                change_runner = False
                args.case = "imported-api"
                # A verified local-case archive cannot satisfy an imported-case dispatch.
                with self.assertRaisesRegex(ValueError, "inventory"):
                    gate.managed(args)
                self.assertEqual(list(Path("build").glob("*/identity.sdn")), [identity])
        self.assertEqual(stages, ["--job-from-inventory", "run", "verify"] * 3)

    def test_snapshot_receipt(self):
        unit = Path.cwd() / "queue/typed_queue.spl"
        warm = receipt(unit, True)
        identity = gate.receipt(warm, unit, True)
        self.assertEqual(gate.receipt(receipt(unit, False), unit, False), identity)
        self.assertNotEqual(gate.receipt(receipt(unit, True, revision="d"), unit, True), identity)
        self.assertNotEqual(gate.receipt(receipt(unit, True, key="f"), unit, True), identity)
        extra = receipt(unit, True, revision="d").splitlines()[1]
        for log in ("", warm + extra, receipt(unit, False), receipt(unit.with_name("other.spl"), True),
                    warm.replace(identity[0], unit.as_posix()), warm.replace("/queue/", "/other/queue/"),
                    warm.replace("/build/", "/different/build/"), warm.replace("v2-", "v2-bad-"),
                    warm.replace("action=reused", "action=recompiled"), warm.replace("1 reused", "0 reused")):
            with self.assertRaises(ValueError):
                gate.receipt(log, unit, True)

    def test_wrong_rejection(self):
        with tempfile.TemporaryDirectory() as tmp:
            exe, marker = Path(tmp) / "queue.exe", Path(tmp) / "typed_queue.entered"
            for code, log in ((0, ERROR), (2, ERROR), (1, ERROR.replace("13:21", "13:28")),
                              (1, ERROR.replace("QueueDepth", "i64")), (1, ERROR + "Extra"),
                              (1, ERROR.replace("typed_queue", "other")), (1, ERROR + "\n[file-workers]")):
                with self.assertRaises(ValueError):
                    gate.check_rejection(code, log, "13:21", exe, marker)
            for stale in (exe, marker):
                stale.touch()
                with self.assertRaises(ValueError):
                    gate.check_rejection(1, ERROR, "13:21", exe, marker)
                stale.unlink()

    def test_native_scv_worker(self):
        self.exercise_worker("local")

    def test_imported_api_worker(self):
        self.exercise_worker("imported-api")

    def exercise_worker(self, case):
        builds = []
        sources = []
        providers = []
        imported = case == "imported-api"

        def simulate(argv, env, stdout, stderr):
            self.assertEqual(env["SIMPLE_NO_STUB_FALLBACK"], "1")
            self.assertEqual(env["SIMPLE_NO_BOOTSTRAP_DELEGATE"], "1")
            self.assertEqual(env["SIMPLE_FILE_WORKERS"], "1")
            if len(argv) == 1:
                self.assertTrue(argv[0].is_file())
                Path("typed_queue.entered").write_bytes(b"entered")
                stdout.write(b"queue 7 64\n")
            else:
                self.assertEqual(env["SIMPLE_SCV_MODE"], "native")
                self.assertIn("--refresh-source-authority", argv)
                builds.append(argv.copy())
                if len(builds) == 1:
                    (native / "warm-artifact-v2").mkdir(parents=True)
                    (Path(env["SIMPLE_CACHE"]) / "file-worker-incremental").mkdir(parents=True)
                if len(builds) == 2:
                    self.assertFalse((native / "warm-artifact-v2").exists())
                    self.assertTrue(Path("cold-warm-artifact-v2").is_dir())
                    self.assertTrue((Path(env["SIMPLE_CACHE"]) / "file-worker-incremental").is_dir())
                source = argv[argv.index("--entry") + 1]
                sources.append(source.read_bytes())
                if imported:
                    providers.append(source.with_name("queue_api.spl").read_text())
                if len(builds) == 3:
                    stdout.write((IMPORT_ERROR if imported else ERROR).encode())
                    return CompletedProcess(argv, 1)
                argv[-1].touch()
                stdout.write(receipt(source, len(builds) == 2, imported=imported).encode())
            return CompletedProcess(argv, 0)

        with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp):
            gate.CLI.touch()
            native = Path.cwd() / ".builder-cache/native"
            with patch.object(gate, "FIXTURE", FIXTURE), patch.object(gate.subprocess, "run", simulate), \
                    patch.dict(os.environ, SIMPLE_NATIVE_BUILD_CACHE_DIR=str(native)):
                gate.run_worker(case)
            self.assertEqual(builds, [builds[0]] * 4)
            fixture = FIXTURE.read_text()
            gate.verify_bundle(gate.BUNDLE, fixture, case)
            if imported:
                self.assertEqual(sources, [sources[0]] * 4)
                self.assertIn(b"use queue_api.{QueueId, QueueDepth, configure_queue}", sources[0])
                self.assertIn(b"configure_queue(QueueId(value: 7), QueueDepth(value: 64))", sources[0])
                original = fixture.split("fn main():")[0]
                edited = original.replace("id: QueueId", "id: QueueDepth")
                self.assertNotEqual(original, edited)
                self.assertEqual(providers, [original, original, edited, original])
                self.check_imported_evidence(fixture)
                return
            self.assertEqual(sources[0], sources[1])
            self.assertEqual(sources[0], sources[3])
            self.assertIn(b"pub unit QueueDepth: i64 as qid", sources[2])
            self.assertIn(gate.CALL.encode(), sources[2])
            with zipfile.ZipFile(gate.BUNDLE) as evidence, zipfile.ZipFile("status.zip", "x") as status:
                status.writestr("status.log", evidence.read("status.log"))
            with zipfile.ZipFile(gate.BUNDLE, "a") as evidence:
                evidence.writestr("edited.entered", "entered")
            for name in ("status.zip", gate.BUNDLE):
                with self.assertRaisesRegex(ValueError, "inventory"):
                    gate.verify_bundle(name, fixture)

    def check_imported_evidence(self, fixture):
        with zipfile.ZipFile(gate.BUNDLE) as archive:
            files = {name: archive.read(name) for name in archive.namelist()}
        warm = files["warm.log"]
        for name, altered in (
            ("edited.entry.spl", files["edited.entry.spl"].replace(b"\n", b"\r\n")),
            ("edited.spl", files["original.spl"]),
            ("edited.log", IMPORT_ERROR.replace("typed_queue", "queue_api").encode()),
            ("edited.log", ERROR.replace("13:21", "4:21").encode()),
            ("edited.log", IMPORT_ERROR.replace("4:21", "4:37").encode()),
            ("warm.log", warm.replace(b"queue_api.spl", b"other.spl")),
            ("warm.log", warm.replace(b"2 reused", b"1 reused")),
            ("warm.log", warm.replace(b"c" * 64, b"d" * 64, 1)),
            ("warm.log", warm.replace(b"b" * 64, b"f" * 64)),
            ("warm.log", warm.replace(b"a" * 64, b"e" * 64)),
            ("restored.entered", b""),
            ("edited.entered", b"entered"),
        ):
            with self.subTest(name=name):
                self.assertNotEqual(files.get(name), altered)
                with zipfile.ZipFile("bad.zip", "w") as bad:
                    for path, data in {**files, name: altered}.items():
                        bad.writestr(path, data)
                with self.assertRaises(ValueError):
                    gate.verify_bundle("bad.zip", fixture, "imported-api")


if __name__ == "__main__":
    unittest.main()
