"""Pure transport/copy contracts; provider verifier double is not GDB evidence."""
import contextlib
import importlib.util
import io
from pathlib import Path
import tempfile
import types
import unittest
from unittest.mock import patch


def owner(filename, name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(filename))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


bundle = owner("build-phase4-mcpgdb-bundle.py", "provider_binding_bundle")
wire = owner("phase4-tool-binary-acceptance.py", "provider_binding_wire")


class ProviderBinding(unittest.TestCase):
    def fixture(self, root):
        source = root / "signed provider"
        source.mkdir()
        rows = []
        for relative, contents in (("prefix/ucrt64/bin/gdb.exe", b"MZfixture"),
                                   ("prefix/ucrt64/lib/python3.14/os.py", b"python data"),
                                   ("prefix/ucrt64/share/gdb/data-directory/auto-load/x.py", b"gdb data")):
            target = source / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(contents)
            rows.append({"path": relative, "sha256": bundle.digest(target), "bytes": len(contents)})
        manifest = source / "provider.sdn"
        manifest.write_text('schema: "fixture-verifier-double"\n', encoding="utf-8")
        calls = []

        def contained(base, relative):
            target = (base / relative).resolve()
            target.relative_to(base.resolve())
            return target

        def read_provider(path, expected_sha, expected_tree, root=None):
            self.assertEqual(bundle.digest(path), expected_sha)
            self.assertEqual(expected_tree, "explicit-tree-pin")
            base = root or path.parent
            for row in rows:
                target = contained(base, row["path"])
                if bundle.digest(target) != row["sha256"] or target.stat().st_size != row["bytes"]:
                    raise ValueError("provider payload changed")
            calls.append(base)
            return {"files": rows, "native_dlls": []}

        reader = types.SimpleNamespace(contained=contained, read_provider=read_provider)
        return manifest, reader, calls, rows

    def restore(self, root, manifest, reader, sha=None):
        output = root / "output"
        output.mkdir()
        loader = types.SimpleNamespace(exec_module=lambda module: None)
        with patch.object(bundle.importlib.util, "spec_from_file_location", return_value=types.SimpleNamespace(loader=loader)), \
             patch.object(bundle.importlib.util, "module_from_spec", return_value=reader):
            return bundle.restore_provider(root, manifest, sha or bundle.digest(manifest), "explicit-tree-pin", output)

    def test_full_python_and_gdb_data_layout_reverified(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, reader, calls, rows = self.fixture(root)
            _, _, copied = self.restore(root, manifest, reader)
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[-1], copied)
            for row in rows:
                self.assertEqual(bundle.digest(copied / row["path"]), row["sha256"])

    def test_manifest_pin_rejected_before_copy(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, reader, calls, _ = self.fixture(root)
            with self.assertRaisesRegex(ValueError, "file SHA mismatch"):
                self.restore(root, manifest, reader, "0" * 64)
            self.assertFalse(calls)
            self.assertFalse((root / "output/gdb-provider").exists())

    def test_copy_corruption_refused_by_destination_verifier(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, reader, _, _ = self.fixture(root)
            original = bundle.shutil.copy2

            def corrupt(source, destination):
                result = original(source, destination)
                if str(destination).endswith("os.py"):
                    Path(destination).write_bytes(b"changed")
                return result

            with patch.object(bundle.shutil, "copy2", side_effect=corrupt):
                with self.assertRaisesRegex(ValueError, "provider payload changed"):
                    self.restore(root, manifest, reader)


class ChildEnvironment(unittest.TestCase):
    def invoke(self, assignments, kind="mcp", profile="mcpgdb"):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            binary, evidence = root / "fixture.exe", root / "result.sdn"
            binary.write_bytes(b"MZnot-a-product")
            argv = ["checker", "--binary", str(binary), "--kind", kind, "--profile", profile,
                    "--evidence", str(evidence)]
            for assignment in assignments:
                argv += ["--child-env", assignment]
            with patch("sys.argv", argv), patch.object(wire, "protocol", return_value=8) as protocol, \
                 contextlib.redirect_stdout(io.StringIO()):
                status = wire.main()
            return status, protocol.call_args, evidence.read_text(encoding="utf-8")

    def test_private_python_environment_only_forwarded_to_native_protocol(self):
        status, call, _ = self.invoke(["PYTHONHOME=C:/private GDB/prefix", "PATH=C:/private GDB/bin"])
        self.assertEqual(status, 0)
        self.assertEqual(call.args[-1], {"PYTHONHOME": "C:/private GDB/prefix", "PATH": "C:/private GDB/bin"})

    def test_duplicate_case_insensitive_names_rejected_before_launch(self):
        status, call, evidence = self.invoke(["PATH=private", "Path=ambient"])
        self.assertEqual(status, 1)
        self.assertIsNone(call)
        self.assertIn("invalid/duplicate native child environment", evidence)

    def test_other_profile_cannot_inject_native_environment(self):
        status, call, evidence = self.invoke(["PYTHONHOME=foreign"], profile="baseline")
        self.assertEqual(status, 1)
        self.assertIsNone(call)
        self.assertIn("scoped to MCPGDB", evidence)


if __name__ == "__main__":
    unittest.main()
