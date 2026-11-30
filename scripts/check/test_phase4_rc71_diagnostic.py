import importlib.util
import ast
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import unittest
from unittest import mock

import yaml

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("rc71_diagnostic", Path(__file__).with_name("phase4-rc71-diagnostic.py"))
owner = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(owner)


class DiagnosticBoundaries(unittest.TestCase):
    def inputs(self):
        return dict(owner.DEFAULTS, rc71_diagnostic=True)

    def test_actual_workflow_default_false_and_complete_inputs(self):
        workflow = yaml.load((ROOT / ".github/workflows/windows-build.yml").read_text(), Loader=yaml.BaseLoader)
        definitions = workflow["on"]["workflow_dispatch"]["inputs"]
        self.assertEqual(len(definitions), 4)
        self.assertLessEqual(len(definitions), 25)
        self.assertEqual(definitions["rc71_diagnostic"]["default"], "false")
        values = {name: (entry["default"] == "true" if entry["type"] == "boolean" else int(entry["default"]) if entry["type"] == "number" else entry["default"]) for name, entry in definitions.items()}
        with self.assertRaisesRegex(RuntimeError, "explicit"):
            owner.validate_mode(values, "workflow_dispatch")
        values["rc71_diagnostic"] = True
        owner.validate_mode(values, "workflow_dispatch")

    def test_all_existing_normal_jobs_preserve_bodies_and_default_gates(self):
        current = yaml.load((ROOT / ".github/workflows/windows-build.yml").read_text(), Loader=yaml.BaseLoader)
        baseline = yaml.load(subprocess.check_output(["git", "show", "1c17dcf6d103d27710e6bc4e681e355e76c3d726:.github/workflows/windows-build.yml"], cwd=ROOT).decode(), Loader=yaml.BaseLoader)
        self.assertEqual(set(current["jobs"]), set(baseline["jobs"]) | {"rc71-diagnostic"})
        for name, original in baseline["jobs"].items():
            changed = dict(current["jobs"][name])
            self.assertEqual(changed.pop("if"), "(!inputs.rc71_diagnostic)")
            self.assertEqual(changed, original)
        self.assertEqual(current["concurrency"], baseline["concurrency"])
        t32_baseline = subprocess.check_output(["git", "show", "1c17dcf6d103d27710e6bc4e681e355e76c3d726:.github/workflows/t32-tools-build.yml"], cwd=ROOT)
        self.assertEqual((ROOT / ".github/workflows/t32-tools-build.yml").read_bytes(), t32_baseline)

    def test_every_mixed_selector_and_pin_is_rejected(self):
        for name in owner.FLAGS:
            values = self.inputs()
            values[name] = True
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, name):
                owner.validate_mode(values, "workflow_dispatch")
        for jobs in (0, 1, 2, 64, 24.0, True, False, "024", "+24", "24.0", " 24", "24 ", "1"):
            values = self.inputs()
            values["jobs"] = jobs
            with self.subTest(jobs=jobs), self.assertRaisesRegex(RuntimeError, "jobs"):
                owner.validate_mode(values, "workflow_dispatch")
        for name in ("producer_sha256", "gdb_provider_only", "tool"):
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, "unexpected"):
                owner.validate_mode(dict(self.inputs(), **{name: "unaccepted-legacy-schema"}), "workflow_dispatch")

    def test_actual_github_default_jobs_wire_string_preserves_strict_other_inputs(self):
        wire = {"rc71_diagnostic": True, "jobs": "24", "producer_only": False, "single_unit_diagnostic": False}
        owner.validate_mode(wire, "workflow_dispatch")
        self.assertEqual(wire["jobs"], "24")
        for name in ("producer_only", "single_unit_diagnostic"):
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, name):
                owner.validate_mode(dict(wire, **{name: True}), "workflow_dispatch")

    def git_fixture(self, root):
        paths = ("bin/git.exe", "cmd/git.exe", "mingw64/bin/git.exe", "bin/bash.exe", "usr/bin/bash.exe",
                 "usr/bin/sh.exe", "usr/bin/cygpath.exe", "usr/bin/msys-2.0.dll")
        for name in paths:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"checker image fixture only; NEVER executed")

    def test_selected_git_layouts_share_absolute_bash_and_clear_startup_hooks(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "Git"
            self.git_fixture(root)
            for relative in ("bin/git.exe", "cmd/git.exe", "mingw64/bin/git.exe"):
                observed, images = owner.resolve_git_bash(root / relative)
                self.assertEqual(observed, root.resolve())
                install = owner.git_bash_argv(images, "-c", "fixture-install-not-executed")
                compile_argv = owner.git_bash_argv(images, "fixture-compile-not-executed.sh")
                self.assertEqual(install[0], str(root / "bin/bash.exe"))
                self.assertEqual(install[:3], compile_argv[:3])
                self.assertTrue(Path(install[0]).is_absolute())
                settings = owner.git_shell_overrides(observed, "C:/Windows/System32")
                self.assertEqual(settings["PATH"].split(";")[:2], [(root / "usr/bin").as_posix(), (root / "bin").as_posix()])
                self.assertEqual((settings["BASH_ENV"], settings["ENV"]), ("", ""))
            with mock.patch.dict(owner.os.environ, {"BASH_ENV": "fixture-hook", "ENV": "fixture-hook"}):
                child = owner.native_environment(Path("package"), Path("binary.exe"), Path("host"), Path("sdk"), Path("temp"))
            self.assertNotIn("BASH_ENV", child)
            self.assertNotIn("ENV", child)
            hashes = {name: owner.digest(path) for name, path in images.items()}
            images["bash"].write_bytes(b"changed image")
            with self.assertRaisesRegex(RuntimeError, "images changed"):
                owner.verify_shell_images(images, hashes)
        execute = next(node for node in ast.parse(Path(owner.__file__).read_text()).body if isinstance(node, ast.FunctionDef) and node.name == "execute")
        calls = {node.args[0].value: node for node in ast.walk(execute) if isinstance(node, ast.Call)
                 and isinstance(node.func, ast.Attribute) and node.func.attr == "run" and node.args and isinstance(node.args[0], ast.Constant)}
        install = calls["mingw-install"].args[1]
        self.assertIsInstance(install, ast.Call)
        self.assertEqual((install.func.id, install.args[0].id), ("git_bash_argv", "git_images"))
        shell = next(node.value for node in execute.body if isinstance(node, ast.Assign) and any(isinstance(target, ast.Name) and target.id == "shell" for target in node.targets))
        self.assertEqual((shell.func.id, shell.args[0].id), ("git_bash_argv", "git_images"))
        for label in ("hello-compile", "t32-cli-compile"):
            left = calls[label].args[1]
            while isinstance(left, ast.BinOp) and isinstance(left.op, ast.Add):
                left = left.left
            self.assertEqual(left.id, "shell")

    def test_missing_git_bash_and_unrelated_git_layout_have_no_fallback(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "Git"
            self.git_fixture(root)
            (root / "bin/bash.exe").unlink()
            self.assertTrue((root / "usr/bin/bash.exe").is_file())
            with self.assertRaisesRegex(RuntimeError, "missing/escaping"):
                owner.resolve_git_bash(root / "bin/git.exe")
            (root / "bin/bash.exe").write_bytes(b"checker image fixture")
            (root / "usr/bin/msys-2.0.dll").unlink()
            with self.assertRaisesRegex(RuntimeError, "missing/escaping"):
                owner.resolve_git_bash(root / "cmd/git.exe")
            unrelated = Path(temporary) / "Windows/System32/git.exe"
            unrelated.parent.mkdir(parents=True)
            unrelated.write_bytes(b"unrelated image fixture")
            with self.assertRaisesRegex(RuntimeError, "supported Git-for-Windows layout"):
                owner.resolve_git_bash(unrelated)

    def test_shell_probe_accepts_same_msys_root_and_rejects_wsl_or_foreign_cygpath(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "Git"
            self.git_fixture(root)
            observed, images = owner.resolve_git_bash(root / "bin/git.exe")
            probe = f'family=MSYS_NT-fixture\nroot={root.as_posix()}\ncygpath={(root / "usr/bin/cygpath").as_posix()}\n'.encode()
            owner.validate_git_bash_probe(probe, observed, images["cygpath"])
            owner.validate_git_bash_probe(probe.replace((root / "usr/bin/cygpath").as_posix().encode(), images["cygpath"].as_posix().encode()), observed, images["cygpath"])
            for malformed in (probe + b"family=MSYS_NT-duplicate\n", b"malformed-record\n", probe + b"extra=unexpected\n"):
                with self.assertRaises(RuntimeError):
                    owner.validate_git_bash_probe(malformed, observed, images["cygpath"])
            with self.assertRaisesRegex(RuntimeError, "WSL is unsupported"):
                owner.validate_git_bash_probe(probe.replace(b"MSYS_NT-fixture", b"Linux"), observed, images["cygpath"])
            foreign_root = Path(temporary) / "foreign-Git"
            foreign_root.mkdir()
            with self.assertRaisesRegex(RuntimeError, "different Git installation"):
                owner.validate_git_bash_probe(probe.replace(("root=" + root.as_posix()).encode(), ("root=" + foreign_root.as_posix()).encode()), observed, images["cygpath"])
            foreign = Path(temporary) / "foreign-cygpath.exe"
            foreign.write_bytes(b"foreign image fixture")
            with self.assertRaisesRegex(RuntimeError, "different Git installation"):
                owner.validate_git_bash_probe(probe.replace((root / "usr/bin/cygpath").as_posix().encode(), foreign.as_posix().encode()), observed, images["cygpath"])

    def test_actual_windows_route_cannot_escape_mixed_mode_refusal(self):
        workflow = yaml.load((ROOT / ".github/workflows/windows-build.yml").read_text(), Loader=yaml.BaseLoader)
        condition = workflow["jobs"]["windows-build"]["if"]
        def route(values):
            expression = re.sub(r"inputs\.([a-z0-9_]+)", lambda match: str(values[match[1]]), condition)
            expression = expression.replace("&&", " and ").replace("||", " or ").replace("!", " not ")
            return eval(expression, {"__builtins__": {}}, {})
        for name in ("producer_only", "single_unit_diagnostic"):
            mixed = self.inputs()
            mixed[name] = True
            self.assertFalse(route(mixed))
            with self.assertRaisesRegex(RuntimeError, name):
                owner.validate_mode(mixed, "workflow_dispatch")
        normal = self.inputs()
        normal["rc71_diagnostic"] = False
        self.assertTrue(route(normal))

    def test_event_type_unknown_inputs_and_string_booleans_refused(self):
        for event in ("push", "pull_request", "schedule"):
            with self.assertRaises(RuntimeError):
                owner.validate_mode(self.inputs(), event)
        values = self.inputs()
        values["unreviewed_override"] = ""
        with self.assertRaises(RuntimeError):
            owner.validate_mode(values, "workflow_dispatch")
        values = self.inputs()
        values["producer_only"] = "false"
        with self.assertRaises(RuntimeError):
            owner.validate_mode(values, "workflow_dispatch")

    def test_fixed_asset_digest_size_identity_and_state(self):
        asset = owner.ASSETS[0]
        metadata = dict(id=asset[2], name=asset[3], size=asset[4], digest="sha256:" + asset[5], state="uploaded")
        owner.verify_asset(metadata, asset)
        for key, value in (("id", 1), ("name", "seed.exe"), ("size", 0), ("digest", "sha256:" + "0" * 64), ("state", "open")):
            with self.subTest(key=key), self.assertRaisesRegex(RuntimeError, "identity"):
                owner.verify_asset(dict(metadata, **{key: value}), asset)

    def tar_fixture(self, root, members):
        path = root / "fixture.tar"
        with tarfile.open(path, "w") as bundle:
            for name, kind, body in members:
                row = tarfile.TarInfo(name)
                row.type = kind
                row.size = len(body) if kind == tarfile.REGTYPE else 0
                row.linkname = "ordinary.txt" if kind in (tarfile.SYMTYPE, tarfile.LNKTYPE) else ""
                bundle.addfile(row, io.BytesIO(body) if row.isfile() else None)
        return path

    def test_regular_private_tar_extracts_without_external_writes(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            archive = self.tar_fixture(root, [("package/ordinary.txt", tarfile.REGTYPE, b"frozen")])
            self.assertEqual(owner.extract_tar(archive, root / "out", 100), ["package/ordinary.txt"])
            self.assertEqual((root / "out/package/ordinary.txt").read_bytes(), b"frozen")

    def test_archive_traversal_absolute_drive_git_and_case_collisions_reject_before_write(self):
        cases = ["../escape", "/absolute", "C:/drive", "bad\\name", "package/.git/config", "package/.GIT/config", "p/./alias", "p//alias", "p/NUL.txt", "p/trailing.", "p/trailing "]
        for name in cases:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                archive = self.tar_fixture(root, [(name, tarfile.REGTYPE, b"bad")])
                with self.assertRaises(RuntimeError):
                    owner.extract_tar(archive, root / "out", 100)
                self.assertFalse((root / "out").exists())
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            archive = self.tar_fixture(root, [("p/File", tarfile.REGTYPE, b"a"), ("p/file", tarfile.REGTYPE, b"b")])
            with self.assertRaisesRegex(RuntimeError, "colliding"):
                owner.extract_tar(archive, root / "out", 100)
            self.assertFalse((root / "out").exists())

    def test_archive_links_and_byte_bound_rejected_before_write(self):
        for kind in (tarfile.SYMTYPE, tarfile.LNKTYPE):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                archive = self.tar_fixture(root, [("p/link", kind, b"")])
                with self.assertRaisesRegex(RuntimeError, "nonregular"):
                    owner.extract_tar(archive, root / "out", 100)
                self.assertFalse((root / "out").exists())
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            archive = self.tar_fixture(root, [("p/file", tarfile.REGTYPE, b"too big")])
            with self.assertRaisesRegex(RuntimeError, "bound"):
                owner.extract_tar(archive, root / "out", 2)
            self.assertFalse((root / "out").exists())

    def test_clean_native_environment_cannot_inherit_secrets_stage4_or_archive_policy(self):
        ambient = dict(GH_TOKEN="fixture-secret", GITHUB_TOKEN="fixture-secret", ACTIONS_RUNTIME_TOKEN="fixture-secret", SIMPLE_BOOTSTRAP_STAGE4="1", SIMPLE_RUNTIME_PATH="foreign", SIMPLE_LLVM_PATH="ambient-rocm", LIB="ambient", INCLUDE="ambient", SystemRoot="C:/Windows")
        with mock.patch.dict(owner.os.environ, ambient, clear=True):
            values = owner.native_environment(Path("package"), Path("binary.exe"), Path("host"), Path("sdk"), Path("temp"))
        for key in ambient.keys() - {"SystemRoot", "SIMPLE_LLVM_PATH"}:
            self.assertNotIn(key, values)
        self.assertEqual(values["SIMPLE_LLVM_PATH"], "host/bin/LLVM-C.dll")
        self.assertEqual(values["SIMPLE_LLVM_MINGW_ROOT"], "sdk")
        self.assertEqual(values["SIMPLE_NO_STUB_FALLBACK"], "1")
        self.assertEqual(values["SIMPLE_NATIVE_BUILD_THREADS"], "1")

    def test_frozen_source_tamper_refused(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            package, evidence = root / "package", root / "evidence"
            package.mkdir()
            evidence.mkdir()
            (package / "source.spl").write_bytes(b"immutable")
            rows, _ = owner.freeze_files(package, evidence)
            owner.verify_frozen(package, rows)
            (package / "source.spl").write_bytes(b"changed")
            with self.assertRaisesRegex(RuntimeError, "frozen source changed"):
                owner.verify_frozen(package, rows)

    def test_new_source_membership_rejected_but_new_derived_state_allowed(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            package, evidence = root / "package", root / "evidence"
            package.mkdir()
            evidence.mkdir()
            (package / "source.spl").write_bytes(b"immutable")
            (package / "build").mkdir()
            published_derived = package / "build/published.spl"
            published_derived.write_bytes(b"published input must remain bound")
            rows, _ = owner.freeze_files(package, evidence)
            (package / "build/new-derived.spl").write_bytes(b"owned SCV generated state")
            (package / ".simple").mkdir()
            (package / ".simple/cache.bin").write_bytes(b"derived state")
            owner.verify_frozen(package, rows)
            new_source = package / "untracked.spl"
            new_source.write_bytes(b"new source input")
            with self.assertRaisesRegex(RuntimeError, "new nonderived source input"):
                owner.verify_frozen(package, rows)
            new_source.unlink()
            (package / ".simple/cache.bin").unlink()
            (package / ".simple").rmdir()
            derived_target = root / "derived-target"
            derived_target.mkdir()
            alias = package / ".simple"
            try:
                alias.symlink_to(derived_target, target_is_directory=True)
            except OSError:
                subprocess.run(["cmd.exe", "/d", "/c", "mklink", "/J", str(alias), str(derived_target)], check=True, capture_output=True, timeout=10)
            with self.assertRaisesRegex(RuntimeError, "directory alias"):
                owner.verify_frozen(package, rows)
            if alias.is_symlink():
                alias.unlink()
            else:
                self.assertTrue(alias.is_junction())
                alias.rmdir()
            def enumeration_failure(*args, **kwargs):
                kwargs["onerror"](OSError("fixture unreadable subtree"))
            with mock.patch.object(owner.os, "walk", side_effect=enumeration_failure):
                with self.assertRaisesRegex(RuntimeError, "enumeration failed"):
                    owner.verify_frozen(package, rows)
                with self.assertRaisesRegex(RuntimeError, "enumeration failed"):
                    owner.freeze_files(package, evidence)
            published_derived.write_bytes(b"changed published input under derived root")
            with self.assertRaisesRegex(RuntimeError, "frozen source changed"):
                owner.verify_frozen(package, rows)

    def test_monitor_exception_closes_owned_collector_without_pass_receipt(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            helper = root / "scripts/bootstrap/run-process-group-bounded-log-windows.py"
            helper.parent.mkdir(parents=True)
            helper.write_bytes(b"checker fixture only; not executed")
            evidence = root / "evidence"
            evidence.mkdir()
            process = mock.Mock(pid=123, returncode=None)
            process.poll.side_effect = [None, None]
            with mock.patch.object(owner.subprocess, "Popen", return_value=process), mock.patch.object(owner, "sampled_resources", side_effect=RuntimeError("fixture monitor failure")):
                with self.assertRaisesRegex(RuntimeError, "fixture monitor failure"):
                    owner.Jobs(root, evidence).run("fixture", ["never-executed"], 1)
            process.terminate.assert_called_once()
            process.wait.assert_called_once_with(timeout=15)
            self.assertTrue((evidence / "fixture/supervisor-stop.sdn").is_file())
            self.assertFalse((evidence / "fixture/owner.env").exists())


if __name__ == "__main__":
    unittest.main()
