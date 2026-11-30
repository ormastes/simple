#!/usr/bin/env python3
"""Controller-only fixtures. No fixture is executed/admitted as a native product."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location("parent_cache", ROOT / "scripts/bootstrap/lib/admit-ladder-parent-cache.py")
owner = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(owner)
PLAN = ROOT / "scripts/bootstrap/diagnostic-continuation/windows-gnu-parent-cache-run46323771355.sdn"

class ParentCache(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.plan = owner.plan_read(PLAN)

    def test_actual_plan_git_product_config_rust_bindings(self):
        for path, key in (("src", "src_tree"), ("config/bootstrap.sdn", "config_blob"), ("src/compiler_rust", "rust_tree")):
            result = subprocess.check_output(["git", "rev-parse", self.plan["source_revision"] + ":" + path], cwd=ROOT).decode().strip()
            self.assertEqual(result, self.plan[key])
        self.assertEqual(self.plan["native_objects"], 539)

    def test_plan_missing_extra_and_invalid_cohort_rejected(self):
        for mutation in ("missing", "extra", "cohort"):
            plan = dict(self.plan)
            if mutation == "missing": del plan["parent_sha256"]
            elif mutation == "extra": plan["force_cache_key"] = "forbidden"
            else: plan["native_objects"] = 1
            path = self.root / "plan.sdn"
            owner.record(path, plan)
            with self.subTest(mutation=mutation), self.assertRaises(RuntimeError): owner.plan_read(path)

    def api_fixture(self, prefix):
        plan = self.plan
        run = dict(id=plan[prefix + "_run"], head_sha=plan["source_revision"], workflow_id=plan["workflow"])
        job = dict(id=plan[prefix + "_job"], run_id=run["id"], status="completed", conclusion="cancelled" if prefix == "timeout" else "success")
        artifact = dict(id=plan[prefix + "_artifact"], name=plan[prefix + "_artifact_name"], expired=False, workflow_run=dict(id=run["id"], head_sha=run["head_sha"]), digest="sha256:" + plan[prefix + "_zip_sha256"])
        return run, job, artifact

    def test_exact_parent_and_timeout_api_metadata(self):
        for prefix in ("parent", "timeout"):
            owner.verify_api(self.plan, prefix, *self.api_fixture(prefix))

    def test_api_source_outcome_digest_and_artifact_tamper_rejected(self):
        for field in ("source", "outcome", "digest", "id"):
            run, job, artifact = self.api_fixture("timeout")
            if field == "source": run["head_sha"] = "0" * 40
            elif field == "outcome": job["conclusion"] = "success"
            elif field == "digest": artifact["digest"] = "sha256:" + "0" * 64
            else: artifact["id"] += 1
            with self.subTest(field=field), self.assertRaises(RuntimeError): owner.verify_api(self.plan, "timeout", run, job, artifact)

    def test_only_reusable_payload_not_old_control_records(self):
        keep = ["build_cache.sdn", "native_provider_identity.receipt", "s000/a.o", "s000/a.o.capsule-receipt", "default/hir/a.hir", "default/hir/a.spab", "default/hir/a.seal"]
        skip = [".native-build-leases/owner", "default/hir/queue-12-0/a.hir", "default/hir/mir-queue-12-0/a.object", "default/hir/a.claim", "build_cache.sdn.merge.lock", "s000/.last-use", "worker.peak_kib"]
        self.assertTrue(all(owner.reusable(Path(x)) for x in keep))
        self.assertFalse(any(owner.reusable(Path(x)) for x in skip))

    def test_workspace_and_ambient_runtime_mismatch_fail_before_git(self):
        with mock.patch.dict(os.environ, {"SIMPLE_WINDOWS_ABI": "gnu", "SIMPLE_RUNTIME_PATH": ""}):
            with mock.patch.object(owner, "git") as git:
                with self.assertRaisesRegex(RuntimeError, "workspace mismatch"): owner.source_binding(self.root, PLAN, self.plan, self.root / "receipt")
                git.assert_not_called()
        with mock.patch.dict(os.environ, {"SIMPLE_WINDOWS_ABI": "gnu", "SIMPLE_RUNTIME_PATH": "foreign"}):
            with self.assertRaisesRegex(RuntimeError, "ambient"): owner.source_binding(self.root, PLAN, self.plan, self.root / "receipt")

    def test_fresh_provider_missing_and_mismatch_rejected(self):
        path = self.root / "provider"
        with self.assertRaisesRegex(RuntimeError, "proof missing"): owner.provider_binding(path, self.plan["provider_sha256"])
        path.write_text("simple-native-provider-identity-v1\nbackend=llvm\nprovider=" + "0" * 64 + "\n")
        with self.assertRaisesRegex(RuntimeError, "provider mismatch"): owner.provider_binding(path, self.plan["provider_sha256"])
        path.write_text("simple-native-provider-identity-v1\nbackend=llvm\nprovider=" + self.plan["provider_sha256"] + "\n")
        owner.provider_binding(path, self.plan["provider_sha256"])

    def cache_fixture(self):
        cache = self.root / "cache"
        scope = cache / self.plan["cache_scope"]
        scope.mkdir(parents=True)
        obj = scope / "aot-checker.o"
        obj.write_bytes(b"checker-only: no native artifact acceptance")
        target = self.plan["workspace"] + "/build/ladder/cache/phase2/" + obj.relative_to(cache).as_posix()
        (cache / "build_cache.sdn").write_text('entries: [ { outputs: [' + json.dumps(target) + '] } ]')
        (cache / "native_provider_identity.receipt").write_text("simple-native-provider-identity-v1\nbackend=llvm\nprovider=" + self.plan["provider_sha256"] + "\n")
        plan = dict(self.plan, native_objects=1, cache_manifest_sha256=owner.digest(cache / "build_cache.sdn"), cache_payload_sha256=owner.inventory_digest(owner.inventory(cache)))
        return cache, obj, plan

    def test_payload_positive_uses_canonical_native_owner(self):
        cache, _, plan = self.cache_fixture()
        with mock.patch.object(owner.shutil, "which", return_value="perl"), mock.patch.object(owner.owner, "run", return_value="") as native:
            rows = owner.validate_cache(cache, plan)
        self.assertEqual(sum(x[0].endswith(".o") for x in rows), 1)
        self.assertIn("-MBootstrapNativeImage=verify_native_object", native.call_args.args[0])

    def test_payload_byte_tamper_rejected_before_native_owner(self):
        cache, obj, plan = self.cache_fixture()
        obj.write_bytes(obj.read_bytes() + b"tamper")
        with mock.patch.object(owner.owner, "run") as native:
            with self.assertRaisesRegex(RuntimeError, "payload bytes"): owner.validate_cache(cache, plan)
            native.assert_not_called()

    def test_manifest_foreign_output_rejected(self):
        cache, _, plan = self.cache_fixture()
        (cache / "build_cache.sdn").write_text('entries: [ { outputs: ["C:/foreign.o"] } ]')
        plan.update(cache_manifest_sha256=owner.digest(cache / "build_cache.sdn"), cache_payload_sha256=owner.inventory_digest(owner.inventory(cache)))
        with mock.patch.object(owner.shutil, "which", return_value="perl"), mock.patch.object(owner.owner, "run", return_value=""):
            with self.assertRaisesRegex(RuntimeError, "manifest output paths"): owner.validate_cache(cache, plan)

    def controller(self, hit=1, native="0", cleanup="not-needed", status="complete"):
        evidence = self.root / "evidence"
        evidence.mkdir()
        helper = self.root / "checker-only-helper"
        helper.write_bytes(b"not executed; checker fixture only")
        marker = "parent-cache ACTIVATED " + self.plan["cache_payload_sha256"]
        log = evidence / "controller.log"
        log.write_text("Cache: reused 99 modules; rebuilt 0.\n" + marker + "\nCache: reused " + str(hit) + " modules; rebuilt 4.\n")
        fields = dict(schema="simple-bounded-process-log-v1", process_group="windows-job", timeout_seconds="18000", max_bytes="67108864", log_leaf="controller.log", helper_sha256=owner.digest(helper), log_sha256=owner.digest(log), bytes_captured=str(log.stat().st_size), status=status, native_exit_status=native, cleanup_status=cleanup, root_exit_policy="wait-job")
        (evidence / "controller.env").write_text("".join(k + "=" + v + "\n" for k, v in fields.items()))
        context = self.root / "context.sdn"
        owner.record(context, dict(plan=str(PLAN), plan_sha256=owner.digest(PLAN), evidence=str(evidence)))
        return argparse.Namespace(context=context, helper=helper, helper_sha256=owner.digest(helper), collector_exit=0), evidence

    def test_bounded_controller_positive_owner_hit_after_activation(self):
        args, evidence = self.controller()
        owner.check_controller(args)
        result = owner.flat(evidence / "controller-assessment.sdn")
        self.assertEqual(result["observed_owner_hit_miss_counters"], [[1, 4]])
        self.assertEqual(result["whole_project_hit_count"], "NOT_INFERRED")

    def test_zero_hit_before_activation_not_accepted_as_reuse(self):
        args, _ = self.controller(hit=0)
        with self.assertRaisesRegex(RuntimeError, "reuse UNPROVEN"): owner.check_controller(args)

    def test_timeout_nonzero_native_and_cleanup_failure_rejected(self):
        for field, value in (("status", "timeout"), ("native", "1"), ("cleanup", "failed")):
            with tempfile.TemporaryDirectory() as directory:
                old = self.root
                self.root = Path(directory)
                args, _ = self.controller(**{field: value})
                with self.subTest(field=field), self.assertRaisesRegex(RuntimeError, "controller failed"): owner.check_controller(args)
                self.root = old

    def test_controller_log_and_helper_tamper_rejected(self):
        args, evidence = self.controller()
        (evidence / "controller.log").write_text("tamper")
        with self.assertRaisesRegex(RuntimeError, "output changed"): owner.check_controller(args)
        args.helper.write_bytes(b"tamper")
        with self.assertRaisesRegex(RuntimeError, "owner changed"): owner.check_controller(args)

    def test_contained_destination_cannot_escape(self):
        with self.assertRaisesRegex(RuntimeError, "escapes|traversal"): owner.contained(self.root, self.root / "../escape")

    def test_relative_destination_resolves_without_parent_loop(self):
        previous = Path.cwd()
        try:
            os.chdir(self.root)
            self.assertEqual(owner.contained(self.root, Path("child")), self.root.resolve() / "child")
        finally:
            os.chdir(previous)

    def test_real_shell_activation_failure_cannot_reach_native_build(self):
        # Mock only the resolver/intake process boundaries. No executable is
        # offered as a qualified product; this exercises the actual shell gate.
        script = self.root / "scripts/bootstrap/build-next-phase-ci.shs"
        script.parent.mkdir(parents=True)
        script.write_bytes((ROOT / "scripts/bootstrap/build-next-phase-ci.shs").read_bytes())
        resolver = script.with_name("resolve-bootstrap-compiler.shs")
        resolver.write_text('printf "%s\\n" "$@" > "$PWD/resolver-argv"\nprintf "%s 1\\n" "$PWD/build/bootstrap/stage1/simple.exe"\n')
        intake = script.parent / "lib/admit-ladder-parent-cache.py"
        intake.parent.mkdir()
        intake.write_text('raise SystemExit(7)\n')
        context = self.root / "build/ladder/evidence/parent-cache/context.sdn"
        env = dict(os.environ, PHASE_LADDER_PARENT_CACHE_CONTEXT=context.as_posix(), PHASE_LADDER_RETAIN_PARENT_CONTEXT="", PHASE_LADDER_PARENT_PHASE="1")
        result = subprocess.run(["C:/Program Files/Git/bin/bash.exe", str(script), "windows-x86_64", "2"], cwd=self.root, env=env, capture_output=True, timeout=20)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertNotIn(b"Building phase", result.stdout)
        argv = (self.root / "resolver-argv").read_text().splitlines()
        self.assertEqual(argv[argv.index("--work-dir") + 1], (context.parent / "resolver").as_posix())

class ProbeRetention(unittest.TestCase):
    """Real files/Git ignored-source guard; prior Hello records are checker fixtures.

    No compiler/Hello binary is executed or admitted by these cleanup tests.
    """
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.workspace = Path(self.temp.name) / "workspace"
        self.workspace.mkdir()
        subprocess.run(["git", "init", "-q", str(self.workspace)], check=True, capture_output=True)
        (self.workspace / ".gitignore").write_text("build/\n")
        self.evidence = self.workspace / "build/ladder/evidence/parent-cache"
        self.evidence.mkdir(parents=True)
        self.source = self.workspace / "build/bootstrap/compiler-probes/probe.fixture/hello.spl"
        self.source.parent.mkdir(parents=True)
        self.body = b'fn main():\n    print "bootstrap-compiler-probe"\n'
        self.source.write_bytes(self.body)
        self.probe = self.evidence / "resolver/probe.records"
        self.probe.mkdir(parents=True)
        fields = {"build-exit-status": b"0\n", "run-exit-status": b"0\n", "run.log": b"bootstrap-compiler-probe\n", "run.stderr": b"", "build.log": b"checker record of prior compile; no execution here"}
        for name, body in fields.items(): (self.probe / name).write_bytes(body)
        spelling = self.source.as_posix()
        if os.name == "nt": spelling = "/" + spelling[0].lower() + spelling[2:]
        (self.probe / "source-path").write_text(spelling + "\n")
        self.compiler = self.workspace / "build/bootstrap/stage1/simple.exe"
        self.compiler.parent.mkdir(parents=True)
        self.compiler.write_bytes(b"checker fixture only; NEVER executed")
        self.plan = dict(owner.plan_read(PLAN), parent_sha256=owner.digest(self.compiler))
        self.context = self.evidence / "context.sdn"
        owner.record(self.context, dict(plan=str(PLAN), plan_sha256=owner.digest(PLAN), workspace=str(self.workspace.resolve()), evidence=str(self.evidence.resolve())))
        self.args = argparse.Namespace(context=self.context, compiler=self.compiler, source=self.source, probe=self.probe)

    def retain(self):
        with mock.patch.object(owner, "plan_read", return_value=self.plan): owner.retain_probe(self.args)

    def ignored(self):
        raw = subprocess.check_output(["git", "ls-files", "--others", "--ignored", "--exclude-standard", "--", ":(glob)**/*.spl"], cwd=self.workspace)
        return raw.decode().splitlines()

    def test_real_git_fixture_retained_before_exact_source_cleanup(self):
        before = self.ignored()
        self.assertIn(self.source.relative_to(self.workspace).as_posix(), before)
        with self.assertRaisesRegex(RuntimeError, "ignored physical source"):
            owner.owner.validate_ignored_sources("catalog\n", before)
        self.retain()
        retained = self.evidence / "provider-qualification"
        self.assertEqual((retained / "hello-source.txt").read_bytes(), self.body)
        self.assertEqual((retained / "build.log").read_bytes(), (self.probe / "build.log").read_bytes())
        self.assertFalse(self.source.parent.exists())
        owner.owner.validate_ignored_sources("catalog\n", self.ignored())
        self.assertTrue(owner.flat(retained / "source-retention.sdn")["source_removed"])

    def test_tampered_source_not_removed_or_exempted(self):
        self.source.write_bytes(self.body + b"# changed")
        with self.assertRaisesRegex(RuntimeError, "source changed"): self.retain()
        self.assertTrue(self.source.exists())
        self.assertFalse((self.evidence / "provider-qualification").exists())

    def test_foreign_source_outside_owned_mktemp_refused(self):
        foreign = self.workspace / "src/hello.spl"
        foreign.parent.mkdir()
        foreign.write_bytes(self.body)
        self.args.source = foreign
        with self.assertRaisesRegex(RuntimeError, "owned mktemp"): self.retain()
        self.assertEqual(foreign.read_bytes(), self.body)
        self.assertTrue(self.source.exists())

    def test_failed_probe_execution_cannot_cleanup_source(self):
        (self.probe / "run-exit-status").write_text("1\n")
        with self.assertRaisesRegex(RuntimeError, "execution failed"): self.retain()
        self.assertTrue(self.source.exists())

    def test_nonempty_owned_directory_never_recursively_removed(self):
        unrelated = self.source.parent / "keep.txt"
        unrelated.write_bytes(b"preserve")
        with self.assertRaises(OSError): self.retain()
        self.assertEqual(unrelated.read_bytes(), b"preserve")
        self.assertTrue((self.evidence / "provider-qualification/hello-source.txt").exists())
        self.assertFalse((self.evidence / "provider-qualification/source-retention.sdn").exists())


if __name__ == "__main__": unittest.main()
