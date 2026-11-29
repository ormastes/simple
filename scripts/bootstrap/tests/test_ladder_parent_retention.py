#!/usr/bin/env python3
"""Checker-only synthetic files/statuses; never a compiler or phase admission."""
import contextlib
import importlib.util
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location('parent_retention', ROOT / 'scripts/bootstrap/lib/retain-ladder-parent-attempt.py')
owner = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(owner)


class PortableContracts(unittest.TestCase):
    def test_exact_native_argv_is_not_consumed_as_collector_options(self):
        ctx = mock.Mock()
        with mock.patch.object(owner, 'Context', return_value=ctx):
            rc = owner.main(['native-start', '--context', '/checker/context', '--', '/checker/compiler',
                             'native-build', '--output', 'checker-only'])
        self.assertEqual(rc, 0)
        row = ctx.add.call_args.args[0]
        self.assertEqual([row[f'argv_{i:04d}'] for i in range(row['argc'])],
                         ['/checker/compiler', 'native-build', '--output', 'checker-only'])

    def test_nonzero_native_status_remains_data(self):
        ctx = mock.Mock()
        with mock.patch.object(owner, 'Context', return_value=ctx):
            self.assertEqual(owner.main(['native-end', '--context', '/checker/context', '--rc', '139']), 0)
        self.assertEqual(ctx.add.call_args.args[0]['native_rc'], 139)

    def test_controller_and_output_version_statuses_are_separate_records(self):
        ctx = mock.Mock()
        with mock.patch.object(owner, 'Context', return_value=ctx):
            self.assertEqual(owner.main(['controller-end', '--context', '/checker/context', '--rc', '1']), 0)
            self.assertEqual(owner.main(['output-version-end', '--context', '/checker/context', '--rc', '127']), 0)
        self.assertEqual([call.args[0] for call in ctx.add.call_args_list],
                         [{'event': 'controller-end', 'rc': 1}, {'event': 'output-version-end', 'rc': 127}])

    def test_non_linux_init_refuses_before_creating_directories(self):
        with mock.patch.object(owner.sys, 'platform', 'win32'), mock.patch.object(owner, 'mkdirs') as mkdir, contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(owner.main(['init', '--context', '/checker/context', '--workspace', '/checker', '--phase', '1']), 1)
        mkdir.assert_not_called()

    def test_actual_outer_enablement_is_opt_in_linux_selfhosted(self):
        text = (ROOT / 'scripts/bootstrap/phase-ladder-step.shs').read_text()
        body = text.split('parent_phase=\n', 1)[1].split('if [ -n "$diagnostic_seed_plan" ]', 1)[0]
        shell = Path('C:/Program Files/Git/usr/bin/bash.exe') if os.name == 'nt' else Path('/bin/sh')
        env = os.environ.copy()
        if os.name == 'nt':
            env['PATH'] = str(shell.parent) + os.pathsep + env['PATH']
        script = 'for enabled in "" 1; do for platform in linux-x86_64 windows-x86_64 darwin-arm64; do for have in 0 1 2; do\nPHASE_LADDER_RETAIN_PARENT_CONTEXT=$enabled\nparent_phase=\n' + body + '\nprintf "%s|%s|%s|%s\\n" "$enabled" "$platform" "$have" "$parent_phase"\ndone; done; done\n'
        result = subprocess.run([str(shell)], input=script.encode(), env=env, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = result.stdout.decode().splitlines()
        self.assertEqual(len(rows), 18)
        for row in rows:
            enabled, platform, have, selected = row.split('|')
            self.assertEqual(selected, have if enabled == '1' and platform == 'linux-x86_64' and int(have) >= 1 else '')


class LinuxBoundaries(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Never turn absence of the actual Linux no-follow boundary into PASS.
        if not sys.platform.startswith('linux') or os.open not in os.supports_dir_fd:
            raise RuntimeError('Linux dirfd/O_NOFOLLOW integration UNEXECUTED on this host; use --portable-only for the limited subset')

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='checker-only-parent-retention-')
        self.addCleanup(self.temp.cleanup)
        self.workspace = Path(self.temp.name).resolve()
        self.parent = self.workspace / 'build/bootstrap/stage1/simple'
        self.parent.parent.mkdir(parents=True)
        self.parent.write_bytes(b'checker-only synthetic parent bytes; never executed')
        self.path = self.workspace / 'build/ladder/evidence/parent-context'
        with mock.patch.dict(os.environ, {'SIMPLE_ICE_DIR': '', 'SIMPLE_ICE_ROOT': ''}):
            self.assertEqual(owner.main(['init', '--workspace', str(self.workspace), '--context', str(self.path), '--phase', '1']), 0)
        self.ctx = owner.Context(self.path)
        self.log = self.workspace / 'build/ladder/evidence/step.log'
        self.log.write_text('checker-only parent output\n')

    def call(self, op, *args):
        return owner.main([op, '--context', str(self.path), *map(str, args)])

    def refresh(self):
        self.ctx = owner.Context(self.path)
        return self.ctx

    def ended(self, rc=1):
        self.assertEqual(self.call('native-start', '--', str(self.parent), 'native-build', '--entry', 'checker-only'), 0)
        self.assertEqual(self.call('native-end', '--rc', rc), 0)

    def test_parent_snapshot_is_exact_and_selected_parent_stable(self):
        row = next(r for r in self.ctx.rows if r.get('role') == 'staged-parent')
        self.assertEqual(Path(row['retained']).read_bytes(), self.parent.read_bytes())
        self.assertEqual(row['extent'], f'[0,{self.parent.stat().st_size})')
        self.assertEqual(self.call('selected', '--candidate', self.parent, '--phase', '1'), 0)
        self.ended(0)
        self.assertEqual(self.call('collect', '--parent-log', self.log), 0)
        self.assertEqual(self.call('gate'), 0)

    def test_four_advertised_streams_preserve_full_bytes_hash_and_extent(self):
        lines = []
        for index in range(4):
            path = self.ctx.private / 'tmp' / f'native-build-stderr-123-{index}.log'
            path.write_bytes((f'checker-only stream{index}\n'.encode()) * 800)
            lines.append(f'[native-build] FULL stderr ({path.stat().st_size} bytes) saved to: {path}\n')
        self.log.write_text(''.join(lines))
        self.ended()
        self.assertEqual(self.call('collect', '--parent-log', self.log), 0)
        rows = [r for r in self.refresh().rows if r.get('role') == 'child-stderr']
        self.assertEqual(len(rows), 4)
        for row in rows:
            self.assertEqual(row['status'], 'copied')
            self.assertEqual(Path(row['retained']).read_bytes(), Path(row['original']).read_bytes())
            self.assertEqual(row['sha256'], owner.hashlib.sha256(Path(row['retained']).read_bytes()).hexdigest())

    def test_external_advertisement_does_not_read_global_temp(self):
        outside = self.workspace / 'unowned-secret.log'
        outside.write_bytes(b'checker-only must not be uploaded')
        self.log.write_text(f'[native-build] FULL stderr ({outside.stat().st_size} bytes) saved to: {outside}\n')
        self.ended()
        self.assertEqual(self.call('collect', '--parent-log', self.log), 0)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.call('gate'), 1)
        self.assertTrue(any(r.get('role') == 'child-stderr' and r['status'] == 'omitted' for r in self.refresh().rows))
        self.assertEqual(outside.read_bytes(), b'checker-only must not be uploaded')

    def test_real_symlink_and_symlink_parent_are_never_followed(self):
        outside = self.workspace / 'outside'
        outside.mkdir()
        (outside / 'secret').write_bytes(b'checker-only')
        leaf = self.ctx.private / 'tmp' / 'leaf'
        leaf.symlink_to(outside / 'secret')
        branch = self.ctx.private / 'tmp' / 'branch'
        branch.symlink_to(outside, target_is_directory=True)
        for path in (leaf, branch / 'secret'):
            self.ctx.snapshot('symlink', path, [self.ctx.private / 'tmp'])
        rows = [r for r in self.ctx.rows if r.get('role') == 'symlink']
        self.assertEqual([r['status'] for r in rows], ['omitted', 'omitted'])
        self.assertFalse(any(r.get('retained') for r in rows))

    def test_real_path_replacement_race_is_omitted_without_orphan_copy(self):
        source = self.ctx.private / 'tmp' / 'race.log'
        source.write_bytes(b'checker-only original')
        replacement = source.with_name('replacement')
        replacement.write_bytes(b'checker-only replacement')
        original = owner.anchored_open
        calls = 0
        def racing(path, *args, **kwargs):
            nonlocal calls
            if Path(path) == source:
                calls += 1
                if calls == 2:
                    os.replace(replacement, source)
            return original(path, *args, **kwargs)
        with mock.patch.object(owner, 'anchored_open', side_effect=racing):
            self.ctx.snapshot('race', source, [self.ctx.private / 'tmp'])
        self.assertEqual(self.ctx.rows[-1]['status'], 'omitted')
        self.assertIn('replaced', self.ctx.rows[-1]['reason'])
        self.assertEqual(list((self.path / 'data').iterdir()), [])

    def test_declared_size_and_caps_are_explicit_omissions(self):
        path = self.ctx.private / 'tmp' / 'limits.log'
        path.write_bytes(b'checker-only limits')
        self.ctx.snapshot('wrong-size', path, [path.parent], announced=1)
        with mock.patch.object(owner, 'FILE_CAP', 1):
            self.ctx.snapshot('file-cap', path, [path.parent])
        with mock.patch.object(owner, 'TOTAL_CAP', 1):
            self.ctx.snapshot('aggregate-cap', path, [path.parent])
        self.assertEqual([r['status'] for r in self.ctx.rows[-3:]], ['omitted'] * 3)

    def test_raw_version_frames_survive_original_deletion(self):
        diagnostic = self.ctx.private / 'resolver' / 'diagnostics.checker'
        diagnostic.mkdir()
        stdout, stderr = diagnostic / 'version.stdout', diagnostic / 'version.raw'
        stdout.write_bytes(b'checker-only version stdout\n')
        stderr.write_bytes(b'checker-only version stderr\n')
        self.assertEqual(self.call('candidate', '--candidate', self.parent), 0)
        self.assertEqual(self.call('version', '--candidate', self.parent, '--rc', '1', '--stdout', stdout, '--stderr', stderr), 0)
        stdout.unlink(); stderr.unlink()
        rows = [r for r in self.refresh().rows if r.get('role', '').startswith('version-')]
        self.assertEqual([r['status'] for r in rows], ['copied', 'copied'])
        self.assertEqual([Path(r['retained']).read_bytes() for r in rows],
                         [b'checker-only version stdout\n', b'checker-only version stderr\n'])

    def test_hello_build_failure_frames_and_status_are_not_fabricated(self):
        probe = self.ctx.private / 'resolver/probe.checker'
        probe.mkdir()
        source = self.workspace / 'build/bootstrap/compiler-probes/probe.checker/hello.spl'
        source.parent.mkdir(parents=True)
        source.write_text('checker-only source, never executed')
        (probe / 'source-path').write_text(str(source))
        (probe / 'build.log').write_bytes(b'checker-only rejected Hello build\n')
        (probe / 'build-exit-status').write_text('7\n')
        self.assertEqual(self.call('probe', '--candidate', self.parent, '--probe', probe, '--source', source,
                                   '--', str(self.parent), 'native-build', str(source), '-o', str(probe / 'hello')), 0)
        self.assertEqual(self.call('collect', '--parent-log', self.log), 0)
        rows = self.refresh().rows
        self.assertTrue(any(r.get('role') == 'resolver-build-exit-status' for r in rows))
        self.assertFalse(any(r.get('role') == 'resolver-run.log' for r in rows))

    def test_only_owned_ice_names_are_copied(self):
        run = self.ctx.private / 'ice/123_checker'
        run.mkdir()
        (run / 'ice_receipt.tsv').write_bytes(b'checker-only actual receipt bytes')
        (run / 'unrelated.bin').write_bytes(b'checker-only unrelated file')
        self.ended()
        self.assertEqual(self.call('collect', '--parent-log', self.log), 0)
        rows = [r for r in self.refresh().rows if r.get('role', '').startswith('ice-')]
        self.assertEqual([r['status'] for r in rows], ['copied', 'omitted'])

    def test_finalize_without_exit_record_never_invents_native_status_or_replays(self):
        self.assertEqual(self.call('native-start', '--', str(self.parent), 'native-build'), 0)
        self.assertEqual(self.call('finalize', '--parent-log', self.log), 0)
        first = (self.path / 'collection.sdn').read_bytes()
        self.assertEqual(owner.read_record(self.path / 'collection.sdn')['native_rc'], 'unobserved')
        self.assertEqual(self.call('finalize', '--parent-log', self.log), 0)
        self.assertEqual((self.path / 'collection.sdn').read_bytes(), first)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.call('gate'), 1)

    def test_operator_ice_authority_is_preserved_and_not_copied(self):
        self.assertEqual(self.ctx.config['phase'], 1)
        with mock.patch.dict(os.environ, {'SIMPLE_ICE_DIR': '/operator/private'}):
            # Source-level collector does not mutate an operator environment.
            self.assertEqual(self.call('native-start', '--', str(self.parent)), 0)
            self.assertEqual(os.environ['SIMPLE_ICE_DIR'], '/operator/private')
        self.assertEqual(self.refresh().rows[-1]['inherited_ice_dir'], '/operator/private')


if __name__ == '__main__':
    if '--portable-only' in sys.argv:
        result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(PortableContracts))
        raise SystemExit(0 if result.wasSuccessful() else 1)
    unittest.main()
