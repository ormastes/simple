import importlib.util
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location('gdb_provider_environment', Path(__file__).with_name('phase4-gdb-provider.py'))
provider = importlib.util.module_from_spec(spec)
spec.loader.exec_module(provider)


class ProviderEnvironmentBoundaryTests(unittest.TestCase):
    def command(self, env):
        return provider.collector_command(['C:/private/gdb.exe', '--version'], Path('collector.py'), 'a' * 64, Path('evidence'), 'probe', env, 1024, 30)

    def test_auxiliary_inherits_without_serializing_ambient_secrets(self):
        secrets = {'GH_TOKEN': 'fixture-secret-1', 'ACTIONS_RUNTIME_TOKEN': 'fixture-secret-2', 'LONG_AMBIENT_A': 'x' * 20000, 'LONG_AMBIENT_B': 'y' * 20000}
        with mock.patch.dict(os.environ, secrets):
            command, mode = self.command(None)
        self.assertEqual(mode, 'inherited')
        self.assertNotIn('env', command)
        self.assertLess(len(' '.join(command)), 2048)
        for key, value in secrets.items():
            self.assertNotIn(key, ' '.join(command))
            self.assertNotIn(value, ' '.join(command))

    def test_private_gdb_serializes_only_allowlisted_environment(self):
        env = dict(PATH='C:/private/bin;C:/Windows/System32', PYTHONHOME='C:/private', PYTHONNOUSERSITE='1', PYTHONDONTWRITEBYTECODE='1')
        command, mode = self.command(env)
        self.assertEqual(mode, 'clean-prefix')
        self.assertIn('env', command)
        self.assertIn('PYTHONHOME=C:/private', command)
        with self.assertRaisesRegex(ValueError, 'environment keys'):
            self.command(dict(env, GH_TOKEN='fixture-secret'))

    def test_failed_auxiliary_retains_receipt_log_and_supervisor_stderr(self):
        with tempfile.TemporaryDirectory() as temporary:
            audit = Path(temporary) / 'audit'
            transient = []
            def fail(command, out, name, env, cwd, **limits):
                self.assertIsNone(env)
                transient.append(out)
                for suffix, content in (('.log', 'actual child first cause'), ('.receipt.sdn', 'raw_status=9\n'), ('.supervisor.stderr', 'supervisor diagnostic')):
                    (out / (name + suffix)).write_text(content)
                raise ValueError('expected child failure')
            with mock.patch.object(provider, 'native_probe', side_effect=fail), self.assertRaisesRegex(ValueError, 'expected child failure'):
                provider.run(['native-tool.exe'], audit_root=audit)
            self.assertFalse(transient[0].exists())
            retained = list(audit.iterdir())
            self.assertEqual(len(retained), 1)
            self.assertEqual((retained[0] / 'command.log').read_text(), 'actual child first cause')
            self.assertEqual((retained[0] / 'command.receipt.sdn').read_text(), 'raw_status=9\n')
            self.assertEqual((retained[0] / 'command.supervisor.stderr').read_text(), 'supervisor diagnostic')

    def test_timeout_auxiliary_retains_partial_evidence(self):
        with tempfile.TemporaryDirectory() as temporary:
            audit = Path(temporary) / 'audit'
            def timeout(command, out, name, env, cwd, **limits):
                (out / (name + '.supervisor.stderr')).write_text('partial timeout detail')
                raise provider.subprocess.TimeoutExpired(command, 60)
            with mock.patch.object(provider, 'native_probe', side_effect=timeout), self.assertRaises(provider.subprocess.TimeoutExpired):
                provider.run(['native-tool.exe'], audit_root=audit)
            self.assertEqual(next(audit.rglob('command.supervisor.stderr')).read_text(), 'partial timeout detail')


if __name__ == '__main__':
    unittest.main()
