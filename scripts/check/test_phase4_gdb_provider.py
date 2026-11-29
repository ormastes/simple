import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('gdb_provider', Path(__file__).with_name('phase4-gdb-provider.py'))
provider = importlib.util.module_from_spec(spec)
spec.loader.exec_module(provider)


class ProviderBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.binary = self.root / 'prefix/ucrt64/bin/gdb.exe'
        self.binary.parent.mkdir(parents=True)
        self.binary.write_bytes(b'fixture-only, never executed')
        self.files = [dict(path='prefix/ucrt64/bin/gdb.exe', sha256=provider.sha(self.binary), bytes=self.binary.stat().st_size)]
        self.tree = provider.tree_digest(self.files)
        self.manifest = self.root / 'provider.sdn'
        self.fields = dict(schema='phase4-gdb-provider-v1', target='x86_64-pc-windows-gnu', abi='gnu', prefix_relative='prefix/ucrt64', gdb_relative=self.files[0]['path'], gdb_sha256=self.files[0]['sha256'], tree_sha256=self.tree, file_count=1, dll_count=0)
        self.fields.update(status='PASS', qualification='private-gdb-version-mi2-only')
        for key, value in self.files[0].items():
            self.fields['file.000000.' + key] = value
        provider.write_sdn(self.manifest, self.fields)

    def read(self):
        return provider.read_provider(self.manifest, provider.sha(self.manifest), self.tree)

    def test_exact_manifest_and_tree(self):
        result = self.read()
        self.assertEqual(result['files'], self.files)
        self.assertEqual(result['native_dlls'], [])

    def test_modified_private_data_rejected(self):
        self.binary.write_bytes(b'changed payload')
        with self.assertRaisesRegex(ValueError, 'private file changed'):
            self.read()

    def test_extra_private_file_rejected(self):
        self.binary.with_name('ambient.dll').write_bytes(b'extra')
        with self.assertRaisesRegex(ValueError, 'inventory changed'):
            self.read()

    def test_removed_private_file_rejected(self):
        self.binary.unlink()
        with self.assertRaisesRegex(ValueError, 'inventory changed'):
            self.read()

    def test_manifest_pin_rejected(self):
        with self.assertRaisesRegex(ValueError, 'manifest pin'):
            provider.read_provider(self.manifest, '0' * 64, self.tree)

    def test_tree_pin_rejected(self):
        with self.assertRaisesRegex(ValueError, 'tree pin'):
            provider.read_provider(self.manifest, provider.sha(self.manifest), '0' * 64)

    def test_duplicate_scalar_rejected(self):
        with self.manifest.open('a') as stream:
            stream.write('schema: "phase4-gdb-provider-v1"\n')
        with self.assertRaisesRegex(ValueError, 'invalid SDN scalar'):
            self.read()

    def test_incomplete_qualification_rejected(self):
        self.fields['status'] = 'FAILED'
        provider.write_sdn(self.manifest, self.fields)
        with self.assertRaisesRegex(ValueError, 'qualification incomplete'):
            self.read()

    def test_path_traversal_rejected(self):
        with self.assertRaisesRegex(ValueError, 'unsafe path'):
            provider.contained(self.root, '../elsewhere')

    def test_windows_drive_rejected(self):
        with self.assertRaisesRegex(ValueError, 'unsafe path'):
            provider.contained(self.root, 'C:/elsewhere')

    def test_mi_requires_actual_result_records(self):
        provider.check_mi_results('~"version banner"\n1^done\n2^done,features=[]\n3^exit\n')
        for text in ('~"1^done"\n2^done\n3^exit\n', '1^error\n1^done\n2^done\n3^exit\n', '1^done\n2^done\n3^exit\n^done\n', '1^done\n2^running\n3^exit\n', '1^done\n1^done\n2^done\n3^exit\n'):
            with self.subTest(text=text), self.assertRaises(ValueError):
                provider.check_mi_results(text)


if __name__ == '__main__':
    unittest.main()
