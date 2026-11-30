import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location('gdb_provider_keyring', Path(__file__).with_name('phase4-gdb-provider.py'))
provider = importlib.util.module_from_spec(spec)
spec.loader.exec_module(provider)


class PublicKeyringBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.source = self.root / 'canonical'
        self.source.mkdir()
        for name, text in (('pubring.gpg', 'public-key-fixture'), ('trustdb.gpg', 'established-trust-fixture'), ('gpg.conf', 'no-greeting\n')):
            (self.source / name).write_text(text)
        (self.source / 'private-keys-v1.d').mkdir()
        (self.source / 'private-keys-v1.d/never-copy.key').write_text('SECRET-KEY-FIXTURE')
        (self.source / 'S.gpg-agent').write_text('NEVER-COPY-AGENT')
        self.authority = {name: provider.sha(self.source / name) for name in provider.PUBLIC_KEYRING_FILES}

    def test_private_copy_preserves_authority_and_excludes_secrets(self):
        destination = self.root / 'private'
        destination.mkdir()
        before, copied = provider.copy_public_keyring(self.source, destination)
        self.assertEqual(before, self.authority)
        self.assertEqual({p.name for p in destination.iterdir()}, set(provider.PUBLIC_KEYRING_FILES))
        for name in ('pubring.gpg', 'trustdb.gpg'):
            self.assertEqual(copied[name], self.authority[name])
        self.assertIn('lock-never', (destination / 'gpg.conf').read_text())
        self.assertIn('no-auto-key-retrieve', (destination / 'gpg.conf').read_text())
        self.assertNotIn('lock-never', (self.source / 'gpg.conf').read_text())
        provider.check_keyring_snapshot(self.source, self.authority)

    def test_changed_authority_rejected(self):
        (self.source / 'trustdb.gpg').write_text('changed trust')
        with self.assertRaisesRegex(ValueError, 'authority/config changed'):
            provider.check_keyring_snapshot(self.source, self.authority)

    def test_canonical_private_verification_retains_only_hash_context(self):
        out = self.root / 'evidence'
        out.mkdir()
        private_paths = []
        def native(command, directory, name, env, cwd, **limits):
            self.assertIsNone(env)
            self.assertIn('/usr/bin/pacman-key --gpgdir', command[2])
            private = Path(command[4])
            private_paths.append(private)
            self.assertEqual({p.name for p in private.iterdir()}, set(provider.PUBLIC_KEYRING_FILES))
            provider.check_keyring_snapshot(self.source, self.authority)
            return '', 'a' * 64
        with mock.patch.object(provider, 'native_probe', side_effect=native):
            provider.verify_signed_package(Path('C:/msys/usr/bin/bash.exe'), self.source, self.authority, self.root / 'signed.pkg.tar.zst', out, 'signature-0000')
        self.assertFalse(private_paths[0].exists())
        self.assertEqual([p.name for p in out.iterdir()], ['signature-0000.context.sdn'])
        context = (out / 'signature-0000.context.sdn').read_text()
        self.assertIn(self.authority['pubring.gpg'], context)
        self.assertNotIn('SECRET-KEY-FIXTURE', context)
        self.assertNotIn('public-key-fixture', context)

    def test_authority_change_between_packages_stops_before_verification(self):
        (self.source / 'pubring.gpg').write_text('replacement keys')
        with mock.patch.object(provider, 'native_probe') as native, self.assertRaisesRegex(ValueError, 'authority changed between packages'):
            provider.verify_signed_package(Path('C:/msys/usr/bin/bash.exe'), self.source, self.authority, self.root / 'signed.pkg.tar.zst', self.root, 'signature-0000')
        native.assert_not_called()


if __name__ == '__main__':
    unittest.main()
