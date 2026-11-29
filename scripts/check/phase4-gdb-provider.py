#!/usr/bin/env python3
"""Freeze a signed MSYS2 UCRT GDB installation; no Simple admission is implied."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def contained(root, relative):
    require(isinstance(relative, str) and '\\' not in relative, 'nonportable path')
    part = Path(relative)
    require(not part.is_absolute() and '..' not in part.parts and ':' not in relative, 'unsafe path')
    original = Path(root) / part
    require(not any(p.is_symlink() for p in (original, *original.parents)), 'symlink path')
    path = original.resolve()
    require(path.is_relative_to(Path(root).resolve()), 'escaping path')
    return path


def tree_digest(files):
    text = ''.join(f"{r['sha256']} {r['bytes']} {r['path']}\n" for r in sorted(files, key=lambda r: r['path']))
    return hashlib.sha256(text.encode()).hexdigest()


def verify_tree(root, files, expected_tree):
    require(tree_digest(files) == expected_tree, 'tree pin mismatch')
    names = [r['path'] for r in files]
    require(len(names) == len(set(names)), 'duplicate files')
    entries = list((Path(root) / 'prefix').rglob('*'))
    require(not any(p.is_symlink() for p in entries), 'private prefix contains symlink')
    actual = {p.relative_to(root).as_posix() for p in entries if p.is_file()}
    require(actual == set(names), 'private prefix file inventory changed')
    for row in files:
        path = contained(root, row['path'])
        require(path.is_file() and path.stat().st_size == row['bytes'] and sha(path) == row['sha256'], 'private file changed: ' + row['path'])
    return expected_tree


def write_sdn(path, fields):
    Path(path).write_text(''.join(key + ': ' + json.dumps(value) + '\n' for key, value in fields.items()), encoding='utf-8')


def read_provider(manifest, expected_sha, expected_tree, root=None):
    manifest = Path(manifest)
    require(sha(manifest) == expected_sha, 'manifest pin mismatch')
    require(manifest.stat().st_size <= 16 * 1024 * 1024, 'oversized manifest')
    flat = {}
    for line in manifest.read_text(encoding='utf-8').splitlines():
        key, separator, value = line.partition(': ')
        require(separator and re.fullmatch(r'[a-z0-9_.]+', key) and key not in flat, 'invalid SDN scalar record')
        flat[key] = json.loads(value)
        require(isinstance(flat[key], (str, int, bool)), 'non-scalar record')
    require(flat['schema'] == 'phase4-gdb-provider-v1' and flat['target'] == 'x86_64-pc-windows-gnu' and flat['abi'] == 'gnu', 'provider schema/target mismatch')
    require(flat.get('status') == 'PASS' and flat.get('qualification') == 'private-gdb-version-mi2-only', 'provider qualification incomplete')
    require(type(flat['file_count']) is int and 0 < flat['file_count'] <= 200000, 'invalid file count')
    require(type(flat['dll_count']) is int and 0 <= flat['dll_count'] <= 512, 'invalid DLL count')
    files = [{field: flat[f'file.{i:06d}.{field}'] for field in ('path', 'sha256', 'bytes')} for i in range(flat['file_count'])]
    flat['files'] = files
    flat['native_dlls'] = [flat[f'dll.{i:04d}'] for i in range(flat['dll_count'])]
    require(len(flat['native_dlls']) == len(set(flat['native_dlls'])), 'duplicate native DLL')
    require(all(name in {r['path'] for r in files} and name.lower().endswith('.dll') for name in flat['native_dlls']), 'native DLL absent from tree')
    require(flat['tree_sha256'] == expected_tree, 'manifest tree pin mismatch')
    verify_tree(Path(root) if root else manifest.parent, files, expected_tree)
    require(any(r['path'] == flat['gdb_relative'] and r['sha256'] == flat['gdb_sha256'] for r in files), 'GDB identity missing')
    return flat


def run(command, audit_root):
    with tempfile.TemporaryDirectory(prefix='phase4-gdb-command-') as evidence:
        try:
            output, _ = native_probe(list(map(str, command)), Path(evidence), 'command', None, Path.cwd(), max_bytes=8 * 1024 * 1024, timeout=60)
            return output
        except Exception:
            audit_root = Path(audit_root)
            audit_root.mkdir(parents=True, exist_ok=True)
            destination = audit_root / Path(evidence).name
            shutil.copytree(evidence, destination)
            raise


def collector_command(command, helper, helper_hash, out, name, env, max_bytes, timeout):
    mode = 'inherited' if env is None else 'clean-prefix'
    argv = [sys.executable, str(helper), '--output-parent', str(out), '--log-leaf', name + '.log', '--receipt-leaf', name + '.receipt.sdn', '--helper-sha256', helper_hash, '--max-bytes', str(max_bytes), '--timeout-seconds', str(timeout), '--term-grace-seconds', '5', '--root-exit-policy', 'wait-job', '--command-environment', mode, '--']
    if env is not None:
        allowed = {'SystemRoot', 'WINDIR', 'TEMP', 'TMP', 'PATH', 'PYTHONHOME', 'PYTHONNOUSERSITE', 'PYTHONDONTWRITEBYTECODE'}
        require(set(env) <= allowed and {'PATH', 'PYTHONHOME', 'PYTHONNOUSERSITE', 'PYTHONDONTWRITEBYTECODE'} <= set(env), 'private GDB environment keys invalid')
        require(all(isinstance(value, str) and '\0' not in value for value in env.values()), 'private GDB environment values invalid')
        argv += ['env', '-i'] + [key + '=' + value for key, value in sorted(env.items())]
    return argv + command, mode


def native_probe(command, out, name, env, cwd, max_bytes=1048576, timeout=30):
    helper = Path(__file__).resolve().parents[1] / 'bootstrap/run-process-group-bounded-log-windows.py'
    helper_hash = sha(helper)
    receipt = out / (name + '.receipt.sdn')
    log = out / (name + '.log')
    command, mode = collector_command(command, helper, helper_hash, out, name, env, max_bytes, timeout)
    with (out / (name + '.supervisor.stdout')).open('wb') as stdout, (out / (name + '.supervisor.stderr')).open('wb') as stderr:
        result = subprocess.run(command, cwd=cwd, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr, timeout=timeout + 15)
    require(result.returncode == 0 and receipt.is_file(), 'native probe supervisor failed')
    records = {}
    for line in receipt.read_text(encoding='utf-8').splitlines():
        key, separator, value = line.partition('=')
        require(separator and key not in records, 'invalid native receipt')
        records[key] = value
    for key, expected in dict(schema='simple-bounded-process-log-v1', status='complete', reason='child-exit', raw_status='0', native_exit_status='0', process_group='windows-job', cleanup_status='not-needed', helper_sha256=helper_hash, log_sha256=sha(log), command_environment=mode).items():
        require(records.get(key) == expected, 'native probe receipt mismatch: ' + key)
    require(sha(helper) == helper_hash, 'native probe owner changed')
    return log.read_text(encoding='utf-8', errors='strict'), helper_hash


def check_mi_results(text):
    records = re.findall(r'^(\d*)\^([A-Za-z][A-Za-z0-9_-]*)(?:,.*)?\r?$', text, re.MULTILINE)
    require(records == [('1', 'done'), ('2', 'done'), ('3', 'exit')], 'private MI2 token results incomplete/unexpected')


PUBLIC_KEYRING_FILES = ('pubring.gpg', 'trustdb.gpg', 'gpg.conf')


def copy_public_keyring(source, destination):
    snapshots = {}
    for name in PUBLIC_KEYRING_FILES:
        path = contained(source, name)
        require(path.is_file(), 'canonical keyring file missing: ' + name)
        snapshots[name] = sha(path)
        shutil.copyfile(path, Path(destination) / name)
        require(sha(path) == snapshots[name] == sha(Path(destination) / name), 'canonical keyring copy changed')
    # This copy has one owner. Disabling locks satisfies pacman-key's
    # read-only verification guard; signature/trust checks remain unchanged.
    with (Path(destination) / 'gpg.conf').open('ab') as config:
        config.write(b'\nlock-never\nno-auto-key-retrieve\nno-auto-check-trustdb\n')
    private = {name: sha(Path(destination) / name) for name in PUBLIC_KEYRING_FILES}
    return snapshots, private


def check_keyring_snapshot(directory, snapshots):
    for name, expected in snapshots.items():
        require(sha(contained(directory, name)) == expected, 'keyring authority/config changed: ' + name)


def verify_signed_package(bash, keyring, authority, archive, out, name):
    with tempfile.TemporaryDirectory(prefix='phase4-gdb-public-keyring-') as private:
        snapshots, copied = copy_public_keyring(keyring, private)
        require(snapshots == authority, 'canonical keyring authority changed between packages')
        command = [str(bash), '-lc', 'export PATH=/usr/bin:/bin; exec /usr/bin/pacman-key --gpgdir "$(/usr/bin/cygpath -u "$1")" --verify "$(/usr/bin/cygpath -u "$2")" "$(/usr/bin/cygpath -u "$3")"', '--', private, str(archive) + '.sig', str(archive)]
        context = {f'argv.{i:04d}': value for i, value in enumerate(command)}
        context.update({'source.' + key.replace('.', '_') + '_sha256': value for key, value in snapshots.items()})
        context.update({'private.' + key.replace('.', '_') + '_sha256': value for key, value in copied.items()})
        write_sdn(out / (name + '.context.sdn'), context)
        native_probe(command, out, name, None, Path.cwd(), max_bytes=1048576, timeout=60)
        check_keyring_snapshot(keyring, snapshots)
        check_keyring_snapshot(private, copied)
        return snapshots, copied


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--msys-root', required=True)
    parser.add_argument('--cache', required=True)
    parser.add_argument('--readobj', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    root, out, cache = Path(args.msys_root).resolve(), Path(args.output).resolve(), Path(args.cache).resolve()
    require(not out.exists(), 'output must be new')
    out.mkdir(parents=True)
    bash = root / 'usr/bin/bash.exe'
    def auxiliary(command):
        return run(command, audit_root=out / 'audit')
    def pacman(command):
        return auxiliary([str(bash), '-lc', 'LC_ALL=C pacman ' + command])
    packages = [line.split() for line in pacman('-Q').splitlines() if line.startswith('mingw-w64-ucrt-x86_64-')]
    require(any(name == 'mingw-w64-ucrt-x86_64-gdb' and version.startswith('18.1-') for name, version in packages), 'requires native UCRT GDB 18.1')
    fields = dict(schema='phase4-gdb-provider-v1', source=os.environ['GITHUB_SHA'], run=os.environ['GITHUB_RUN_ID'], target='x86_64-pc-windows-gnu', abi='gnu', prefix_relative='prefix/ucrt64', gdb_relative='prefix/ucrt64/bin/gdb.exe', package_count=len(packages))
    fields['provider_helper_sha256'] = sha(__file__)
    keyring = Path(auxiliary([str(bash), '-lc', '/usr/bin/cygpath -w "$(/usr/bin/pacman-conf GPGDir)"']).strip()).resolve()
    require(keyring.is_relative_to(root), 'canonical keyring outside owned MSYS2 root')
    fields['keyring_source_relative'] = keyring.relative_to(root).as_posix()
    fields['msys_bash_sha256'] = sha(bash)
    verifier = root / 'usr/bin/pacman-key'
    fields['pacman_key_sha256'] = sha(verifier)
    fields['msys_gpg_sha256'] = sha(root / 'usr/bin/gpg.exe')
    keyring_authority = {name: sha(contained(keyring, name)) for name in PUBLIC_KEYRING_FILES}
    fields.update({'keyring_source.' + key.replace('.', '_') + '_sha256': value for key, value in keyring_authority.items()})
    write_sdn(out / 'keyring-context.sdn', {key: value for key, value in fields.items() if key.startswith(('keyring_', 'msys_', 'pacman_'))})
    verifier_text = verifier.read_text(encoding='utf-8')
    guard = verifier_text[verifier_text.index('check_keyring()'):verifier_text.index('populate_keyring()')]
    (out / 'pacman-key-guard.log').write_text(guard, encoding='utf-8')
    for i, (name, version) in enumerate(sorted(packages)):
        archives = list(cache.glob(name + '-' + version + '-*.pkg.tar.zst'))
        require(len(archives) == 1, 'missing/ambiguous signed package archive: ' + name)
        archive = archives[0]
        require(Path(str(archive) + '.sig').is_file(), 'missing package signature')
        archive_hash, signature_hash = sha(archive), sha(str(archive) + '.sig')
        # Verification is repeated explicitly, independently of pacman installation.
        authority, copied = verify_signed_package(bash, keyring, keyring_authority, archive, out, f'signature-{i:04d}')
        for key, value in copied.items():
            fields[f'package.{i:04d}.keyring_' + key.replace('.', '_') + '_sha256'] = value
        require(sha(archive) == archive_hash and sha(str(archive) + '.sig') == signature_hash, 'signed package changed during verification')
        for key, value in dict(name=name, version=version, payload_sha256=archive_hash, signature_sha256=signature_hash).items():
            fields[f'package.{i:04d}.{key}'] = value
        entries = auxiliary([str(bash), '-lc', 'tar --zstd -tf "$(cygpath -u "$1")"', '--', str(archive)]).splitlines()
        for entry in entries:
            require(entry.startswith(('ucrt64/', '.')) and not entry.startswith('/') and '..' not in Path(entry).parts and '\\' not in entry and ':' not in entry, 'unsafe package entry')
            require(entry.startswith('ucrt64/') or entry in ('.PKGINFO', '.BUILDINFO', '.MTREE', '.INSTALL'), 'unexpected package entry')
        with tempfile.TemporaryDirectory(prefix='phase4-gdb-payload-') as staging:
            auxiliary([str(bash), '-lc', 'tar --zstd -xf "$(cygpath -u "$1")" --no-same-owner -C "$(cygpath -u "$2")"', '--', str(archive), staging])
            for source in sorted(Path(staging).rglob('*')):
                require(not source.is_symlink(), 'package symlink not portable')
                relative = source.relative_to(staging).as_posix()
                if not relative.startswith('ucrt64/') or not source.is_file():
                    continue
                source_hash = sha(source)
                destination = contained(out, 'prefix/' + relative)
                destination.parent.mkdir(parents=True, exist_ok=True)
                require(not destination.exists(), 'duplicate package ownership')
                shutil.copy2(source, destination)
                require(sha(source) == source_hash == sha(destination), 'signed payload copy changed')
        require(sha(archive) == archive_hash and sha(str(archive) + '.sig') == signature_hash, 'signed archive changed during extraction')
    files = [dict(path=p.relative_to(out).as_posix(), sha256=sha(p), bytes=p.stat().st_size) for p in sorted((out / 'prefix').rglob('*')) if p.is_file()]
    fields['file_count'] = len(files)
    fields['tree_sha256'] = tree_digest(files)
    fields['gdb_sha256'] = sha(out / fields['gdb_relative'])
    fields['readobj_sha256'] = sha(args.readobj)
    bin_dlls = [r['path'] for r in files if Path(r['path']).parent.as_posix() == 'prefix/ucrt64/bin' and Path(r['path']).suffix.lower() == '.dll']
    by_name = {Path(path).name.lower(): path for path in bin_dlls}
    require(len(by_name) == len(bin_dlls), 'ambiguous private DLL basename')
    # Python loads extension modules dynamically; inspect these as well as the
    # executable's transitive imports, without claiming dynamic-load admission.
    pending = [fields['gdb_relative']] + bin_dlls + [r['path'] for r in files if Path(r['path']).suffix.lower() == '.pyd']
    visited, dlls = set(), set()
    os_dlls = {'kernel32.dll', 'ntdll.dll', 'advapi32.dll', 'bcrypt.dll', 'crypt32.dll', 'dbghelp.dll', 'dnsapi.dll', 'gdi32.dll', 'imm32.dll', 'iphlpapi.dll', 'mpr.dll', 'msvcrt.dll', 'netapi32.dll', 'normaliz.dll', 'ole32.dll', 'oleaut32.dll', 'psapi.dll', 'rpcrt4.dll', 'secur32.dll', 'setupapi.dll', 'shell32.dll', 'shlwapi.dll', 'user32.dll', 'userenv.dll', 'version.dll', 'winmm.dll', 'ws2_32.dll', 'wtsapi32.dll', 'ucrtbase.dll'}
    os_dlls.update({'comctl32.dll', 'comdlg32.dll', 'dwmapi.dll', 'hid.dll', 'powrprof.dll', 'uxtheme.dll', 'winhttp.dll', 'wininet.dll', 'winspool.drv', 'wintrust.dll'})
    # Python _wmi imports VariantToString, an OS API supplied by Propsys.dll:
    # https://learn.microsoft.com/windows/win32/api/propvarutil/nf-propvarutil-varianttostring
    os_dlls.add('propsys.dll')
    while pending:
        relative = pending.pop()
        if relative in visited:
            continue
        visited.add(relative)
        description = auxiliary([args.readobj, '--file-headers', '--coff-imports', str(out / relative)])
        require('IMAGE_FILE_MACHINE_AMD64' in description, 'private PE must be x86_64: ' + relative)
        imports = re.findall(r'^\s*Name: (\S+)\s*$', description, re.MULTILINE)
        for name in imports:
            name = name.lower()
            if name in os_dlls or name.startswith(('api-ms-win-', 'ext-ms-win-')):
                continue
            require(name in by_name, 'unresolved private DLL: ' + name)
            dlls.add(by_name[name])
            pending.append(by_name[name])
    fields['dll_count'] = len(dlls)
    for i, relative in enumerate(sorted(dlls)):
        fields[f'dll.{i:04d}'] = relative
    for i, row in enumerate(files):
        for key, value in row.items():
            fields[f'file.{i:06d}.{key}'] = value
    env = {key: os.environ[key] for key in ('SystemRoot', 'WINDIR', 'TEMP', 'TMP') if key in os.environ}
    prefix = out / fields['prefix_relative']
    env.update(PATH=str(prefix / 'bin') + os.pathsep + str(Path(os.environ['SystemRoot']) / 'System32'), PYTHONHOME=str(prefix), PYTHONNOUSERSITE='1', PYTHONDONTWRITEBYTECODE='1')
    for key, value in dict(path_relative=fields['prefix_relative'] + '/bin', pythonhome_relative=fields['prefix_relative'], python_no_user_site='1', python_dont_write_bytecode='1', clear_pythonpath=True, clear_pythonstartup=True).items():
        fields['environment.' + key] = value
    verify_tree(out, files, fields['tree_sha256'])
    check_keyring_snapshot(keyring, keyring_authority)
    require(sha(bash) == fields['msys_bash_sha256'] and sha(verifier) == fields['pacman_key_sha256'] and sha(root / 'usr/bin/gpg.exe') == fields['msys_gpg_sha256'], 'MSYS2 verification tools changed')
    version, fields['probe_helper_sha256'] = native_probe([str(out / fields['gdb_relative']), '--version'], out, 'gdb-version', env, prefix)
    require('18.1' in version, 'unexpected private GDB version')
    mi, helper_hash = native_probe([str(out / fields['gdb_relative']), '--nx', '--quiet', '--interpreter=mi2', '-ex', 'interpreter-exec mi "1-gdb-version"', '-ex', 'interpreter-exec mi "2-list-features"', '-ex', 'interpreter-exec mi "3-gdb-exit"'], out, 'gdb-mi2', env, prefix)
    require(helper_hash == fields['probe_helper_sha256'], 'probe owner changed between probes')
    check_mi_results(mi)
    verify_tree(out, files, fields['tree_sha256'])
    require(sha(__file__) == fields['provider_helper_sha256'] and sha(args.readobj) == fields['readobj_sha256'], 'provider inspection source/tool changed')
    fields['qualification'] = 'private-gdb-version-mi2-only'
    fields['status'] = 'PASS'
    write_sdn(out / 'provider.sdn', fields)
    print('GDB provider captured:', len(files), 'files;', len(dlls), 'native DLLs; tree', fields['tree_sha256'])


if __name__ == '__main__':
    main()
