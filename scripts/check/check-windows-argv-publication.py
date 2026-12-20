"""Inspect a strict x64 hosted entry object and its LLD map after linking."""

import argparse
import os
from pathlib import Path
import re
import struct
import subprocess


ROOTS = {
    '__simple_check_disabled_startup_extensions_v1', '__simple_runtime_init',
    '__simple_main', '__simple_runtime_shutdown',
}
ARGV = {
    'spl_init_args', 'spl_arg_count', 'spl_get_arg', 'rt_get_args', 'rt_get_argc',
    'rt_set_args', 'rt_cli_arg_count', 'rt_cli_arg_at', 'rt_core_argc', 'rt_core_argv',
    'rt_core_filtered_argv', 'g_argc', 'g_argv', 'g_filtered_argv',
}


def inspect(entry, map_path, publication, demand, readobj):
    report = subprocess.check_output([readobj, '--relocations', entry], text=True)
    if not re.search(r'^Format: COFF-x86-64$', report, re.M):
        raise ValueError('expected an AMD64 COFF entry object')
    calls = set(re.findall(r'IMAGE_REL_AMD64_REL32\s+(\S+)\s+\(', report))
    lines = map_path.read_text(encoding='utf-8').splitlines()
    if not lines or lines[0].split() != ['Address', 'Size', 'Align', 'Out', 'In', 'Symbol']:
        raise ValueError('expected an LLD COFF /lldmap file')
    symbols = set()
    for line in lines[1:]:
        match = re.fullmatch(r'[0-9a-fA-F]+\s+0+\s+0\s+(\S+)', line)
        if match:
            name = match[1]
            if name.startswith('.weak.') and '.default.' in name:
                name = name[6:].split('.default.', 1)[0]
            symbols.add(name)
    required = ROOTS | ({'spl_init_args'} if publication else {'rt_install_crash_handler'})
    if demand:
        required.add('__module_init_probe')
    for label, found in [('entry relocations', calls), ('map symbols', symbols)]:
        missing = required - found
        if missing:
            raise ValueError(f'{label} missing {", ".join(sorted(missing))}')
    if not publication and 'spl_init_args' in (calls | symbols):
        raise ValueError('unexpected argv publication')
    if demand:
        if not {'spl_arg_count', 'spl_get_arg'} <= symbols:
            raise ValueError('initializer control missing argv readers')
    elif (calls | symbols) & ARGV:
        raise ValueError('unexpected retained argv symbols in the no-demand control')


def launch(exe, args, aspects=None, expected_code=0):
    env = os.environ.copy()
    env.pop('SIMPLE_STARTUP_ASPECTS', None)
    if aspects is not None:
        env['SIMPLE_STARTUP_ASPECTS'] = aspects
    result = subprocess.run([str(exe.resolve()), *args], env=env, capture_output=True, timeout=15)
    if result.returncode != expected_code:
        raise ValueError(f'{exe.name} exited {result.returncode}, expected {expected_code}')
    return result.stdout.replace(b'\r\n', b'\n'), result.stderr


def qualify(plain, capture, omitted, readobj):
    for (entry, link_map, exe), publication, demand in [
        (plain, False, False), (capture, True, True), (omitted, False, True),
    ]:
        with exe.open('rb') as image:
            header = image.read(64)
            if len(header) != 64 or header[:2] != b'MZ':
                raise ValueError(f'{exe.name} lacks a DOS header')
            image.seek(struct.unpack_from('<I', header, 60)[0])
            if image.read(6) != b'PE\0\0\x64\x86':
                raise ValueError(f'{exe.name} is not an AMD64 PE')
        inspect(entry, link_map, publication, demand, readobj)
        for args, aspects in [(['--startup-extension=forbidden'], None),
                              (['--startup-extension', 'forbidden'], None), ([], 'forbidden')]:
            out, err = launch(exe, args, aspects, 125)
            if out or b'this application disables startup extensions' not in err:
                raise ValueError(f'{exe.name} did not reject extensions before application initialization')
    args = ['-x', '--', '--startup-extension=literal']
    expected = b'windows native hello\n'
    for (_, _, exe), first_line in [(plain, b''), (capture, b'init|-x|--|--startup-extension=literal\n'),
                                    (omitted, b'init\n')]:
        out, err = launch(exe, args)
        if err or out != first_line + expected:
            raise ValueError(f'{exe.name} unexpected initializer or application output: {out!r}, {err!r}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ['plain', 'capture-demand', 'omit-demand']:
        parser.add_argument(f'--{option}', required=True, nargs=3, type=Path, metavar=('ENTRY', 'MAP', 'EXE'))
    parser.add_argument('--readobj', default='llvm-readobj')
    args = parser.parse_args()
    try:
        qualify(args.plain, args.capture_demand, args.omit_demand, args.readobj)
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f'{error}\n')
    print('PASS Windows strict startup argv publication controls')
