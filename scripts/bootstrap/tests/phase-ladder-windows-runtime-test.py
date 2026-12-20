#!/usr/bin/env python3
"""Execute the production seed argv fragment; fixture is not compiler evidence."""
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

root = Path(__file__).resolve().parents[3]
source = (root/'scripts/bootstrap/phase-ladder-step.shs').read_text()
start = source.index('  seed_file_timeout=${PHASE_LADDER_SEED_FILE_TIMEOUT:-1200}')
end = source.index('\nfi\nnext=0', start)
fragment = source[start:end]
essentials_start = source.index('build_essentials() {')
essentials_end = source.index('\nif [ "$have" -ge 4 ]; then', essentials_start)
essentials = source[essentials_start:essentials_end]
expected_sources = ['src/compositions/kernel_llvm_cranelift',
                    'src/compositions/cuda_disabled',
                    'src/compositions/core_host_slim',
                    'src/compiler', 'src/app', 'src/lib']
with tempfile.TemporaryDirectory(prefix='ladder-runtime-') as directory:
    fixture = Path(directory)
    seed = fixture/'src/compiler_rust/target/bootstrap'
    seed.mkdir(parents=True)
    for name in ('simple', 'simple.exe'):
        path = seed/name
        path.write_text('#!/bin/sh\nprintf "%s\\n" "$@" > captured-argv\n')
        path.chmod(0o755)
    producer = fixture/'fixture-compiler'
    producer.write_text('''#!/bin/sh
set -eu
previous=
output=
for arg in "$@"; do
    if [ "$previous" = --output ]; then output=$arg; fi
    previous=$arg
done
test -n "$output"
printf '%s\\n' "$@" > "$output.argv"
printf 'single=%s\\ncache=%s\\n' "${SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY-unset}" "${SIMPLE_CACHE_MAX_BYTES-unset}" > "$output.env"
printf '#!/bin/sh\\nexit 0\\n' > "$output"
chmod +x "$output"
''')
    producer.chmod(0o755)
    for platform, abi, expected in [('windows-x86_64', '', True),
                                    ('windows-x86_64', 'gnu', True),
                                    ('windows-x86_64', 'msvc', False),
                                    ('linux-x86_64', 'gnu', False),
                                    ('darwin-arm64', '', False)]:
        env = dict(os.environ, platform=platform, SIMPLE_WINDOWS_ABI=abi,
                   exe='.exe' if platform.startswith('windows-') else '',
                   threads='2', cache_root='cache', evidence_root='.')
        subprocess.run(['sh', '-eu', '-c', fragment], cwd=fixture, env=env,
                       check=True, timeout=20)
        argv = (fixture/'captured-argv').read_text().splitlines()
        assert argv[:3] == ['native-build', '--source', 'src/compositions/kernel_llvm_cranelift']
        sources = [argv[index+1] for index, arg in enumerate(argv) if arg == '--source']
        assert sources == expected_sources, (platform, abi, sources)
        assert 'src' not in sources and 'src/os' not in sources
        assert '--entry-closure' in argv
        assert argv[argv.index('--entry')+1] == 'src/app/cli/main.spl'
        assert ('--runtime-bundle' in argv) == expected, (platform, abi, argv)
        if expected:
            assert argv[argv.index('--runtime-bundle')+1] == 'core-c-bootstrap'
        display = (fixture/'seed-argv-display.txt').read_text()
        assert ('--runtime-bundle core-c-bootstrap' in display) == expected
        assert shlex.split(display) == argv, (platform, abi, display, argv)
        env.pop('SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY', None)
        env.pop('SIMPLE_CACHE_MAX_BYTES', None)
        env['selfhost_threads'] = '2'
        env['GITHUB_OUTPUT'] = (fixture/'github-output').as_posix()
        handoff = fixture/('essentials-' + platform + '-' + (abi or 'default'))
        subprocess.run(['sh', '-eu', '-c', essentials + '\nbuild_essentials "$1" "$2"',
                        'fixture', producer.as_posix(), handoff.as_posix()],
                       cwd=fixture, env=env, check=True, capture_output=True, timeout=20)
        expected_entries = {
            'simple_cli': 'src/app/cli/main.spl',
            'simple_test_runner': 'src/app/test_runner_new/main.spl',
            'simple_build_runner': 'src/app/buildrunner/main.spl',
        }
        for name, entry in expected_entries.items():
            captured = (handoff/'essentials'/(name + env['exe'] + '.argv')).read_text().splitlines()
            roots = [captured[index+1] for index, arg in enumerate(captured) if arg == '--source']
            assert roots == expected_sources, (platform, abi, name, roots)
            assert '--entry-closure' in captured
            assert '--low-memory' in captured
            assert '--runtime-bundle' in captured, (platform, abi, name, captured)
            assert captured[captured.index('--runtime-bundle') + 1] == 'core-c-bootstrap', (platform, abi, name, captured)
            assert captured[captured.index('--entry')+1] == entry
            captured_env = dict(line.split('=', 1) for line in
                                (handoff/'essentials'/(name + env['exe'] + '.env')).read_text().splitlines())
            assert captured_env == {'single': 'unset', 'cache': '17179869184'}, (platform, name, captured_env)
        assert (handoff/'essentials'/'STATUS').read_text().splitlines() == [
            name + '=ok' for name in expected_entries]
    env1 = dict(os.environ, platform='linux-aarch64', exe='', selfhost_threads='1',
                GITHUB_OUTPUT=(fixture/'github-output-1').as_posix())
    env1.pop('SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY', None)
    env1.pop('SIMPLE_CACHE_MAX_BYTES', None)
    handoff1 = fixture/'essentials-linux-aarch64-t1'
    subprocess.run(['sh', '-eu', '-c', essentials + '\nbuild_essentials "$1" "$2"',
                    'fixture', producer.as_posix(), handoff1.as_posix()],
                   cwd=fixture, env=env1, check=True, capture_output=True, timeout=20)
    for name in ('simple_cli', 'simple_test_runner', 'simple_build_runner'):
        captured_env = dict(line.split('=', 1) for line in
                            (handoff1/'essentials'/(name + '.env')).read_text().splitlines())
        assert captured_env == {'single': '1', 'cache': '17179869184'}, (name, captured_env)
    env1_override = dict(os.environ, platform='linux-aarch64', exe='', selfhost_threads='1',
                         SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY='0',
                         SIMPLE_CACHE_MAX_BYTES='4294967296',
                         SIMPLE_NATIVE_RUNTIME_BUNDLE='stage4-legacy',
                         GITHUB_OUTPUT=(fixture/'github-output-1-override').as_posix())
    handoff1_override = fixture/'essentials-linux-aarch64-t1-override'
    subprocess.run(['sh', '-eu', '-c', essentials + '\nbuild_essentials "$1" "$2"',
                    'fixture', producer.as_posix(), handoff1_override.as_posix()],
                   cwd=fixture, env=env1_override, check=True, capture_output=True, timeout=20)
    for name in ('simple_cli', 'simple_test_runner', 'simple_build_runner'):
        captured = (handoff1_override/'essentials'/(name + '.argv')).read_text().splitlines()
        assert '--runtime-bundle' in captured, (name, captured)
        assert captured[captured.index('--runtime-bundle') + 1] == 'stage4-legacy', (name, captured)
        captured_env = dict(line.split('=', 1) for line in
                            (handoff1_override/'essentials'/(name + '.env')).read_text().splitlines())
        assert captured_env == {'single': '0', 'cache': '4294967296'}, (name, captured_env)
print('PASS: 5 seed and 21 essential argv/env fixtures use hosted source roots and honor caller overrides (fixture only)')
