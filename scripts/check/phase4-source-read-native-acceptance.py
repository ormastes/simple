"""Actual Windows scanner subprocess diagnostic; no compiler admission claim."""
import argparse
import hashlib
from pathlib import Path
import re
import struct
import subprocess


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def quote(value):
    return '"' + str(value).replace('\\', '\\\\').replace('"', '\\"').replace('\n', '\\n').replace('\r', '\\r') + '"'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, required=True)
    parser.add_argument('--evidence', type=Path, required=True)
    args = parser.parse_args()
    binary = args.binary.resolve()
    evidence = args.evidence.resolve()
    root = evidence.parent / (evidence.stem + '.artifacts')
    if evidence.exists() or root.exists():
        raise ValueError('evidence and artifacts must be fresh')
    root.mkdir(parents=True)
    fields = {'schema': 'source-read-native-diagnostic-v1', 'status': 'FAIL',
              'binary': str(binary), 'runtime_contract': 'spl_panic exits 1 (runtime.c/runtime_legacy_core.c)',
              'build_provenance': 'supplied binary; separate new-producer qualification required',
              'av_root_fixed': False}
    try:
        data = binary.read_bytes()
        pe = struct.unpack_from('<I', data, 60)[0] if len(data) >= 64 else 0
        if data[:2] != b'MZ' or data[pe:pe + 6] != b'PE\0\0\x64\x86':
            raise ValueError('expected an actual AMD64 PE executable')
        fields['binary_sha256'] = digest(binary)
        empty = root / 'empty-platform.spl'
        empty.write_bytes(b'')
        missing = root / 'missing-source-must-not-exist.spl'
        for name, path in [('empty', empty), ('missing', missing)]:
            stdout, stderr = root / (name + '.stdout'), root / (name + '.stderr')
            with stdout.open('xb') as out, stderr.open('xb') as err:
                # This fixture only scans a source and never spawns descendants.
                # subprocess.run kills and waits for this owned child on timeout.
                result = subprocess.run([str(binary), '--path', str(path)], cwd=root,
                                        stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                        timeout=30, check=False)
            fields[name + '_exit'] = result.returncode
            fields[name + '_stdout_sha256'] = digest(stdout)
            fields[name + '_stderr_sha256'] = digest(stderr)
            if stdout.stat().st_size + stderr.stat().st_size > 1024 * 1024:
                raise ValueError(name + ': diagnostic output exceeds bound')
            output, error = stdout.read_text(errors='replace'), stderr.read_text(errors='replace')
            if name == 'empty':
                if result.returncode != 0 or output.strip() != 'SOURCE-SCAN-CONTINUED bytes=0':
                    raise ValueError('valid empty source did not complete scanner successfully')
            else:
                cause = "panic: explicit source read failed path='" + str(path) + "': "
                matched = re.search(re.escape(cause) + r'[^\r\n]+', error, re.IGNORECASE)
                if result.returncode != 1 or not matched or 'SOURCE-SCAN-CONTINUED' in output + error:
                    raise ValueError('missing input did not stop with exact path, IO cause and provider exit 1')
                fields['observed_read_failure'] = matched.group(0)
        if digest(binary) != fields['binary_sha256']:
            raise ValueError('binary changed during diagnostic')
        fields['status'] = 'PASS'
    except (OSError, ValueError, struct.error, subprocess.TimeoutExpired) as error:
        fields['error'] = str(error)
    finally:
        with evidence.open('x', encoding='utf-8') as stream:
            for key, value in fields.items():
                atom = str(value).lower() if isinstance(value, (bool, int)) else quote(value)
                stream.write(key + ': ' + atom + '\n')
    print('STATUS: ' + fields['status'] + ' (scanner diagnostic only)')
    return 0 if fields['status'] == 'PASS' else 1


if __name__ == '__main__':
    raise SystemExit(main())
