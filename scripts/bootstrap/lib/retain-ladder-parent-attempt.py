#!/usr/bin/env python3
"""Opt-in Linux bootstrap evidence collection. Never executes/adopts a compiler."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import uuid

FILE_CAP = 16 * 1024**2
TOTAL_CAP = 128 * 1024**2
BINARY_CAP = 128 * 1024**2
BINARY_TOTAL = 256 * 1024**2
FILE_COUNT = 256
EVENT_CAP = 512
LOG_CAP = 64 * 1024**2
PROBE_CAP = 32
ICE_RUN_CAP = 64
SPILL = re.compile(r"\[native-build\] FULL stderr \(([0-9]+) bytes\) saved to: ([^\r\n]+)")
ICE_NAME = re.compile(r"ice_owner|ice_receipt\.tsv|ice_receipt\.[0-9]+\.part|ice_breadcrumbs\.[0-9]+\.log")


def require(value, message):
    if not value:
        raise ValueError(message)


def absolute(path):
    path = Path(path)
    require(path.is_absolute() and '..' not in path.parts, 'absolute contained path required')
    return path


def anchored_open(path, flags=os.O_RDONLY, mode=0o600):
    """Walk each directory through a held fd; never follow any path symlink."""
    require(os.name == 'posix' and hasattr(os, 'O_NOFOLLOW') and os.open in os.supports_dir_fd,
            'Linux/POSIX anchored filesystem operations unavailable')
    path = absolute(path)
    directory = os.open(path.anchor, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        for part in path.parts[1:-1]:
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=directory)
            os.close(directory)
            directory = child
        return os.open(path.name, flags | os.O_NOFOLLOW | os.O_NONBLOCK, mode, dir_fd=directory)
    finally:
        os.close(directory)


def mkdirs(path, fresh=False):
    path = absolute(path)
    directory = os.open(path.anchor, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        for index, part in enumerate(path.parts[1:]):
            try:
                os.mkdir(part, 0o700, dir_fd=directory)
            except FileExistsError:
                require(not fresh or index != len(path.parts) - 2, 'refusing existing evidence directory')
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=directory)
            os.close(directory)
            directory = child
    finally:
        os.close(directory)


def identity(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns)


def read_bytes(path, cap):
    with os.fdopen(anchored_open(path), 'rb') as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_size <= cap, 'nonregular/oversized input')
        data = stream.read(cap + 1)
        require(len(data) == before.st_size and identity(before) == identity(os.fstat(stream.fileno())), 'input changed while reading')
    with os.fdopen(anchored_open(path), 'rb') as current:
        require(identity(before) == identity(os.fstat(current.fileno())), 'input path changed while reading')
    return data


def write_record(path, fields):
    data = ''.join(key + ': ' + json.dumps(value) + '\n' for key, value in fields.items()).encode()
    with os.fdopen(anchored_open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL), 'wb') as stream:
        stream.write(data)


def read_record(path):
    result = {}
    for line in read_bytes(path, 1024**2).decode().splitlines():
        key, value = line.split(': ', 1)
        require(key not in result, 'duplicate SDN field')
        result[key] = json.loads(value)
    return result


def limited_children(path, limit):
    fd = anchored_open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        with os.scandir(fd) as items:
            result = []
            for item in items:
                require(len(result) < limit, 'owned directory inventory exceeds cap')
                result.append(item.name)
            return sorted(result)
    finally:
        os.close(fd)


class Context:
    def __init__(self, path):
        self.path = absolute(path)
        self.workspace = self.path.parents[3]
        require(self.path == self.workspace / 'build/ladder/evidence/parent-context', 'unexpected context location')
        self.config = read_record(self.path / 'context.sdn')
        require(self.config['workspace'] == str(self.workspace), 'context workspace mismatch')
        self.private = absolute(self.config['private'])
        require(self.private.parent == self.workspace / 'build/ladder/private-parent-context', 'private root outside owner')
        self.rows = [read_record(self.path / 'events' / name)
                     for name in limited_children(self.path / 'events', EVENT_CAP)]

    def add(self, fields):
        require(len(self.rows) < EVENT_CAP, 'event cap exceeded')
        row = dict(fields)
        write_record(self.path / 'events' / (f'{len(self.rows):04d}.sdn'), row)
        self.rows.append(row)

    def omit(self, role, path, reason, **fields):
        self.add(dict(role=role, original=str(path), status='omitted', extent='none', reason=str(reason), **fields))

    def owned(self, path, roots):
        path = absolute(path)
        require(any(path.is_relative_to(root) for root in roots), 'input outside declared owner roots')
        return path

    def snapshot(self, role, path, roots, binary=False, announced=None):
        path = Path(path)
        destination = None
        created = False
        try:
            self.owned(path, roots)
            cap, aggregate = (BINARY_CAP, BINARY_TOTAL) if binary else (FILE_CAP, TOTAL_CAP)
            copied = [row for row in self.rows if row.get('status') == 'copied' and row.get('binary') == binary]
            require(sum(row.get('status') == 'copied' for row in self.rows) < FILE_COUNT, 'file count cap exceeded')
            total = sum(row['bytes'] for row in copied)
            with os.fdopen(anchored_open(path), 'rb') as source:
                before = os.fstat(source.fileno())
                require(stat.S_ISREG(before.st_mode), 'input is not a regular file')
                require(announced is None or before.st_size == announced, 'advertised size mismatch')
                require(before.st_size <= cap and total + before.st_size <= aggregate, 'file/aggregate byte cap exceeded')
                destination_root = self.workspace / 'build/ladder/producer/parent' if binary else self.path / 'data'
                destination = destination_root / (f'{len(self.rows):04d}-' + re.sub('[^a-zA-Z0-9_.-]', '_', role))
                digest = hashlib.sha256()
                with os.fdopen(anchored_open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL), 'wb') as output:
                    created = True
                    remaining = before.st_size
                    while remaining:
                        block = source.read(min(1024**2, remaining))
                        require(block, 'input shortened while copying')
                        output.write(block)
                        digest.update(block)
                        remaining -= len(block)
                    require(not source.read(1), 'input grew while copying')
                require(identity(before) == identity(os.fstat(source.fileno())), 'input changed while copying')
            with os.fdopen(anchored_open(path), 'rb') as current:
                require(identity(before) == identity(os.fstat(current.fileno())), 'input path replaced while copying')
            self.add(dict(role=role, original=str(path), status='copied', binary=binary, bytes=before.st_size,
                          sha256=digest.hexdigest(), extent=f'[0,{before.st_size})', retained=str(destination),
                          device=before.st_dev, inode=before.st_ino, mtime_ns=before.st_mtime_ns))
        except (ValueError, OSError) as error:
            if created:
                # Remove only the new output leaf through its anchored parent.
                parent_fd = anchored_open(destination.parent, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    try:
                        os.unlink(destination.name, dir_fd=parent_fd)
                    except FileNotFoundError:
                        pass
                finally:
                    os.close(parent_fd)
            self.omit(role, path, error, advertised_bytes=announced)

    def candidate(self, path):
        path = absolute(path)
        bootstrap = self.workspace / 'build/bootstrap'
        allowed_stage = bool(re.fullmatch(r'stage[1-4]/simple', path.relative_to(bootstrap).as_posix())) if path.is_relative_to(bootstrap) else False
        require(allowed_stage or path.is_relative_to(self.private / 'resolver'), 'unexpected selected compiler authority')
        data = read_bytes(path, BINARY_CAP)
        return dict(candidate=str(path), candidate_bytes=len(data), candidate_sha256=hashlib.sha256(data).hexdigest())

    def collect(self, parent_log):
        require(not (self.path / 'collection.sdn').exists(), 'terminal collection already exists')
        write_record(self.path / 'collection-started.sdn', dict(status='started'))
        probes = [r for r in self.rows if r.get('event') == 'probe']
        advertised = []
        scanned = 0
        logs = [Path(parent_log)]
        if len(probes) <= PROBE_CAP:
            logs += [self.owned(p['probe'], [self.private / 'resolver']) / 'build.log' for p in probes]
        else:
            self.omit('probe-inventory', self.private / 'resolver', 'probe cap exceeded')
        for log_path in logs:
            try:
                require(log_path == self.workspace / 'build/ladder/evidence/step.log' or log_path.is_relative_to(self.private / 'resolver'), 'unexpected parent/probe log')
                data = read_bytes(log_path, LOG_CAP - scanned)
                scanned += len(data)
                advertised += SPILL.findall(data.decode(errors='replace'))
            except (OSError, ValueError) as error:
                self.omit('advertisement-inventory', log_path, error)
        try:
            advertised = list(dict.fromkeys(advertised))
            require(len(advertised) <= FILE_COUNT, 'advertised file count exceeds cap')
            for size, path in advertised:
                if not re.fullmatch(r'native-build-stderr-[0-9]+-[0-9]+\.log', Path(path).name):
                    self.omit('child-stderr', path, 'unexpected advertised filename')
                else:
                    self.snapshot('child-stderr', path, [self.private / 'tmp'], announced=int(size))
        except (OSError, ValueError) as error:
            self.omit('advertisement-inventory', parent_log, error)
        if len(probes) <= PROBE_CAP:
            for probe in probes:
                root = self.owned(probe['probe'], [self.private / 'resolver'])
                names = ['source-path', 'build.log', 'build-exit-status']
                try:
                    build_rc = int(read_bytes(root / 'build-exit-status', 32).strip())
                    if build_rc == 0:
                        names += ['run.log', 'run.stderr', 'run-exit-status']
                        if int(read_bytes(root / 'run-exit-status', 32).strip()) == 0:
                            names += ['expected-lf', 'expected-crlf']
                except (OSError, ValueError):
                    pass  # Missing status is retained as an omission below.
                for name in names:
                    self.snapshot('resolver-' + name, root / name, [self.private / 'resolver'])
                self.snapshot('resolver-source', probe['source'], [self.workspace / 'build/bootstrap/compiler-probes'])
                try:
                    after = self.candidate(probe['candidate'])
                    require(after['candidate_sha256'] == probe['candidate_sha256'], 'candidate changed during probe')
                    self.add(dict(event='probe-identity-after', **after))
                except (OSError, ValueError) as error:
                    self.omit('resolver-candidate-after', probe['candidate'], error)
        for selected in [r for r in self.rows if r.get('event') == 'selected']:
            try:
                after = self.candidate(selected['candidate'])
                require(after['candidate_sha256'] == selected['candidate_sha256'], 'selected parent changed during native execution')
                self.add(dict(event='selected-identity-after', **after))
            except (OSError, ValueError) as error:
                self.omit('selected-parent-after', selected['candidate'], error)
        try:
            for run in limited_children(self.private / 'ice', ICE_RUN_CAP):
                root = self.private / 'ice' / run
                require(re.fullmatch(r'[0-9]+_[A-Za-z0-9]+', run), 'unexpected ICE run directory')
                for name in limited_children(root, FILE_COUNT):
                    if ICE_NAME.fullmatch(name):
                        self.snapshot('ice-' + name, root / name, [self.private / 'ice'])
                    else:
                        self.omit('ice-entry', root / name, 'undeclared ICE filename')
        except (OSError, ValueError) as error:
            self.omit('ice-inventory', self.private / 'ice', error)
        statuses = [r for r in self.rows if r.get('event') == 'native-end']
        started = any(r.get('event') == 'native-start' for r in self.rows)
        if not statuses and started:
            self.omit('native-status', '', 'native rc not observed; never infer child exit from wrapper status')
        if (self.path / 'record-errors.log').exists():
            self.omit('record-operations', self.path / 'record-errors.log', 'one or more evidence operations failed')
        failures = sum(r.get('status') == 'omitted' for r in self.rows)
        write_record(self.path / 'collection.sdn', dict(schema='ladder-parent-collection-v1',
            status='complete' if failures == 0 else 'incomplete', omissions=failures,
            native_rc=statuses[-1]['native_rc'] if statuses else 'unobserved' if started else 'not-started',
            controller_rc=next((r['rc'] for r in reversed(self.rows) if r.get('event') == 'controller-end'), 'unobserved'),
            output_version_rc=next((r['rc'] for r in reversed(self.rows) if r.get('event') == 'output-version-end'), 'not-started'),
            admission='data-only; no compiler/phase/native PASS', ice_entries=sum(r.get('role', '').startswith('ice-') for r in self.rows)))


def init(args):
    require(sys.platform.startswith('linux'), 'parent evidence is Linux-only')
    workspace, context = absolute(args.workspace), absolute(args.context)
    require(context == workspace / 'build/ladder/evidence/parent-context', 'unexpected context root')
    require(1 <= args.phase <= 4, 'self-hosted handed-over phase required')
    mkdirs(context, fresh=True)
    private = workspace / 'build/ladder/private-parent-context' / uuid.uuid4().hex
    for path in (private / 'resolver', private / 'tmp', private / 'ice', context / 'events', context / 'data',
                 workspace / 'build/ladder/producer/parent'):
        mkdirs(path)
    write_record(context / 'context.sdn', dict(schema='ladder-parent-context-v1', workspace=str(workspace),
                                             private=str(private), phase=args.phase,
                                             source_head=os.environ.get('GITHUB_SHA', 'unobserved')))
    with os.fdopen(anchored_open(context / 'private-root.txt', os.O_WRONLY | os.O_CREAT | os.O_EXCL), 'w') as output:
        output.write(str(private) + '\n')
    ctx = Context(context)
    staged = workspace / f'build/bootstrap/stage{args.phase}/simple'
    ctx.snapshot('staged-parent', staged, [staged.parent], binary=True)
    ctx.add(dict(event='operator-diagnostic-controls', SIMPLE_ICE_DIR=os.environ.get('SIMPLE_ICE_DIR', ''),
                 SIMPLE_ICE_ROOT=os.environ.get('SIMPLE_ICE_ROOT', ''), TMPDIR=os.environ.get('TMPDIR', ''),
                 SIMPLE_NATIVE_BUILD_CACHE_DIR=os.environ.get('SIMPLE_NATIVE_BUILD_CACHE_DIR', '')))
    for name in ('SIMPLE_ICE_DIR', 'SIMPLE_ICE_ROOT'):
        if os.environ.get(name):
            ctx.omit('operator-ice-authority', os.environ[name], name + ' preserved; external ICE root is not copied')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operation', choices=['init', 'candidate', 'version', 'probe', 'selected', 'native-start', 'native-end', 'controller-end', 'output-version-end', 'collect', 'finalize', 'gate'])
    parser.add_argument('--context', type=Path, required=True)
    parser.add_argument('--workspace', type=Path)
    parser.add_argument('--phase', type=int)
    parser.add_argument('--candidate', type=Path)
    parser.add_argument('--stdout', type=Path)
    parser.add_argument('--stderr', type=Path)
    parser.add_argument('--rc', type=int)
    parser.add_argument('--probe', type=Path)
    parser.add_argument('--source', type=Path)
    parser.add_argument('--parent-log', type=Path)
    values = list(sys.argv[1:] if argv is None else argv)
    boundary = values.index('--') if '--' in values else len(values)
    args = parser.parse_args(values[:boundary])
    args.command = values[boundary + 1:] if boundary < len(values) else []
    try:
        if args.operation == 'init':
            init(args)
            return 0
        ctx = Context(args.context)
        if args.operation in ('collect', 'finalize'):
            if args.operation == 'collect' or not (ctx.path / 'collection.sdn').exists():
                require(not (ctx.path / 'collection-started.sdn').exists(), 'previous collection failed; not replaying')
                ctx.collect(args.parent_log)
        elif args.operation == 'gate':
            result = read_record(ctx.path / 'collection.sdn')
            require(result['status'] == 'complete', 'evidence admission blocked; compiler status is unchanged')
        elif args.operation == 'native-end':
            require(args.rc is not None, 'native status missing')
            ctx.add(dict(event='native-end', native_rc=args.rc))
        elif args.operation in ('controller-end', 'output-version-end'):
            require(args.rc is not None, 'process status missing')
            ctx.add(dict(event=args.operation, rc=args.rc))
        elif args.operation == 'native-start':
            fields = dict(event='native-start', argc=len(args.command), source_head=os.environ.get('GITHUB_SHA', ''),
                          inherited_ice_dir=os.environ.get('SIMPLE_ICE_DIR', ''), inherited_ice_root=os.environ.get('SIMPLE_ICE_ROOT', ''),
                          RUST_LOG='error', SIMPLE_MONO_ROOT_DISCOVERY='1', SIMPLE_BOOTSTRAP='1',
                          SIMPLE_SCV_INVENTORY_COLD_INIT='1', SIMPLE_PARSE_SHARDING='1')
            fields.update({f'argv_{i:04d}': item for i, item in enumerate(args.command)})
            ctx.add(fields)
        else:
            candidate = ctx.candidate(args.candidate)
            if args.operation == 'candidate':
                ctx.add(dict(event='candidate-before-version', **candidate))
            elif args.operation == 'version':
                before = [r for r in ctx.rows if r.get('event') == 'candidate-before-version' and r['candidate'] == str(args.candidate)]
                if not before or before[-1]['candidate_sha256'] != candidate['candidate_sha256']:
                    ctx.omit('version-candidate-identity', args.candidate, 'candidate identity missing or changed across version')
                ctx.add(dict(event='version', rc=args.rc, **candidate))
                for role, path in (('version-stdout', args.stdout), ('version-stderr', args.stderr)):
                    ctx.snapshot(role, path, [ctx.private / 'resolver'])
            elif args.operation == 'selected':
                ctx.add(dict(event='selected', phase=args.phase, **candidate))
                same = any(r.get('role') == 'staged-parent' and r.get('sha256') == candidate['candidate_sha256'] for r in ctx.rows)
                if not same:
                    ctx.snapshot('selected-parent', args.candidate, [ctx.workspace / 'build/bootstrap', ctx.private / 'resolver'], binary=True)
            elif args.operation == 'probe':
                ctx.owned(args.probe, [ctx.private / 'resolver'])
                ctx.owned(args.source, [ctx.workspace / 'build/bootstrap/compiler-probes'])
                require(re.fullmatch(r'probe\.[A-Za-z0-9]+', args.probe.name), 'unexpected resolver probe directory')
                require(args.source.name == 'hello.spl' and re.fullmatch(r'probe\.[A-Za-z0-9]+', args.source.parent.name), 'unexpected probe source')
                fields = dict(event='probe', probe=str(args.probe), source=str(args.source), **candidate)
                fields.update(SIMPLE_CACHE_SCOPE='bootstrap-compiler-' + args.source.parent.name,
                              SIMPLE_BOOTSTRAP_WHOLE_PROGRAM='1')
                fields.update({f'argv_{i:04d}': item for i, item in enumerate(args.command)})
                ctx.add(fields)
        return 0
    except Exception as error:
        # The owning shell preserves compiler status and records this separately.
        print('parent-evidence: ' + type(error).__name__ + ': ' + str(error), file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
