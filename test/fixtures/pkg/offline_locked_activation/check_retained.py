"""Check the freshly generated four-node frozen fixture's retained bound bytes."""
import hashlib, io, json, os, subprocess, sys, tarfile
from pathlib import Path
import yaml

binary, basedir, repo = map(lambda x: Path(x).resolve(strict=True), sys.argv[1:])
root, = (basedir / 'fixtures').glob('pkg-graph-*')
cold = root / 'cold'
env = dict(os.environ, SIMPLE_USER_STORAGE_ROOT=str(cold), SIMPLE_WORKTREE_STORAGE_ROOT=str(root / 'worktree'))
sha = lambda b: hashlib.sha256(b).hexdigest()
decode = lambda p: yaml.safe_load(p.read_bytes())
pointer, = cold.rglob('active.sdn')
before = pointer.read_bytes(), pointer.stat().st_mtime_ns
lock = root / 'registry.lock.sdn'
before_lock = lock.read_bytes(), lock.stat().st_mtime_ns
p = decode(pointer)
assert p['schema'] == 'simple-registry-graph-active/1' and p['snapshot_generation'] == 2
assert p['snapshot_sha256'] == sha((root / 'snapshot-2/snapshot.sdn').read_bytes())
generation = pointer.parent / ('graph-' + p['receipt_sha256'] + '.sdn')
assert sha(generation.read_bytes()) == p['receipt_sha256']
graph = decode(generation)
l = decode(lock)
assert graph['schema'] == 'simple-registry-graph-generation/1' and l['schema'] == 'simple-registry-graph-lock/1'
want = {'@ormastes/' + s for s in ('greeting', 'branch-a', 'branch-b', 'core')}
assert set(n['package'] for n in graph['nodes']) == set(n['package']['name'] for n in l['nodes']) == want
assert len(graph['nodes']) == len(l['nodes']) == len(l['edges']) == len(graph['edges']) == 4
assert p['root_package'] == graph['root_package'] == '@ormastes/greeting'
objects = root / 'snapshot-2/objects/sha256'
files = size = 0
for selected in l['nodes']:
    name = selected['package']['name']
    n, = [n for n in graph['nodes'] if n['package'] == name]
    a = selected['selected']
    assert n['archive_sha256'] == a['sha256'] and n['sidecar_sha256'] == selected['sidecar_sha256']
    assert n['version'] == selected['package']['version'] == '1.0.0'
    archive = (objects / (a['sha256'] + '.spk')).read_bytes()
    assert len(archive) == a['length'] and sha(archive) == a['sha256']
    assert sha((objects / (n['sidecar_sha256'] + '.sdn')).read_bytes()) == n['sidecar_sha256']
    parent = Path(n['owned_parent']).resolve(strict=True)
    assert parent.is_relative_to(cold)
    payload = (parent / n['generation']).resolve(strict=True)
    assert payload.parent == parent
    receipt = parent / (n['generation'] + '.sdn')
    assert sha(receipt.read_bytes()) == n['receipt_sha256']
    records = decode(receipt)
    members = {m['path']: m for m in records['members']}
    expected = 'lib/' + name.split('/')[1] + '.txt'
    assert set(members) == {'metadata/package.sdn', 'metadata/integrity.sdn', expected}
    assert (payload / expected).read_bytes() == (name + '@1.0.0\n').encode()
    with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tar:
        assert set(tar.getnames()) == set(members)
        for k,m in members.items():
            b = (payload / k).read_bytes()
            assert tar.extractfile(k).read() == b and len(b) == m['bytes'] and sha(b) == m['sha256']
            files += 1
            size += len(b)
    print(name,n['version'],a['length'],a['sha256'],n['sidecar_sha256'],n['receipt_sha256'],flush=True)
verify = subprocess.run([binary,'pkg','verify','@ormastes/greeting','--registry=simple.fixture',
                          '--generation-parent='+str(pointer.parent),'--json'],cwd=root,env=env,capture_output=True,timeout=90)
(basedir/'native-verify.log').write_bytes(verify.stdout + verify.stderr)
assert verify.returncode == 0, verify.stdout + verify.stderr
assert json.loads(verify.stdout) == {'status':'member_bytes_verified','pointer_sha256':sha(before[0]),
                                     'packages':4,'files':files,'bytes':size}
stages = set(cold.rglob('.simple-package-stage-*'))
older = root/'snapshot-1'
cmd = [binary,'pkg','install','@ormastes/greeting@1.0.0','--kind=library','--registry=simple.fixture',
       '--registry-binding='+str(older/'binding.sdn'),'--toolchain-version='+str(repo/'release/version.sdn'),
       '--registry-snapshot-dir='+str(older),'--registry-lock='+str(lock),'--frozen']
denied = subprocess.run(cmd,cwd=root,env=env,capture_output=True,timeout=90)
(basedir/'generation-rollback.log').write_bytes(denied.stdout+denied.stderr)
assert denied.returncode == 1 and b'Signed package registry snapshot rolls back accepted metadata or policy' in denied.stdout+denied.stderr, denied.stdout+denied.stderr
assert (pointer.read_bytes(),pointer.stat().st_mtime_ns) == before
assert (lock.read_bytes(),lock.stat().st_mtime_ns) == before_lock and stages == set(cold.rglob('.simple-package-stage-*'))
print('PASS frozen active generation, four signed archive selections, installed members',files,'bytes',size,'pointer',sha(before[0]),'lock',sha(before_lock[0]),'and stale signed metadata refusal',flush=True)
