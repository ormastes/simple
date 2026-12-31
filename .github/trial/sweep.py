"""Type-checks the library in batches: sweep.py <sdk> <work dir> <minutes>.
One program per batch with `use` lines; the build is stopped when it leaves the HIR
phase. A batch that fails earlier is repeated without the modules the errors name."""
import collections, json, os, re, signal, subprocess, sys, time
sdk, work, minutes = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), float(sys.argv[3])
CAP, start = 900, time.time()
os.makedirs(work, exist_ok=True)
files = []
for top in ('src/lib', 'src/app', 'src/compiler', 'src/os'):
    for d, _, fs in os.walk(os.path.join(sdk, top)):
        files += [os.path.relpath(os.path.join(d, f), sdk) for f in fs if f.endswith('.spl')]
files = set(files)
fam = ['', 'nogc_sync_mut/', 'nogc_async_mut/', 'common/', 'gc_async_mut/', 'gc_sync_mut/', 'nogc_async_mut_noalloc/', 'nogc_sync_immut/']
comp = {re.sub(r'(^|/)\d\d\.', r'\1', f[len('src/compiler/'):]): f for f in files if f.startswith('src/compiler/')}
def resolve(m, src):
    path = m.strip('.').replace('.', '/')
    if m.startswith(('std.', 'lib.')): bases = ['src/lib/' + x + path[4:] for x in fam]
    elif m.startswith('compiler.'):
        return next((comp[path[9:] + e] for e in ('.spl', '/__init__.spl') if path[9:] + e in comp), None)
    elif m.startswith(('app.', 'os.')): bases = ['src/' + path]
    else: bases = ['src/lib/' + x + path for x in fam] + [os.path.dirname(src) + '/' + path]
    return next((b + e for b in bases for e in ('.spl', '/__init__.spl') if b + e in files), None)
use = re.compile(r'^\s*(?:pub )?(?:export )?(?:use|import|mod)\s+(?:lazy\s+|type\s+)?([\w.]+)', re.M)
graph = {}
for f in files:
    s = open(os.path.join(sdk, f), encoding='utf8', errors='replace').read(); out = set()
    for m in use.findall(s):
        r = resolve(m, f) or ('.' in m and resolve(m.rsplit('.', 1)[0], f))
        if r: out.add(r)
    graph[f] = out
def closure(f):
    seen, st = {f}, [f]
    while st:
        for y in graph[st.pop()]:
            if y not in seen: seen.add(y); st.append(y)
    return seen
other_target = ('src/lib/nogc_async_mut_noalloc/', 'src/lib/hardware/')
lib = {f for f in files if f.startswith('src/lib/')}
skipped = {'made for other targets': {f for f in lib if f.startswith(other_target)},
           'specs': {f for f in lib if f.endswith('_spec.spl') or '/test/' in f},
           'names no `use` can spell': {f for f in lib if not re.fullmatch(r'[A-Za-z0-9_/]+\.spl', f)}}
todo = lib - set().union(*skipped.values())
for k, v in skipped.items(): print(f'SWEEP left out, {k}: {len(v)}', *sorted({"/".join(f.split("/")[:3]) for f in v})[:12])
clo = {f: closure(f) for f in todo}
print(f'SWEEP {len(todo)} modules to check', flush=True)
bad, found, checked, n = set(), {}, set(), 0
def name(f): return 'std.' + re.sub(r'/__init__$', '', f[len('src/lib/'):-4]).replace('/', '.')
def build(roots, n):
    d = f'{work}/b{n}'; os.makedirs(d)
    open(d + '/main.spl', 'w').write(''.join(f'use {name(r)}\n' for r in sorted(roots)) + '\nfn main() -> i64:\n    0\n')
    for c in (['init', '-q', '.'], ['add', '.'], ['-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-qm', 't']): subprocess.run(['git', '-C', d] + c, check=True)
    log = d + '.log'; t = time.time(); peak = 0
    env = dict(os.environ, SIMPLE_NATIVE_RUNTIME_BUNDLE='core-c-bootstrap', SIMPLE_HOME=sdk, SIMPLE_LIB=sdk + '/src', SIMPLE_BINARY=sdk + '/bin/simple')
    p = subprocess.Popen([sdk + '/bin/simple', 'compile', 'main.spl', '--format=native', '-o', d + '/out'], cwd=d, env=env, stdout=open(log, 'wb'), stderr=subprocess.STDOUT, start_new_session=True)
    end = None
    while end is None:
        time.sleep(2)
        try: peak = max(peak, int(re.search(r'VmRSS:\s+(\d+)', open(f'/proc/{p.pid}/status').read()).group(1)) // 1024)
        except (OSError, AttributeError): pass
        s = open(log, 'rb').read().decode('utf8', 'replace')
        if 'phase=mir state=running' in s: end = 'passed'
        elif p.poll() is not None: end = f'exit {p.returncode}'
        elif time.time() - t > 2700: end = 'time limit'
    try: os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError: pass
    p.wait(); prog = re.findall(r'phase=hir state=running.*? done=(\d+) total=(\d+).*?cached=(\d+)', s)
    return end, s, time.time() - t, peak, prog[-1] if prog else None
first = 'src/lib/nogc_sync_mut/database/sqlite_format/wimage.spl'
while todo - checked - bad:
    if time.time() - start > minutes * 60: break
    rest = {f for f in todo - checked if not clo[f] & bad}
    if not rest: break
    seed = first if first in rest else max(rest, key=lambda f: (len(clo[f]) <= CAP, len(clo[f]), f))
    cur, roots = set(clo[seed]), [seed]
    for f in sorted(rest - cur, key=lambda f: (f.split('/')[:4] != seed.split('/')[:4], len(clo[f] - cur), f)):
        if f not in cur and len(cur | clo[f]) <= CAP: cur |= clo[f]; roots.append(f)
    # Modules of the batch that others import are reached through them; all are named.
    roots = sorted(cur & rest); n += 1
    end, s, sec, peak, prog = build(roots, n)
    errs = {re.sub(r'^(error|\[ERROR\]):?\s*', '', l.strip()) for l in s.split('\n') if re.match(r'\s*(error\b|\[ERROR\]|SCV-E)', l)}
    typed = {e for e in errs if e.startswith('[typecheck]')}
    print(f'SWEEP batch {n}: {end}, {len(roots)} named, {len(cur)} expected, hir done/total/cached={prog}, {sec:.0f} s, {peak} MB, {len(errs)} messages', flush=True)
    for e in sorted(errs):
        if e not in found: found[e] = n; print('SWEEP REFUSED', e[:420], flush=True)
    if end == 'passed' or typed: checked |= cur
    else:
        text = '\n'.join(errs); hit = {f for f in cur if f in text or re.search(r'\b(lib|std)\.' + re.escape(f[len('src/lib/'):-4].replace('/', '.')) + r'\b', text)}
        if not hit: hit = {seed}; print('SWEEP no module named, last lines:', *s.strip().split('\n')[-4:], sep='\n  ')
        bad |= hit; print('SWEEP set aside', *sorted(hit)[:20], flush=True)
        for f in sorted(hit): open(work + '/aside.txt', 'a').write(f + '\n')
left = todo - checked - bad
print(f'SWEEP end: {len(todo & checked)} checked, {len(bad)} set aside, {len(left)} left of {len(todo)}, {len(found)} messages, {n} batches, {(time.time() - start) / 60:.0f} minutes')
json.dump({'checked': sorted(checked), 'aside': sorted(bad), 'left': sorted(left), 'found': found}, open(work + '/sweep.json', 'w'))
