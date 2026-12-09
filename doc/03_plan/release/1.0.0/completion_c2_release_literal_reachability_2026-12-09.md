# C2 release script inventory: literal reachability starting points

Source: [release/1.0.0 at dae46671801b](https://github.com/ormastes/simple/tree/dae46671801b73aa38e8b843a88d3ed54d2461f7). This supplements the [completion plan](simple_completion_plan_2026-12-08.md) and the existing [bootstrap caller inventory](../../infra/bootstrap/bootstrap_caller_inventory_2026-12-06.sdn) and [redesign inventory](../../infra/bootstrap/bootstrap_redesign_inventory_2026-12-06.sdn). Those inventories own the detailed disposition of the bootstrap scripts; do not create replacement tickets for the same work.

The [SDN companion](completion_c2_release_literal_reachability_2026-12-09.sdn) records 11 release/workflow roots, 247 inline run steps, 135 action references, 1,773 distinct literal candidate nodes and 2,758 source-step/path edges. These are **source evidence, not an executed process tree**. There are 114 distinct existing literal target paths referenced directly from the run blocks. 205 run blocks have a job or step condition; six contain a textual generated-script/heredoc hint. No selected action row has a relative local-action reference.

### Executed port of the release tool shard planner

The `resolve` job in `.github/workflows/platform-wide-tools-rc.yml` now asks the existing `cross-compile-platform-tools.shs` owner for `--dry-run --tools-per-job N`. Its JSON supplies the cross, Darwin and Windows MSVC job matrices and the per-platform receipt merge. The owner uses POSIX shell builtins to group its resolved tool keys. An adjacent `caret_suite,cs` pair stays together because the build can copy the suite executable to create the alias. The workflow no longer invokes Python for this grouping.

The prior workflow at `f98766763c8724fe7b985eef514460c24a914c5e` supplied the Python comparison body. Thirteen tool selections at all four dispatch widths produced 52 byte-identical JSON outputs, including string shard IDs and the trailing newline. With a common source root the rest of each dry-run report also matched. Offline execution of the changed workflow plan fragment wrote the expected output for two valid selections and left the output empty for four rejected ones. The focused fixture passed with `sh test/01_unit/scripts/platform_tool_shards_test.shs`. The broader platform RC suite stopped in the existing mocked compiler check because this host lacks the Linux AArch64 cross sysroot. The baseline owner reproduced the same error. These runs cover local matrix preparation. Remote CI, cross compilation, packaging and the workflow’s other Python steps remain outside this result. [Pinned evidence and per-case output digests](completion_c2_platform_tool_shards_2026-12-09.sdn)

| Entry workflow | Inline run blocks | Action references | Distinct literal targets in run blocks |
|---|---:|---:|---:|
| bootstrap-sanity-evidence | 3 | 1 | 3 |
| bootstrap-scripts-contract | 11 | 4 | 12 |
| build-binaries | 23 | 21 | 9 |
| candidate | 21 | 4 | 10 |
| platform-wide-tools-rc | 26 | 20 | 4 |
| publish | 5 | 2 | 1 |
| release-convergence-checkpoint | 1 | 2 | 1 |
| release | 60 | 32 | 18 |
| rust-bootstrap-multiplatform | 48 | 22 | 36 |
| t32-tools-build | 35 | 14 | 38 |
| t32-tools-release | 14 | 13 | 2 |

The literal closure includes 847 SHS, 10 shell, 27 Python, five Perl, four PowerShell, two BAT, four CMD, one JavaScript module, four shebang wrappers and one opaque executable/link; additionally 839 Simple sources and 29 YAML files. The whole-tree extension census has 3,890 SHS, 41 shell, 227 Python, 369 JS, 16 MJS, five CJS, 82 PowerShell, five BAT, 25 CMD, and 62 Perl paths (23 executable/link bin entries separately). The latter is not a shipped-dependency count. Direct and recursive literal mentions can occur in comments, diagnostics, test setup, documentation or dead branches. Conversely dynamic paths, shell functions, implicit imports, package-manager scripts, startup wrappers, remote actions and virtual/generated sources can execute without existing as a matched literal.

## Porting order and release evidence

1. **Phase 1 seed/setup:** preserve the explicit Phase 1 exception and the existing protected-script inventory. Candidate bootstrap invokes `scripts/bootstrap/bootstrap-from-scratch.sh`; the release workflow also references `scripts/bootstrap/build-next-phase-ci.shs`. The presence of either is not evidence that Phase 2–4 need an external shell once the installed SDK exists. Assign the phase boundary in the actual command receipt.
2. **Candidate and release orchestration:** candidate qualification names the Simple release owner `src/app/release/main.spl`, policy parity, planner admission and payload checking scripts. Release names installed CLI, test-runner, MCP and LSP entry files. Join the actual launched executable identities and argument boundaries to these source owners rather than porting all literal targets blindly.
3. **Packaging and Windows:** release names the Phase 1 SPK producer, immutable-draft staging, phase schema and setup scripts. Separate platform-required installer/bootstrap roles from code still needed by an installed SDK. The PowerShell/CMD/BAT references remain unqualified until traced on the applicable Windows hosts.
4. **Tool RC and external actions:** retain separate T32/tool and package compatibility qualification. Distinguish externally operated CI and publishing actions from runtime dependencies. Generated script hints need inspection of the actual generated artifact and its launch site; a heuristic match alone cannot qualify removal.
5. **Installed self-hosting gate:** on each advertised host, record clean Phase 1 -> compiler -> installed toolchain -> test -> package receipts with executable digest, parent operation, platform, command/arguments (redacted for secrets), start/end, exit, and phase. Audit descendants after removing the external Python/Node/shell executables from the agreed isolated environment. An actually invoked external tool remains a C2 gap even when the literal graph misses it. Never infer pass from a zero-call static search or a successful source-only check.

C2 remains open. The graph is a triage denominator for the selected roots only, not the complete actual reachability or subprocess census called for by the plan.

## Reproduce the source-only inventory

The following one-off offline audit generator is documentation, not a production SDK dependency. It uses Git and PyYAML to parse the pinned workflow run blocks, follows only existing literal script/source paths, and does not execute any repository scripts. Save the fenced code to a temporary file without changing its bytes; invoke `python3 <generator> <repo-root> dae46671801b73aa38e8b843a88d3ed54d2461f7 <new-output.sdn>`. The companion records its SHA-256. Compare new output to the immutable receipt.

```python
import collections, hashlib, json, pathlib, re, subprocess, sys, yaml
root=pathlib.Path(sys.argv[1]); rev=sys.argv[2]; dest=pathlib.Path(sys.argv[3])
def git(*args): return subprocess.check_output(['git','-C',str(root),*args])
rows=git('ls-tree','-r','-z',rev).split(b'\0')
tree={}
for row in rows:
 if not row: continue
 a,p=row.split(b'\t',1); mode,kind,oid=a.decode().split()
 if kind=='blob':tree[p.decode()]=(mode,oid)
workflows=['bootstrap-sanity-evidence','bootstrap-scripts-contract','build-binaries','candidate','platform-wide-tools-rc','publish','release-convergence-checkpoint','release','rust-bootstrap-multiplatform','t32-tools-build','t32-tools-release']
roots=['.github/workflows/'+s+'.yml' for s in workflows]
assert all(p in tree for p in roots)
suffixes={'.sh','.shs','.py','.js','.mjs','.cjs','.ps1','.bat','.cmd','.pl','.spl','.yml','.yaml'}
pat=re.compile(r'(?<![\w/.-])(?:\./)?(?:scripts|bin|tools|src|test|config|\.github)/(?:[A-Za-z0-9_.+-]+/)*[A-Za-z0-9_.+-]+')
proc=re.compile(r'(?<![\w.-])(bash|sh|dash|zsh|python(?:3(?:\.\d+)?)?|node(?:js)?|npm|npx|pwsh|powershell(?:\.exe)?|perl|ruby|awk|sed|jq|curl|wget|cargo|rustc|git|gh|cmake|make|ninja)(?![\w.-])',re.I)
def owned(p):
 return not (p.startswith('src/compiler_rust/vendor/') or p.startswith('src/runtime/vendor/') or '/node_modules/' in p)
def eligible(p):
 return owned(p) and ((p.startswith('bin/') and tree[p][0] in {'100755','120000'}) or pathlib.PurePosixPath(p).suffix in suffixes)
def content(p):return git('cat-file','blob',tree[p][1]).decode('utf-8',errors='replace')
def refs(s):return sorted({m.group().removeprefix('./') for m in pat.finditer(s) if m.group().removeprefix('./') in tree and eligible(m.group().removeprefix('./'))})
def markers(s):return sorted({m.group().lower() for m in proc.finditer(s)})
def kind(p,s):
 ext=pathlib.PurePosixPath(p).suffix.lower()
 if ext in suffixes:return ext[1:]
 if s.startswith('#!'):return 'shebang-wrapper'
 return 'opaque-bin'
edges=set(); steps=[]; actions=[]; nodes={}; q=collections.deque(roots); seen=set()
for p in roots:
 w=yaml.load(content(p),Loader=yaml.BaseLoader)
 for job,j in w.get('jobs',{}).items():
  if 'uses' in j:actions.append((p,job,0,j['uses']))
  default=j.get('defaults',{}).get('run',{}).get('shell',w.get('defaults',{}).get('run',{}).get('shell',''))
  for n,st in enumerate(j.get('steps',[]),1):
   if 'uses' in st:actions.append((p,job,n,st['uses']))
   if 'run' in st:
    s=st['run']; refs1=refs(s); marks=markers(s); generated=bool(re.search(r'<<-?\s*[\'"]?[A-Za-z_][A-Za-z0-9_]*|(?:cat|printf|echo)\s+[^\n]*>[^\n]*\.(?:shs?|py|ps1|js)\b',s))
    steps.append((p,job,n,st.get('name',''),st.get('shell',default) or 'runner-default',bool(st.get('if') or j.get('if')),len(s.splitlines()),','.join(marks),len(refs1),generated))
    for dst in refs1:edges.add((p,job,n,dst));q.append(dst)
while q:
 p=q.popleft()
 if p in seen:continue
 seen.add(p);s=content(p);nodes[p]=(kind(p,s),tree[p][1],','.join(markers(s)))
 if p in roots:continue
 # Literal references in arbitrary script text, including comments; this is not a call graph.
 for dst in refs(s):
  if dst!=p:edges.add((p,'',0,dst));q.append(dst)
# Denominator: tracked scripts and executable/wrapper locations, exclude vendored.
counts=collections.Counter(k for k,_,_ in nodes.values())
all_by_type=collections.Counter()
for p,(mode,oid) in tree.items():
 if not owned(p): continue
 ext=pathlib.PurePosixPath(p).suffix.lower()
 if ext in {'.sh','.shs','.py','.js','.mjs','.cjs','.ps1','.bat','.cmd','.pl'}:all_by_type[ext[1:]]+=1
 elif p.startswith('bin/') and (mode=='100755' or mode=='120000'):all_by_type['bin-executable-or-link']+=1
def val(x):return 'true' if x is True else 'false' if x is False else str(x) if isinstance(x,int) else json.dumps(x,ensure_ascii=False)
with dest.open('w') as f:
 f.write('schema: "simple.completion.c2-release-literal-reachability/v1"\n')
 f.write('source_revision: '+val(rev)+'\n')
 f.write('scope: "Named release workflows, inline run blocks, literal existing path references; candidate edges only, not actual execution or complete import/process graph"\n')
 f.write('generator_sha256: '+val(hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest())+'\n')
 for k,v in [('workflow_roots',len(roots)),('run_steps',len(steps)),('action_rows',len(actions)),('literal_nodes',len(nodes)),('literal_edges',len(edges))]:f.write(f'{k}: {v}\n')
 def table(name,header,rows):
  f.write(name+' |'+', '.join(header)+'|\n')
  for row in rows:f.write('    '+', '.join(map(val,row))+'\n')
 table('tracked_language_candidates',['kind','paths'],sorted(all_by_type.items()))
 table('reachable_literal_node_counts',['kind','paths'],sorted(counts.items()))
 table('workflow_run_steps',['workflow','job','step','name','shell','conditional','lines','process_text_markers','existing_path_refs','generated_script_hint'],steps)
 table('workflow_actions',['workflow','job','step','uses'],sorted(actions))
 table('literal_nodes_by_path',['path','kind','blob_oid','process_text_markers'],[(p,*nodes[p]) for p in sorted(nodes)])
 table('literal_edges_by_origin',['source','job','step','target'],sorted(edges))
print('roots',len(roots),'steps',len(steps),'actions',len(actions),'nodes',len(nodes),'edges',len(edges),'kinds',dict(counts),'tracked',dict(all_by_type))
```
