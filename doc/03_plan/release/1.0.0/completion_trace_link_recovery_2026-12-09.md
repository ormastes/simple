# A1/C5 exact historical and relative link recovery

Recovery pin: [4742ebd23aa7](https://github.com/ormastes/simple/tree/4742ebd23aa7d17458ac756f42cb70e8b4d615b0).
The pass supplements the [completion plan](simple_completion_plan_2026-12-08.md),
the [original inventory](completion_path_inventory_2026-12-08.sdn) and the
[prior exact tracking joins](completion_tracking_links_2026-12-09.sdn). It
preserves historical paths, tracking IDs and statuses at their recorded pins.

## Previously absent literal targets

The prior 788 absent source/target pairs have 690 distinct target paths.
Compare the seven recorded August–December snapshots, including the original
reference revision, against the recovery tree using exact Git blob identity.

| Current disposition of prior target | Distinct target paths |
|---|---:|
| Now present at the exact path | 2 |
| Absent; one unique current path with identical historical bytes | 10 |
| Absent; multiple same-blob path candidates | 0 |
| Absent; historical path found, no identical current blob | 78 |
| Absent; no such path in the seven sampled historical snapshots | 600 |
| Total | 690 |

The two now-present targets are
`test/02_integration/compiler/data/rev01_ast_hir_tldr_sharing_spec.spl` and
`test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl`.
Neither existed at the seven sampled pins, so this is new path-presence
evidence rather than proof that an earlier file was restored.

The ten unique same-byte navigation candidates are recorded with 17
old-target/historical-pin/blob/current-path rows:

| Earlier target | Current exact-byte candidate |
|---|---|
| `src/compiler/70.backend/backend/vhdl/vhdl_hardware_metadata.spl` | `src/plugins/backend_vhdl/vhdl/vhdl_hardware_metadata.spl` |
| `src/lib/common/spec/evidence/format/evidence_sidecar.spl` | `src/lib/nogc_sync_mut/spec/evidence/format/evidence_sidecar.spl` |
| `test/03_system/compiler/cache/fixtures/l7_l8_host_abi_v3.spl` | `test/fixtures/system_support/compiler/cache/fixtures/l7_l8_host_abi_v3.spl` |
| `test/integration/runtime/scv_wasm_shim_contract_spec.spl` | `test/02_integration/runtime/scv_wasm_shim_contract_spec.spl` |
| `test/unit/app/debug/remote/dwarf_spec.spl` | `test/01_unit/app/debug/remote/dwarf_spec.spl` |
| `test/unit/compiler/driver/libver/libver_sidecar_spec.spl` | `test/01_unit/compiler/driver/libver/libver_sidecar_spec.spl` |
| `test/unit/compiler/loader/completeness_seal/completeness_seal_spec.spl` | `test/01_unit/compiler/loader/completeness_seal/completeness_seal_spec.spl` |
| `test/unit/compiler/semantics/borrow_check_spec.spl` | `test/01_unit/compiler/semantics/borrow_check_spec.spl` |
| `test/unit/lib/engine/resource_handle_spec.spl` | `test/01_unit/lib/engine/resource_handle_spec.spl` |
| `test/unit/lib/log_lite_ring_spec.spl` | `test/01_unit/lib/log_lite_ring_spec.spl` |

Identical bytes give a precise candidate for a human-owned alias or link
repair; they do not by themselves establish a Git rename, accepted
specification semantics, compatibility, or current test execution. The 78
changed-byte paths need history/owner review, and absence from sampled
snapshots does not establish that a path never existed.

## Relative Markdown links

Resolve literal inline Markdown destinations from the stored historical
document blobs relative to the owning document directory. Across the same
1,085 inputs, 239 source documents have 1,054 deduplicated source/target
pairs, of which 1,034 target paths are present and 20 absent at the recovery
pin. There are 58 pairs already present in the older literal-path ledger;
996 are additional pairs (988 current targets present). Anchor existence,
reference-style Markdown, dynamic paths, external URLs and intended meaning
are not resolved.

Reusing only the already observed exact canonical target joins yields six
record joins across two source documents. One additional source path,
`doc/01_research/local/dist_build_scheduler_2026-09-25.md`, has new
navigation to previously matched canonical records via the native build
owner. The union of path navigation candidates grows from 377 to 378; 707
paths still lack even this candidate mapping. This is not an initiative
disposition count and no tracking status is promoted.

The [SDN companion](completion_trace_link_recovery_2026-12-09.sdn) retains
every target disposition, exact historical candidate, relative link and
prior canonical join. Owners should confirm the ten unique matches and
the two now-present tests before changing canonical aliases; the remaining
paths need decision, implementation and current executable evidence.
A1 and C5 remain open.

## Reproduce

The following one-off offline Git audit is documentation, not a shipped
SDK dependency. Save its fenced bytes to a temporary file and invoke
`python3 <generator> <checkout> 4742ebd23aa7d17458ac756f42cb70e8b4d615b0 <output.sdn>`.
The companion pins the generator hash.

```python
import collections,csv,hashlib,json,pathlib,posixpath,re,subprocess,sys,urllib.parse
root=pathlib.Path(sys.argv[1]);rev=sys.argv[2];out=pathlib.Path(sys.argv[3])
prior='682fbc6ef3916681b4a040f3d04e5ec896119e49'
pins=['79126c25822917f89ea2480af5845125cfd15bb9','af2ccf6ea6f791a6c51ba6d3e646147ce96469a3','bde473280a08bcf6017c945c392f45a29b0ea3bc','c49d57cdb240b84d9ce75f7d6b230de1ac6d229d','5942f0b5de97677e47caa25d7e311b9b42ab5ff6','ce6e61c0788aa8f13b93a0df5ebe89b17a1b73fc',prior]
def git(*a):return subprocess.check_output(['git','-C',str(root),*a])
def tables(path):
 text=git('show',rev+':'+path).decode();data={};key=None
 for line in text.splitlines():
  if re.match(r'^\w+ \|',line):key=line.split(' |')[0];data[key]=[]
  elif line.startswith('    ') and key:data[key].append(next(csv.reader([line.strip()],skipinitialspace=True)))
 return data
prefix='doc/03_plan/release/1.0.0/'
inv=tables(prefix+'completion_path_inventory_2026-12-08.sdn')['paths']
old=tables(prefix+'completion_tracking_links_2026-12-09.sdn')
absent=[r for r in old['references'] if r[3]=='absent'];targets=collections.Counter(r[1] for r in absent)
assert len(inv)==1085 and len(absent)==788 and len(targets)==690
def owned(p):return not (p.startswith('src/compiler_rust/vendor/') or p.startswith('src/runtime/vendor/') or p in ('src/runtime/miniaudio.h','src/runtime/stb_image.h','src/runtime/stb_truetype.h'))
def tree(pin):
 for item in git('ls-tree','-r','-z',pin).split(b'\0'):
  if not item:continue
  meta,p=item.split(b'\t',1);mode,typ,oid=meta.decode().split();p=p.decode()
  if typ=='blob' and owned(p):yield p,oid
versions=collections.defaultdict(list)
for pin in pins:
 for p,oid in tree(pin):
  if p in targets:versions[p].append((pin,oid))
current=dict(tree(rev));old_oids={oid for rows in versions.values() for _,oid in rows};by_oid=collections.defaultdict(list)
for p,oid in current.items():
 if oid in old_oids:by_oid[oid].append(p)
recover=[];candidates=[]
for p,n in sorted(targets.items()):
 oldrows=versions[p];matches={q for _,oid in oldrows for q in by_oid[oid] if q!=p}
 if p in current:state='now_present_exact_path'
 elif len(matches)==1:state='unique_same_blob_candidate'
 elif len(matches)>1:state='ambiguous_same_blob_candidates'
 elif oldrows:state='historical_path_no_identical_blob'
 else:state='no_prior_snapshot_path'
 recover.append((p,n,'present' if p in current else 'absent',current.get(p,''),len(oldrows),len({v for _,v in oldrows}),len(matches),state))
 for pin,oid in oldrows:
  for match in sorted(by_oid[oid]):
   if match!=p:candidates.append((p,pin,oid,match))
# Exact relative Markdown targets from the stored historical input blobs.
# Literal syntax only: no anchors, URLs, reference-style links or fuzzy names.
link=re.compile(r'(?<!\!)\[[^\]\n]*\]\((<[^>\n]+>|[^)\s\n]+)(?:\s+"[^"\n]*")?\)')
allowed=('doc/01_research/','doc/02_requirements/','doc/03_plan/','doc/04_architecture/','doc/05_design/','doc/06_spec/','doc/07_guide/','doc/08_tracking/','src/','test/')
proc=subprocess.Popen(['git','-C',str(root),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
relative=[]
for r in inv:
 source=r[0];oid=r[5]
 proc.stdin.write((oid+'\n').encode());proc.stdin.flush()
 header=proc.stdout.readline().decode().strip().split();assert len(header)==3 and header[1]=='blob'
 raw=proc.stdout.read(int(header[2]));assert proc.stdout.read(1)==b'\n'
 found={}
 for n,line in enumerate(raw.decode('utf-8',errors='replace').splitlines(),1):
  for m in link.finditer(line):
   target=m[1].strip('<>')
   if target.startswith(('#','/')) or re.match(r'^[A-Za-z][A-Za-z0-9+.-]*:',target):continue
   part=urllib.parse.unquote(target.split('#',1)[0])
   if not part or '?' in part:continue
   resolved=posixpath.normpath(posixpath.join(posixpath.dirname(source),part))
   if not resolved.startswith(allowed) or not resolved.endswith(('.md','.sdn','.spl')) or not owned(resolved):continue
   first,count=found.get(resolved,(n,0));found[resolved]=(first,count+1)
 for target,(first,count) in found.items():relative.append((source,target,first,count,'present' if target in current else 'absent',current.get(target,'')))
proc.stdin.close();assert proc.wait()==0
canonical=collections.defaultdict(set)
for r in old['tracking_links']:canonical[r[1]].add(tuple(r[2:]))
joins=[]
for r in relative:
 for j in canonical[r[1]]:joins.append((r[0],r[1],*j))
prior_mapped={r[0] for r in old['tracking_links']}|{r[0] for r in inv if r[8] not in ('','none','unknown','-','unmapped')}
assert len(prior_mapped)==377
new_paths={r[0] for r in joins}-prior_mapped
def q(x):return str(x) if isinstance(x,int) else json.dumps(x,ensure_ascii=False)
with out.open('w') as f:
 f.write('schema: "simple.completion.trace-recovery/v1"\nsource_reference_revision: '+q(prior)+'\nrecovery_revision: '+q(rev)+'\n')
 f.write('generator_sha256: '+q(hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest())+'\n')
 f.write('scope: "Exact historical snapshot path/blob recovery and literal relative Markdown references; no accepted rename, current execution, or semantic ownership inferred"\n')
 def table(name,header,rows):
  f.write(name+' |'+', '.join(header)+'|\n')
  for row in rows:f.write('    '+', '.join(map(q,row))+'\n')
 table('historical_pins',['revision'],[(p,) for p in pins])
 table('target_recovery',['target_path','absent_reference_pairs','current_state','current_blob','historical_snapshot_count','historical_blob_count','same_blob_candidate_count','disposition'],recover)
 table('historical_exact_candidates',['old_target','historical_revision','blob','current_path'],sorted(candidates))
 table('relative_links',['source_path','target_path','first_line','occurrences','current_state','current_blob'],sorted(relative))
 table('prior_canonical_joins',['source_path','target_path','record_kind','record_id','record_status','record_path','match_field'],sorted(joins))
 table('new_navigation_paths',['source_path'],[(p,) for p in sorted(new_paths)])
print('targets',len(recover),'states',dict(collections.Counter(r[-1] for r in recover)),'candidates',len(candidates),'relative',len(relative),'relative present',sum(r[4]=='present' for r in relative),'prior canonical joins',len(joins),'new paths',len(new_paths))
```
