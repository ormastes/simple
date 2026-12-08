# C3 host-only symbol audit replay

This is retained verification-producer source, not a shipped tool or SDK
dependency. Use the two separate scripts below with the raw products and
frozen inputs described in the
[C3 census](../../03_plan/release/1.0.0/completion_c3_stage2_linked_symbols_2026-12-09.md).
The paths are the actual local evidence paths; when reproducing elsewhere,
change the three path roots without changing the input digests. Run the first
script then the second. The first writes a base table and the second writes
the final table separately, so neither appends to a preexisting final table.

Executed fresh replay: both commands exited 0; byte comparison against
committed SDN exited 0. Final SHA-256:
`3e8b65649d9f4efe8f72b036716c29a05fc87e62fefc1b340cc9d31494766eba`.
The separate Astra read-only replay used GNU readelf/ar and matched all
290 comparison rows, including byte digests and counts.

## Step 1 — symbol and registry rows

```python
from pathlib import Path
import csv, collections, hashlib, json, re, subprocess
out=Path('/home/yoon/dev/simple-completion-c3-stage2-symbol-map')
repo=Path('/home/yoon/dev/simple-completion-worker-land-20261209')
rev='d6e1edd777d2dba6f9c88d1170b7b8fcaa72ab3e'
def git(*a):
    return subprocess.check_output(['git','-C',str(repo),*a])
def sha(path):
    with open(path,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def textsha(b): return hashlib.sha256(b).hexdigest()
def row(*a): return '    '+', '.join(str(x) if isinstance(x,int) else json.dumps(x,ensure_ascii=False) for x in a)
def nmline(s):
    parts=s.split()
    if len(parts)<3: return None
    return (parts[0],parts[1],parts[2],parts[3] if len(parts)>3 else '')
reg_data=git('show',rev+':config/api/api_registry.sdn')
reg={}
for line in reg_data.decode().splitlines():
    if line.startswith('api_symbols |'): active=True; continue
    if not locals().get('active',False) or not line.startswith('    rt,'): continue
    p=next(csv.reader([line.strip()],skipinitialspace=True))
    assert len(p)==10,p
    assert p[2] not in reg,p[2]
    reg[p[2]]=p[1:2]+p[3:6]
entries=[r for l in (out/'defined-symbols.nm').read_text().splitlines() if (r:=nmline(l))]
code=[r for r in entries if r[1] in 'TtWw']
rt=[r for r in entries if r[0].startswith('rt_')]
rtcode=[r for r in code if r[0].startswith('rt_')]
gnu=(out/'rt-origins.txt').read_text().splitlines()
llvm=(out/'rt-origins-llvm.txt').read_text().splitlines()
allgnu=(out/'code-origins.txt').read_text().splitlines()
assert len(gnu)==len(llvm)==len(rtcode) and len(allgnu)==len(code)
allhints={r:h for r,h in zip(code,allgnu)}
rthints={r:(g,allhints[r],v) for r,g,v in zip(rtcode,gnu,llvm)}
paths=[p for p in git('ls-tree','-r','--name-only',rev,'src/runtime').decode().splitlines() if p.endswith('.c') and not p.startswith('src/runtime/vendor/') and '/test/' not in p and '/tests/' not in p]
bybase=collections.defaultdict(list)
for p in paths: bybase[Path(p).stem].append(p)
archive_candidates=collections.defaultdict(list)
with (out/'archive-defined.nm').open() as f:
    for l in f:
        m=re.match(r'^.*\[([^\]]+)\]: (.+)$',l)
        if not m: continue
        name=m[1]
        base=re.sub(r'^[0-9a-f]+-','',name.removesuffix('.o'))
        files=bybase.get(base,[])
        if len(files)!=1: continue
        r=nmline(m[2])
        if r and r[1] in ('T','W'):
            archive_candidates[r[0]].append((name,files[0],r[1],r[3]))
candidate_rows=[]
for r in code:
    if r[1] not in ('T','W'): continue
    for member,path,kind,size in archive_candidates.get(r[0],[]):
        matched=bool(size and r[3] and int(size,16)==int(r[3],16))
        candidate_rows.append((r[0],r[1],r[2],r[3],member,path,kind,size,'equal' if matched else 'different_or_unknown'))
candidates_by_name=collections.Counter(r[0] for r in candidate_rows)
cnt=collections.Counter()
for r in rt:
    if r[0] in reg: cnt['registered']+=1
    else: cnt['unregistered']+=1
    if r[1] in 'TtWw': cnt['code']+=1
    else: cnt['noncode']+=1
    if r[0] in candidates_by_name: cnt['archive_name_candidate']+=1
for r,(g,a,v) in rthints.items():
    if not g.startswith('??'): cnt['gnu_rt_named']+=1
    if not a.startswith('??'): cnt['gnu_all_named']+=1
    if g==a: cnt['gnu_agree']+=1
    if not v.startswith('??'): cnt['llvm_named']+=1
    if g==a and not g.startswith('??'): cnt['gnu_agree_named']+=1
cnt['unique_rt']=len({r[0] for r in rt})
cnt['unique_rt_registered']=len({r[0] for r in rt if r[0] in reg})
cnt['code_total']=len(code);cnt['defined_total']=len(entries)
cnt['registry_total']=len(reg);cnt['owned_runtime_c_files']=len(paths)
cnt['candidate_rows']=len(candidate_rows)
cnt['candidate_nonrt_rows']=sum(not r[0].startswith('rt_') for r in candidate_rows)
cnt['candidate_size_equal_rows']=sum(r[-1]=='equal' for r in candidate_rows)
cnt['candidate_nonrt_size_equal_rows']=sum(not r[0].startswith('rt_') and r[-1]=='equal' for r in candidate_rows)
cnt['candidate_source_paths']=len({r[5] for r in candidate_rows})
head=[
'# C3 stage2 linked-symbol / registry / runtime archive candidate census',
'# Source-of-truth is the actual ELF and exact pinned registry.',
'# Archive candidates are NOT linked C origin claims; no per-object link map exists.',
'# GNU file hints agree for the two scans but LLVM resolves no rt source line; no origin admission.',
'frozen_source = '+json.dumps(rev),
'binary_sha256 = '+json.dumps((out/'binary.sha256').read_text().split()[0]),
'runtime_capsule_archive_sha256 = '+json.dumps((out/'archive.sha256').read_text().split()[0]),
'registry_sha256 = '+json.dumps(textsha(reg_data)),
]
for fname in ['defined-symbols.nm','rt-addresses.txt','rt-origins.txt','rt-origins-llvm.txt','code-addresses.txt','code-origins.txt','archive-defined.nm','archive-nm.err']:
    head.append(fname.replace('-','_').replace('.','_')+'_sha256 = '+json.dumps(sha(out/fname)))
head += [k+' = '+str(v) for k,v in sorted(cnt.items())]
head+=['','linked_rt |symbol, elf_kind, address_hex, size_hex, historical_group, historical_lane, historical_backing, historical_class, runtime_archive_candidate_rows, gnu_rt_hint, gnu_all_hint, llvm_rt_hint|']
for r in sorted(rt):
    g,a,v=rthints.get(r,('not_code','not_code','not_code'))
    head.append(row(*r,*reg.get(r[0],['unregistered']*4),candidates_by_name[r[0]],g,a,v))
head+=['','runtime_archive_candidates |symbol, elf_kind, address_hex, elf_size_hex, archive_member, basename_source_candidate, archive_kind, archive_size_hex, size_comparison|']
head += [row(*r) for r in sorted(candidate_rows)]
head+=['','owned_runtime_c |path, blob_oid|']
for p in sorted(paths):
    head.append(row(p,git('rev-parse',rev+':'+p).decode().strip()))
(out/'completion_c3_stage2_linked_symbols_base.sdn').write_text('\n'.join(head)+'\n')
print(dict(sorted(cnt.items())))
print('sdn sha256',sha(out/'completion_c3_stage2_linked_symbols_base.sdn'))
```

## Step 2 — byte comparison with bounded relocation masks

```python
from pathlib import Path
import re, csv, hashlib, json, struct, mmap, subprocess, collections
out=Path('/home/yoon/dev/simple-completion-c3-stage2-symbol-map')
binary=Path('/home/yoon/dev/simple-completion-m0-build-attempt6/stage2/x86_64-unknown-linux-gnu/simple')
archive=Path('/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-runtime-authority/libsimple_native_all.a')
base_sdn=out/'completion_c3_stage2_linked_symbols_base.sdn'
sdn=out/'completion_c3_stage2_linked_symbols_2026-12-09.sdn'
def h(b):return hashlib.sha256(b).hexdigest()
def sdnrow(*a): return '    '+', '.join(str(x) if isinstance(x,int) else json.dumps(x) for x in a)
class Elf:
    def __init__(self,b):
        self.b=b
        assert b[:6]==b'\x7fELF\x02\x01' and struct.unpack_from('<H',b,18)[0]==62
        off=struct.unpack_from('<Q',b,40)[0]
        size,num=struct.unpack_from('<HH',b,58)
        assert size==64 and num
        self.sections=[struct.unpack_from('<IIQQQQIIQQ',b,off+i*size) for i in range(num)]
        self.symbols=collections.defaultdict(list)
        for sec in self.sections:
            if sec[1]!=2:continue
            st=self.sections[sec[6]]
            strings=b[st[4]:st[4]+st[5]]
            for p in range(sec[4],sec[4]+sec[5],sec[9]):
                n,info,other,shndx,val,sz=struct.unpack_from('<IBBHQQ',b,p)
                if not n or not shndx or shndx>=len(self.sections) or not sz:continue
                end=strings.index(b'\0',n)
                name=strings[n:end].decode('utf8','replace')
                self.symbols[name].append((shndx,val,sz,info))
    def code(self,sym):
        shndx,val,sz,_=sym
        sec=self.sections[shndx]
        assert (sec[2]&4) and val>=sec[3] and val+sz<=sec[3]+sec[5]
        start=sec[4]+val-sec[3]
        return bytes(self.b[start:start+sz])
    def relocations(self,sym):
        shndx,val,sz,_=sym
        # Known-width x86-64 relocations only. The full instruction is never
        # ignored, just the encoded relocation field. Unknown/wider relocation
        # stays unqualified rather than guessing or masking an entire function.
        widths={1:8,2:4,3:4,4:4,8:8,9:4,10:4,11:4,12:2,13:2,14:1,15:1,16:8,17:8,18:8,19:4,20:4,21:4,22:4,23:4,24:8,25:8,26:4,27:8,28:8,29:8,30:8,31:8,32:4,33:8,34:4,35:0,36:16,37:8,38:8,41:4,42:4}
        result=[]
        for sec in self.sections:
            if sec[1] not in (4,9) or sec[7]!=shndx:continue
            for p in range(sec[4],sec[4]+sec[5],sec[9]):
                at,info=struct.unpack_from('<QQ',self.b,p)
                kind=info & 0xffffffff
                if at<val or at>=val+sz: continue
                if kind not in widths:return None
                w=widths[kind]
                if at+w>val+sz:return None
                result.append((at-val,w,kind))
        return result
members=collections.Counter(subprocess.check_output(['ar','t',str(archive)]).decode().splitlines())
rows=[]
within=False
for ln in base_sdn.read_text().splitlines():
    if ln.startswith('runtime_archive_candidates |'):within=True;continue
    if ln.startswith('owned_runtime_c |'):break
    if within and ln.startswith('    '):rows.append(next(csv.reader([ln.strip()],skipinitialspace=True)))
assert len(rows)==290
cache={}
stats=collections.Counter()
data=[]
with binary.open('rb') as f:
    exe=Elf(mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ))
    for name,ekind,addr,esize,member,path,akind,asize,sizecmp in rows:
        status='not_compared_size_or_identity'
        size=int(esize,16) if esize else 0
        mask_count=0; compared=0; different=0; reloc_count=0
        eh=oh=masked_e=masked_o=''
        if sizecmp=='equal' and size>0 and members[member]==1:
            if member not in cache:
                cache[member]=Elf(subprocess.check_output(['ar','p',str(archive),member]))
            obj=cache[member]
            es=[s for s in exe.symbols.get(name,[]) if s[1]==int(addr,16) and s[2]==size]
            os=[s for s in obj.symbols.get(name,[]) if s[2]==size]
            if len(es)==1 and len(os)==1:
                try:
                    eb=exe.code(es[0]);ob=obj.code(os[0])
                    eh=h(eb);oh=h(ob)
                    rel=obj.relocations(os[0])
                    if rel is not None:
                        reloc_count=len(rel)
                        mask=set()
                        for pos,width,kind in rel:
                            mask.update(range(pos,pos+width))
                        mask_count=len(mask)
                        compared=size-mask_count
                        different=sum(eb[i]!=ob[i] for i in range(size) if i not in mask)
                        masked_e=h(bytes(eb[i] for i in range(size) if i not in mask))
                        masked_o=h(bytes(ob[i] for i in range(size) if i not in mask))
                        if compared==0:status='no_unrelocated_bytes'
                        elif eb==ob:status='exact_bytes'
                        elif different==0:status='equal_outside_relocations'
                        else:status='different_outside_relocations'
                    else:status='unknown_relocation_width'
                except AssertionError:
                    status='not_code_section'
        stats[status]+=1
        if not name.startswith('rt_'):stats['nonrt_'+status]+=1
        data.append(sdnrow(name,addr,member,path,status,size,reloc_count,mask_count,compared,different,eh,oh,masked_e,masked_o))
prefix=base_sdn.read_text()
metrics='\n'.join('byte_'+k+' = '+str(v) for k,v in sorted(stats.items()))+'\n\n'
at=prefix.index('linked_rt |')
prefix=prefix[:at]+metrics+prefix[at:]
header='\n# Byte comparison joins actual ELF symbol extents to unique archive members.\n# Only known x86-64 relocation fields are excluded; this is byte equality outside relocation fields, not semantic equivalence or a link map.\n'
header+='\narchive_code_comparison |symbol, address_hex, archive_member, basename_source_candidate, equality, size_bytes, relocation_count, masked_bytes, compared_bytes, differing_unmasked_bytes, elf_bytes_sha256, object_bytes_sha256, elf_unmasked_sha256, object_unmasked_sha256|\n'
sdn.write_text(prefix+header+'\n'.join(data)+'\n')
print(dict(stats))
print('sdn sha256',h(sdn.read_bytes()))
```
