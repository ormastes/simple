# S1 frontend source routes and token-wire denominator

Pinned release source: [55ad2d4a1865](https://github.com/ormastes/simple/tree/55ad2d4a1865cd593b10fd18365337b891fa369a).
This supplements the [completion plan](simple_completion_plan_2026-12-08.md)
and the existing S1–S5 edition-source candidate inventory. It does not replace
accepted language decisions with parser implementation details.

## Exact source denominator

The core token constants, lexer enum and forward/reverse mapping bodies agree
at this pin:

| Item | Count | Meaning |
|---|---:|---|
| Core token constant names | 161 | Includes 16 aliases over existing numeric codes |
| Distinct core wire codes | 145 | Each has the matching enum kind and inverse source mapping |
| Additional outline-only enum kinds | 4 | BlockStart, BlockPayload, BlockEnd, KwPri; not core lexer wire constants |
| Enum kinds / forward / reverse cases | 149 / 149 / 149 | Exact name and numeric-value equality; no duplicate mapping rows |

The contextual alias TOK_KW_IMPLEMENTS shares the identifier code. CharLit
has an explicit feature-gating comment. Neither a constant nor an enum name
by itself proves that every language edition/profile emits that token.
The four outline kinds are deliberately excluded from the core-wire denominator.

The [SDN source inventory](completion_s1_frontend_source_routes_2026-12-09.sdn)
also records 31 selected frontend source files (file basenames beginning
parser, lexer or frontend), including 17 files with zero selected route
declarations; 172 distinct lexical parse/lex/tokenize declaration
names, and 1,335 exact literal name/path reference pairs in the selected compiler
tests and language requirements/guides. Of those pairs, 1,333 are tests and
two are documents; 79 route names have at least one literal reference, 93
do not. These are **source navigation candidates**, not requirement coverage:
names can occur in imports, comments, helpers or unrelated scopes, and an
indirect test may exercise a route without naming it. No language-clause
denominator or execution verdict is inferred.

## Conformance and next owner action

Extend the existing wire-code SSpec with exact enum identity and inverse
checks for every one of the 145 core codes and, separately, the four outline
kinds. The standalone native probe checks the same pinned pairs and unknown
fallback without assuming a complete runner. Neither proves lexical emission,
parser semantics or edition/profile compatibility. Run both with the actual
installed SDK and record producer/profile, assertion counts and failures.
A failed or skipped case remains distinct from a linked source.

Use the route rows to review accepted syntax and semantic decisions. For each
actual supported grammar production, assign a stable clause ID, normative
wording, accepted decision, positive/negative cases, nesting/ambiguity
behavior and execution-mode results. The route list contains helpers and
does not claim to enumerate formal grammar productions. Keep unresolved
source-only candidates and profile-gated syntax explicit. S1–S5 release
qualification, generated manuals and installed public exports remain open.

## Reproduce

This one-off offline source audit is documentation, not a shipped SDK
dependency. Save the following fenced code to a temporary file without
changing bytes, then invoke `python3 <generator> <checkout> 55ad2d4a1865cd593b10fd18365337b891fa369a <output.sdn>`.
The companion identifies the generator hash.

```python
import collections, hashlib, json, pathlib, re, subprocess, sys, tempfile
root=pathlib.Path(sys.argv[1]); rev=sys.argv[2]; dest=pathlib.Path(sys.argv[3])
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
def read(p):return git('show',rev+':'+p).decode()
def blob(p):return git('rev-parse',rev+':'+p).decode().strip()
files=[p for p in git('ls-tree','-r','--name-only',rev,'src/compiler/10.frontend').decode().splitlines()
        if re.fullmatch(r'(parser|lexer|frontend)[^/]*\.spl',pathlib.PurePosixPath(p).name)]
route_pat=re.compile(r'^\s*(?:pub\s+)?(?:static\s+)?(?:fn|me)\s+((?:_?parse(?:_|$)|_?lex(?:_|$)|tokenize)\w*)\s*\(')
routes=[]
for p in files:
 for n,line in enumerate(read(p).splitlines(),1):
  m=route_pat.match(line)
  if m:routes.append((p,blob(p),n,m[1],line.strip()))
names=sorted({r[3] for r in routes}); pattern=re.compile(r'(?<![A-Za-z0-9_])(?:'+'|'.join(map(re.escape,names))+r')(?![A-Za-z0-9_])')
roots=['test/01_unit/compiler','test/02_integration/compiler','test/03_system/app/compiler','doc/02_requirements/language','doc/07_guide/language']
with tempfile.NamedTemporaryFile(mode='w') as f:
 f.write('\n'.join(names)+'\n');f.flush()
 result=subprocess.run(['git','-C',str(root),'grep','-l','-z','-w','-F','-f',f.name,rev,'--',*roots],stdout=subprocess.PIPE,check=False)
 assert result.returncode in (0,1)
 matches=result.stdout.decode().split('\0')
refs=[]
for item in matches:
 if not item:continue
 p=item.split(':',1)[1]
 if not p.endswith(('.spl','.md')):continue
 seen={}
 for n,line in enumerate(read(p).splitlines(),1):
  for m in pattern.finditer(line):
   name=m.group();first,count=seen.get(name,(n,0));seen[name]=(first,count+1)
 for name,(first,count) in seen.items():refs.append((name,p,first,count,'test' if p.startswith('test/') else 'document'))
token_path='src/compiler/10.frontend/core/tokens.spl';enum_path='src/compiler/10.frontend/core/lexer_types.spl'
c=collections.defaultdict(list)
for n,v in re.findall(r'^const (TOK_\w+): i64 = (\d+)',read(token_path),re.M):c[int(v)].append(n)
s=read(enum_path)
enum=s.split('enum TokenKind:',1)[1].split('\nfn ',1)[0]
fwd=s.split('fn token_kind_from_code',1)[1].split('\nfn token_kind_code',1)[0]
revmap=s.split('fn token_kind_code',1)[1].split('\nstruct ',1)[0]
e_rows=[(int(v),n) for n,v in re.findall(r'^    (\w+) = (\d+)',enum,re.M)]
f_rows=[(int(v),n) for v,n in re.findall(r'case (\d+): TokenKind\.(\w+)',fwd)]
g_rows=[(int(v),n) for n,v in re.findall(r'case TokenKind\.(\w+): (\d+)',revmap)]
e,f,g=map(dict,(e_rows,f_rows,g_rows))
assert len(e)==len(e_rows) and len(f)==len(f_rows) and len(g)==len(g_rows)
assert len(set(e.values()))==len(e) and e==f==g and c.keys()<=e.keys()
assert {k:e[k] for k in e.keys()-c.keys()}=={240:'BlockStart',241:'BlockPayload',242:'BlockEnd',243:'KwPri'}
def q(x):return str(x) if isinstance(x,int) else json.dumps(x,ensure_ascii=False)
with dest.open('w') as out:
 out.write('schema: "simple.completion.s1-frontend-source-routes/v1"\n')
 out.write('source_revision: '+q(rev)+'\n')
 out.write('generator_sha256: '+q(hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest())+'\n')
 out.write('scope: "Lexical name extraction and exact token-wire source map; not an accepted grammar or executed coverage denominator"\n')
 for key,val in [('selected_source_files',len(files)),('route_declarations',len(routes)),('distinct_route_names',len(names)),('literal_reference_pairs',len(refs)),('wire_constant_names',sum(map(len,c.values()))),('wire_codes',len(c)),('enum_kinds',len(e)),('outline_only_kinds',len(e)-len(c))]:out.write(f'{key}: {val}\n')
 def table(name,header,rows):
  out.write(name+' |'+', '.join(header)+'|\n')
  for row in rows:out.write('    '+', '.join(map(q,row))+'\n')
 table('selected_sources',['path','blob','declaration_count'],[(p,blob(p),sum(r[0]==p for r in routes)) for p in files])
 table('token_sources',['path','blob'],[(token_path,blob(token_path)),(enum_path,blob(enum_path))])
 table('token_map',['code','wire_constant_names','enum_kind','forward_kind','reverse_kind','scope'],[(v,','.join(c.get(v,[])),e[v],f[v],g[v],'core-wire' if v in c else 'outline-only') for v in sorted(e)])
 table('route_declarations_by_source',['path','blob','line','name','declaration_line'],routes)
 table('literal_route_references',['name','path','first_line','occurrences','kind'],sorted(refs))
print('source files',len(files),'routes',len(routes),'references',len(refs),'test pairs',sum(x[-1]=='test' for x in refs),'doc pairs',sum(x[-1]=='document' for x in refs),'linked routes',len({x[0] for x in refs}),'wire',len(c),'enum',len(e),'aliases',sum(map(len,c.values()))-len(c))
```

## Executed standalone native diagnostic

Source fixture and SSpec candidate pin:
`01c7e809051b6507a10b9d3a7ca89334181aee86`. The already admitted
attempt-4 native compiler SHA-256
`5113610940bf2fc94e281a7a19d63059b4997d86a552476ca5795861e82d4e20`
built the standalone probe with exit 0. Binary SHA-256:
`b70dcecd23681f8af297d7e8041cc3caee0a544ae8018666cda1ca36e78fb23d`.
Actual process exit 0 printed
`PASS token_wire_map_native_probe: 145 core wire codes + 4 outline kinds, both directions`.
It checked all 149 pairs in both directions (298 mapping comparisons),
plus denominator and unknown-code fallback. Output SHA-256:
`3d37b1d59d158916018b779f299d174c65b724ac21594940456415bcf1014aaa`.
Build log SHA-256:
`a0a6b6f94ce821bc00fb91fa34adaafb0948e8913eb31f1c15ae536ef3abd5ff`.

This is actual execution of the mapping functions, not a full installed SDK
or test-runner SSpec verdict. The SSpec and probe source are unchanged by
the selected-files inventory correction. Lexer emission, edition semantics,
other execution modes and generated reference coverage remain open.
