import pathlib,tempfile,subprocess,shutil,hashlib,json,time,os,csv
r=pathlib.Path(__file__).resolve().parent/'normal-application'; rows=json.loads((r/'controls.json').read_text());ids=json.loads((r/'artifacts.json').read_text());lanes=['simple','c','rust']
assert len(rows)==48 and all(x['ok'] for x in rows)
with tempfile.TemporaryDirectory(dir='/dev/shm') as d:
 d=pathlib.Path(d)
 for l in lanes:
  p=d/l;shutil.copyfile(r/(l+'.elf'),p);p.chmod(0o500);assert hashlib.sha256(p.read_bytes()).hexdigest()==ids[l]['sha256']
 env={'PATH':'/usr/bin:/bin','HOME':str(d),'LC_ALL':'C'};cpu=min(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpu})
 with (r/'timing.tsv').open('x') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['count','round','lane','wall_ns','cpu','stdout_hex','exit'])
  for count in (73,8192,1000000):
   args=[str(count)]; want=next(x['expected'] for x in rows if x['args']==args)
   for i in range(10):
    for l in lanes[i%3:]+lanes[:i%3]:
     start=time.monotonic_ns();p=subprocess.run([d/l,*args],capture_output=True,env=env,cwd=d,timeout=10);elapsed=time.monotonic_ns()-start
     assert p.returncode==0 and p.stdout.hex()==want and p.stderr==b'';w.writerow([count,i,l,elapsed,cpu,p.stdout.hex(),p.returncode])
