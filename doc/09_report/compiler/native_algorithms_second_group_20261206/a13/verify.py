from pathlib import Path
import subprocess as s,os,shutil,tempfile,json,time,sys,statistics
d=Path(__file__).parent;o=d/'normal-application';r=d/'reference';rust='/home/dev/.rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc'
def want(n):return ('dot_f64_x128=%d\n'%sum((i%31-15)*(i*7%29-14) for i in range(n))).encode()
def run(args,**kw):return s.run(args,check=True,timeout=45,**kw)
def main():
 with tempfile.TemporaryDirectory(dir='/dev/shm') as tmp:
  t=Path(tmp);env=dict(os.environ,TMPDIR=tmp)
  if sys.argv[1]=='check':
   cap=next(o.glob('capture-*'));obj=next(p for p in cap.glob('*-aot-*.o') if ' T app.compiler_perf.matched_dot_f64.matched_dot_f64_input' in s.check_output(['nm','-g',p],text=True))
   cflags=['clang','-O3','-ffp-contract=off','-fno-fast-math'];rf=[rust,'--edition=2021','-C','opt-level=3','-C','panic=abort']
   run([*cflags,r/'bench.c','-o',o/'c.elf'],env=env);run([*rf,r/'bench.rs','-o',o/'rust.elf'],env=env)
   run([*rf,'--crate-type=staticlib',r/'rust_task.rs','-o',t/'rust.a'],env=env)
   run([*cflags,'-ffunction-sections','-fdata-sections','-Wl,--gc-sections',r/'timing.c',r/'c_task.c',obj,t/'rust.a',*sorted(cap.glob('*-runtime*.o')),'-lm','-ldl','-pthread','-o',o/'kernel.elf'],env=env)
   rows=[]
   for args,out,rc in [([str(n)],want(n),0) for n in (0,1,2,17,257,4096,65536,524288)]+[(args,b'',2) for args in ([],['-1'],['01'],['524289'],['1','2'])]:
    for lane in ['simple','c','rust']:
     z=s.run([o/(lane+'.elf'),*args],capture_output=True,timeout=10);rows.append([args,lane,z.returncode,z.stdout.hex(),z.stderr.hex()]);(o/'correctness.json').write_text(json.dumps(rows));assert (z.returncode,z.stdout,z.stderr)==(rc,out,b''),(lane,args,z)
   for n in (0,1,17,257,4096,65536):
    run([o/'kernel.elf',str(n),'0','0'])
   (o/'bits.txt').write_text('Six lengths, full generated input bits, output bits, strict FP controls, source object '+obj.name);return
  lanes=['simple','c','rust'];cpu=49 if 49 in os.sched_getaffinity(0) else min(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpu})
  for lane in [*lanes,'kernel']:shutil.copyfile(o/(lane+'.elf'),t/lane);(t/lane).chmod(0o500)
  with (o/'timings.tsv').open('x') as f:
   for n in (4096,65536,524288):
    oracle=want(n)
    for rep in range(-1,7):
     off=(rep+1)%3
     for lane in lanes[off:]+lanes[:off]:
      start=time.monotonic_ns();z=run([t/lane,str(n)],capture_output=True);ns=time.monotonic_ns()-start;assert (z.stdout,z.stderr)==(oracle,b'')
      if rep>=0:print('task',n,rep,lane,ns,sep='\t',file=f)
    lines=run([t/'kernel',str(n),'7','0'],capture_output=True,text=True).stdout.splitlines();assert len(lines)==21
    for row in lines:
     size,phase,rep,l,ns=map(int,row.split());print('kernel',size,rep,lanes[l],ns,sep='\t',file=f)
   f.flush()
if __name__=='__main__':main()
