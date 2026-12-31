# prof.py <symbols: nm sorted> <binary path> <out> -- command...   samples every thread that runs, about 25 times a second
# Per sample: the function at the instruction pointer, and the functions whose return addresses are on the stack (stale ones can be among them).
import ctypes,os,sys,time,struct,bisect,subprocess,collections,json
syms,binp,out=sys.argv[1:4]; cmd=sys.argv[5:]
A=[];N=[]
for l in open(syms):
    a,_,n=l.split(); a=int(a,16)
    if not A or A[-1]!=a: A.append(a); N.append(n)
lo,hi=A[0],A[-1]+4096
libc=ctypes.CDLL(None,use_errno=True); libc.ptrace.argtypes=[ctypes.c_long,ctypes.c_long,ctypes.c_void_p,ctypes.c_void_p]; libc.ptrace.restype=ctypes.c_long
SEIZE,INTR,CONT,GETREGS=0x4206,0x4207,7,12
fb=open(binp,'rb').read()
# the binary is not position independent: file offset of an address through the program headers
ph=[]; off=struct.unpack_from('<Q',fb,32)[0]; es,n=struct.unpack_from('<HH',fb,54)
for i in range(n):
    t,fl,o,va,_,fs,ms,al=struct.unpack_from('<IIQQQQQQ',fb,off+i*es)
    if t==1: ph.append((va,va+fs,o,fl))
def is_ret(v):
    for va,e,o,fl in ph:
        if va+7<=v<e and fl&1:
            p=fb[v-va+o-7:v-va+o]
            return p[2]==0xE8 or (p[5]==0xFF and p[6]&0x38==0x10) or (p[4]==0xFF and p[5]&0x38==0x10) or (p[4]==0x41 and p[5]==0xFF) or (p[3]==0x41 and p[4]==0xFF) or (p[1]==0xFF and p[2]&0x38==0x10)
    return False
ret={}
def fn(v): return N[bisect.bisect_right(A,v)-1]
leaf=collections.Counter(); incl=collections.Counter(); caller=collections.Counter(); phase=collections.Counter(); total=0; seized={}
real=os.path.realpath(binp); t0=time.time(); p=subprocess.Popen(cmd); regs=(ctypes.c_ulonglong*27)()
def tids():
    r=[]
    for d in os.listdir('/proc'):
        if d.isdigit():
            try:
                if os.readlink(f'/proc/{d}/exe')!=real: continue
                for t in os.listdir(f'/proc/{d}/task'):
                    if open(f'/proc/{d}/task/{t}/stat').read().rsplit(')',1)[1].split()[0]=='R': r.append((int(d),int(t)))
            except OSError: pass
    return r
def go(t,st): libc.ptrace(CONT,t,None,ctypes.c_void_p(os.WSTOPSIG(st) if (st>>16)==0 else 0))
def dump():
    json.dump(dict(total=total,seconds=time.time()-t0,leaf=leaf.most_common(400),incl=incl.most_common(1500),caller=caller.most_common(1500)),open(out,'w'))
last=t0; rc=None
while True:
    while rc is None: # signals on their way to the program, and its end
        try: w,st=os.waitpid(-1,0x40000001)
        except ChildProcessError: rc=1; break
        if w==0: break
        if os.WIFSTOPPED(st): go(w,st)
        else:
            seized.pop(w,None)
            if w==p.pid: rc=os.waitstatus_to_exitcode(st)
    if rc is not None: break
    for pid,t in tids():
        if t not in seized:
            if libc.ptrace(SEIZE,t,None,None)!=0: continue
            try: seized[t]=os.open(f'/proc/{pid}/mem',os.O_RDONLY)
            except OSError: continue
        if libc.ptrace(INTR,t,None,None)!=0: seized.pop(t,None); continue
        try: _,st=os.waitpid(t,0x40000000)
        except OSError: seized.pop(t,None); continue
        if not os.WIFSTOPPED(st):
            seized.pop(t,None)
            if t==p.pid: rc=os.waitstatus_to_exitcode(st)
            continue
        if libc.ptrace(GETREGS,t,None,ctypes.byref(regs))==0:
            ip,sp=regs[16],regs[19]
            try: s=os.pread(seized[t],49152,sp)
            except OSError: s=b''
            total+=1; chain=[]
            if lo<=ip<hi: chain.append(fn(ip))
            else: chain.append('[libc]')
            for v in struct.unpack(f'<{len(s)//8}Q',s[:len(s)//8*8]):
                if lo<=v<hi:
                    r=ret.get(v)
                    if r is None: r=ret[v]=is_ret(v)
                    if r: chain.append(fn(v))
            leaf[chain[0]]+=1
            for x in set(chain): incl[x]+=1
            # the first compiled Simple function above a runtime function: who asked for it
            simple=[x for x in chain if x.startswith('compiler__') or '_dot_' in x]
            if simple: caller[(chain[0] if not chain[0].startswith('compiler__') else 'self')+' <- '+simple[0]]+=1
        go(t,st)
    if time.time()-last>60: last=time.time(); dump()
    time.sleep(0.035)
dump(); print('prof: samples',total,'seconds',int(time.time()-t0),'rc',rc); p.returncode=rc; sys.exit(rc if rc>=0 else 1)
