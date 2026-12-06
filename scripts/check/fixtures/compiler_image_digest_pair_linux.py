import hashlib, os, stat, tempfile
def snapshot(fd):
    s=os.fstat(fd)
    return (s.st_dev,s.st_ino,s.st_mode,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_nlink)
def bind(path, hook=lambda:None):
    flags=os.O_RDONLY|os.O_NONBLOCK|os.O_CLOEXEC
    with open('/proc/self/exe','rb') as running:
        fd=os.open(path,flags)
        try:
            a,b=snapshot(fd),snapshot(running.fileno())
            if not stat.S_ISREG(a[2]) or not a[1] or a!=b: return None
            hook()
            with open('/proc/self/fd/'+str(fd),'rb') as f:
                h=hashlib.file_digest(f,'sha256').hexdigest()
            if a!=snapshot(fd) or b!=snapshot(running.fileno()): return None
            return a,h
        finally: os.close(fd)
with tempfile.TemporaryDirectory(dir='/dev/shm') as d:
    p=d+'/selected'
    os.symlink('/proc/self/exe',p)
    expected=hashlib.file_digest(open('/proc/self/exe','rb'),'sha256').hexdigest()
    assert bind(p)[1]==expected
    alt=d+'/alternate'
    open(alt,'wb').write(b'alternate')
    def replace(): os.replace(alt,p)
    identity,digest=bind(p,replace)
    replaced=os.stat(p)
    assert digest==expected and identity[:2]!=(replaced.st_dev,replaced.st_ino) and bind(p) is None
    try: bind(d+'/missing')
    except FileNotFoundError: pass
    else: raise AssertionError
    assert bind(d) is None
    print('PASS same image, held descriptor across replacement, alternate, missing, nonregular; image sha256',expected)
