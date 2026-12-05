import sys
from array import array

def parse(data):
    if len(data)>16777216: return None
    p=0
    def ws():
        nonlocal p
        while p<len(data) and data[p] in (32,9,10,13): p+=1
    def token(t):
        nonlocal p
        saved=p; ws()
        if not data.startswith(t,p): p=saved; return False
        p+=len(t); return True
    def number():
        nonlocal p
        ws(); start=p; v=0
        while p<len(data) and 48<=data[p]<=57:
            if p>start and data[start]==48: return None
            v=v*10+data[p]-48
            if v>2147483647: return None
            p+=1
        return v if p>start else None
    if not token(b'['): return None
    if array('q').itemsize!=8: return None
    rows=array('q',[0])
    if token(b']'):
        ws(); return rows if p==len(data) else None
    while True:
        if rows[0]>=100000 or not token(b'{') or not token(b'"id"') or not token(b':'): return None
        ident=number()
        if ident is None or not token(b',') or not token(b'"name"') or not token(b':') or not token(b'"'): return None
        head=len(rows); rows.extend((ident,0,0,0)); n=0
        while p<len(data) and data[p]!=34:
            b=data[p]
            if not (97<=b<=122 or 48<=b<=57 or b==95) or n>=1024:return None
            rows.append(b);p+=1;n+=1
        if p>=len(data):return None
        p+=1
        if not token(b',') or not token(b'"val"') or not token(b':'):return None
        v=number()
        if v is None or not token(b',') or not token(b'"ok"') or not token(b':'):return None
        if token(b'true'):flag=1
        elif token(b'false'):flag=0
        else:return None
        if not token(b'}'):return None
        rows[head+1]=v;rows[head+2]=flag;rows[head+3]=n;rows[0]+=1
        if token(b']'):
            ws();return rows if p==len(data) else None
        if not token(b','):return None

def payload(n):
    data=bytearray(b'[')
    for i in range(n):
        if i:data.append(44)
        flag='true' if i%2==0 else 'false'
        data.extend(f'{{"id":{i},"name":"item_{i}","val":{(i*37+13)%1000},"ok":{flag}}}'.encode('ascii'))
    data.append(93);return data

args=sys.argv[1:]
if len(args)==1:
    try:n=int(args[0])
    except ValueError:sys.exit(2)
    if not 0<=n<=100000 or str(n)!=args[0]:sys.exit(2)
    data=payload(n)
elif len(args)==2 and args[0]=='--json':
    try:data=args[1].encode('utf-8')
    except UnicodeEncodeError:sys.exit(2)
else:sys.exit(2)
rows=parse(data)
if rows is None:sys.exit(2)
if len(args)==2:
    sys.stdout.buffer.write(("json_values="+",".join(map(str,rows))+"\n").encode("ascii"))
    sys.exit(0)
d=0
for v in rows:d=(d*131+v+1)%1000000007
sys.stdout.buffer.write(f'json_records={rows[0]},{len(rows)},{d}\n'.encode('ascii'))
