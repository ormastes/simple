import sys
if len(sys.argv)!=2 or not sys.argv[1].isascii() or not sys.argv[1].isdecimal() or len(sys.argv[1])>3:
    sys.exit(2)
n=int(sys.argv[1])
if n>512 or str(n)!=sys.argv[1]: sys.exit(2)
from array import array
a=array('d',[0.0])*(n*n); b=array('d',[0.0])*(n*n); c=array('d',[0.0])*(n*n)
for i in range(n):
    for j in range(n):
        a[i*n+j]=((i*5+j*3)%17-8)*0.125
        b[i*n+j]=((i*7+j*11)%19-9)*0.125
for ii in range(0,n,16):
    for kk in range(0,n,16):
        for jj in range(0,n,16):
            for i in range(ii,min(n,ii+16)):
                for k in range(kk,min(n,kk+16)):
                    av=a[i*n+k]
                    for j in range(jj,min(n,jj+16)):
                        c[i*n+j]+=av*b[k*n+j]
h=0
for v in c: h=(h*131+int(v*64)+40000)%1000000007
sys.stdout.buffer.write(f"matmul_f64={h}\n".encode("ascii"))
