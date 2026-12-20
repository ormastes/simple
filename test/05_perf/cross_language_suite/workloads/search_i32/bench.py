import sys
from array import array
if len(sys.argv)!=4 or any(not s.isascii() or not s.isdigit() or len(s)>7 for s in sys.argv[1:]):
    sys.exit(2)
n,q,mode=map(int,sys.argv[1:])
if n>1000000 or q>1000000 or mode>1 or (mode==0 and n*q>100000000) or list(map(str,(n,q,mode)))!=sys.argv[1:]:
    sys.exit(2)
keys=array("i", (2*i for i in range(n)))
if keys.itemsize!=4:
    sys.exit(1)
hits=digest=slot=0
for i in range(q):
    target=2*slot+i%2
    lo,hi=0,n
    if mode:
        while lo<hi:
            mid=lo+(hi-lo)//2
            if keys[mid]<target:lo=mid+1
            else:hi=mid
    else:
        while lo<n and keys[lo]!=target:lo+=1
    hit=lo<n and keys[lo]==target
    hits+=hit
    digest=(digest*131+(lo+1 if hit else 0))%1000000007
    if n:slot=(slot+48271)%n
sys.stdout.buffer.write(f"search_i32={hits},{digest}\n".encode("ascii"))
