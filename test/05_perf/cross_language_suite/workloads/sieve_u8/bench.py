import sys
if len(sys.argv)!=2 or not sys.argv[1].isascii() or not sys.argv[1].isdigit() or len(sys.argv[1])>8:
    sys.exit(2)
n=int(sys.argv[1])
if n>10_000_000 or str(n)!=sys.argv[1]:
    sys.exit(2)
flags=bytearray([1])*(n+1)
flags[0]=0
if n>=1:
    flags[1]=0
p=2
while p*p<=n:
    if flags[p]==1:
        for m in range(p*p,n+1,p):
            flags[m]=0
    p+=1
count=last=digest=0
for i,flag in enumerate(flags):
    digest=(digest*131+flag)%1_000_000_007
    if flag==1:
        count+=1
        last=i
sys.stdout.buffer.write(f"sieve_u8={count},{last},{digest}\n".encode("ascii"))
