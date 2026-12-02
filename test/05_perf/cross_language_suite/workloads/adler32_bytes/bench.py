import sys
if len(sys.argv)!=3: sys.exit(2)
try: seed,n=map(int,sys.argv[1:])
except ValueError:sys.exit(2)
if not (0<=seed<=255 and 0<=n<=8388608) or sys.argv[1:]!=[str(seed),str(n)]:sys.exit(2)
data=bytearray(n)
for i in range(n):data[i]=(seed+i*17)%256
a,b=1,0
for v in data:a=(a+v)%65521;b=(b+a)%65521
sys.stdout.buffer.write(f'adler32={b*65536+a}\n'.encode('ascii'))
