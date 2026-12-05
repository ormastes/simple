import sys
from array import array
if len(sys.argv) != 3: sys.exit(2)
try: n,q=map(int,sys.argv[1:])
except ValueError: sys.exit(2)
if not all(0<=v<=1000000 for v in (n,q)) or sys.argv[1:]!=[str(n),str(q)]: sys.exit(2)
cap=1
while cap<=2*n: cap*=2
if array('i').itemsize!=4: sys.exit(1)
keys=array('i',[-1])*cap; vals=array('i',[0])*cap
def slot(k):
 i=k*65599%cap
 while keys[i]!=-1 and keys[i]!=k: i=(i+1)%cap
 return i
for i in range(n):
 j=slot(i*4);keys[j]=i*4;vals[j]=i*3+7
for i in range(0,n,3): vals[slot(i*4)]=i*5+11
hits=misses=digest=final=0
for i in range(q):
 k=(i*17%n)*4 if n else 0
 if i%3==0:k+=1
 j=slot(k);v=-1
 if keys[j]==k: hits+=1;v=vals[j]
 else: misses+=1
 digest=(digest*131+v+1)%1000000007
for i in range(n): final=(final*131+vals[slot(i*4)]+1)%1000000007
sys.stdout.buffer.write(f'map_i32={hits},{misses},{digest},{final}\n'.encode('ascii'))
