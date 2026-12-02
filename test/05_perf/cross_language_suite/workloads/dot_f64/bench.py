import sys
from array import array
if len(sys.argv)!=2 or not sys.argv[1].isascii() or not sys.argv[1].isdigit() or len(sys.argv[1])>6:
    sys.exit(2)
n=int(sys.argv[1])
if n>524288 or str(n)!=sys.argv[1]:
    sys.exit(2)
left=array("d",((i%31-15)/8.0 for i in range(n)))
right=array("d",((i*7%29-14)/16.0 for i in range(n)))
if left.itemsize!=8:
    sys.exit(1)
total=0.0
for i in range(n):
    total=total+left[i]*right[i]
sys.stdout.buffer.write(f"dot_f64_x128={int(total*128.0)}\n".encode("ascii"))
