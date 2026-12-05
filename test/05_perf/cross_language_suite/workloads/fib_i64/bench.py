import sys
if len(sys.argv)!=2 or not sys.argv[1].isascii() or not sys.argv[1].isdigit() or len(sys.argv[1])>2:
    sys.exit(2)
n=int(sys.argv[1])
if n>32 or str(n)!=sys.argv[1]:
    sys.exit(2)
def fib(n):
    if n<2:return n
    return fib(n-1)+fib(n-2)
sys.stdout.buffer.write(f"fib_i64={fib(n)}\n".encode("ascii"))
