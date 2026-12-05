import mmap
import os

path = os.environ.get("BENCH_IO_FILE", "/tmp/simple_bench_mmap_fallback.txt")
mmap_chk = 0
read_chk = 0
for _ in range(5):
    with open(path, "rb") as f:
        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mm:
            mmap_chk = (mmap_chk + sum(mm[:])) % 2147483647
    with open(path, "rb") as f:
        data = f.read()
        read_chk = (read_chk + sum(data)) % 2147483647
print(f"file_io={mmap_chk},{read_chk}")
