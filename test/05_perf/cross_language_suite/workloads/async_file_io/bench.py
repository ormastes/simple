import os
from concurrent.futures import ThreadPoolExecutor

dir_path = os.environ.get("BENCH_ASYNC_DIR", "/tmp")
block = b"A" * 1024

def worker(wid):
    p = os.path.join(dir_path, f"async_io_py_w{wid}.dat")
    with open(p, "wb") as f:
        for _ in range(16):
            f.write(block)
    with open(p, "rb") as f:
        data = f.read()
    os.unlink(p)
    return sum(data)

with ThreadPoolExecutor(max_workers=4) as ex:
    total = sum(ex.map(worker, [0, 1, 2, 3]))
print(f"async_io={total}")
