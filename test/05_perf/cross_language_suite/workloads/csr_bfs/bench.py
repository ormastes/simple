from array import array
import sys

def decimal(value, limit):
    if not value or len(value) > len(str(limit)) or not value.isascii() or not value.isdecimal():
        return -1
    result = int(value)
    return result if str(result) == value and result <= limit else -1

def bfs(offsets, targets):
    n = len(offsets) - 1
    distances = array("i", [-1]) * n
    queue = array("i", [0])
    distances[0] = 0
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        for e in range(offsets[u], offsets[u + 1]):
            v = targets[e]
            if distances[v] == -1:
                distances[v] = distances[u] + 1
                queue.append(v)
    return distances

if len(sys.argv) != 3:
    sys.exit(2)
n = decimal(sys.argv[1], 100000)
degree = decimal(sys.argv[2], 16)
if n < 1 or degree < 1:
    sys.exit(2)
active = n - n // 8
state = 1234567
offsets = array("i")
targets = array("i")
for u in range(n):
    offsets.append(u * degree)
    lo, hi = (0, active) if u < active else (active, n)
    for j in range(degree):
        state = state * 48271 % 2147483647
        index = (u - lo + 1) % (hi - lo) if j == 0 else state % (hi - lo)
        targets.append(lo + index)
offsets.append(n * degree)
distances = bfs(offsets, targets)
digest = 0
reachable = 0
farthest = 0
for value in distances:
    digest = (digest * 131 + value + 1) % 1000000007
    if value >= 0:
        reachable += 1
    if value > farthest:
        farthest = value
if reachable != active:
    sys.exit(1)
print(f"csr_bfs={digest},{reachable},{farthest}")
