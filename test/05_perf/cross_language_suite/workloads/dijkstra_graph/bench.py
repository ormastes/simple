import heapq

V, E, INF = 1000, 6000, 1000000000000
adj = [[] for _ in range(V)]
s = 1234567
for _ in range(E):
    s = (s * 48271) % 2147483647; u = s % V
    s = (s * 48271) % 2147483647; v = s % V
    s = (s * 48271) % 2147483647; w = (s % 100) + 1
    adj[u].append((v, w))
dist = [INF] * V
dist[0] = 0
pq = [(0, 0)]
while pq:
    d, u = heapq.heappop(pq)
    if d != dist[u]:
        continue
    for v, w in adj[u]:
        nd = d + w
        if nd < dist[v]:
            dist[v] = nd
            heapq.heappush(pq, (nd, v))
reach = sum(1 for d in dist if d < INF)
total = sum(d for d in dist if d < INF)
print(f"dijkstra={reach},{total}")
