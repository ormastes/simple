import java.util.*;

public class Bench {
  public static void main(String[] args) {
    final int V = 1000, E = 6000;
    final long INF = 1000000000000L;
    int[] head = new int[V], toV = new int[E], nextE = new int[E];
    long[] wE = new long[E], dist = new long[V];
    Arrays.fill(head, -1); Arrays.fill(dist, INF);
    long s = 1234567L;
    for (int i = 0; i < E; i++) {
      s = (s * 48271L) % 2147483647L; int u = (int)(s % V);
      s = (s * 48271L) % 2147483647L; int v = (int)(s % V);
      s = (s * 48271L) % 2147483647L; long w = (s % 100) + 1;
      toV[i] = v; wE[i] = w; nextE[i] = head[u]; head[u] = i;
    }
    PriorityQueue<long[]> pq = new PriorityQueue<>(Comparator.comparingLong(a -> a[0]));
    dist[0] = 0; pq.add(new long[]{0, 0});
    while (!pq.isEmpty()) {
      long[] top = pq.poll();
      long d = top[0]; int u = (int)top[1];
      if (d != dist[u]) continue;
      for (int e = head[u]; e >= 0; e = nextE[e]) {
        int v = toV[e]; long nd = d + wE[e];
        if (nd < dist[v]) { dist[v] = nd; pq.add(new long[]{nd, v}); }
      }
    }
    long total = 0, reach = 0;
    for (int i = 0; i < V; i++) if (dist[i] < INF) { total += dist[i]; reach++; }
    System.out.println("dijkstra=" + reach + "," + total);
  }
}
