#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    enum { V = 1000, E = 6000 };
    const int64_t INF = 1000000000000LL;
    int head[V];
    int64_t dist[V];
    for (int i = 0; i < V; i++) { head[i] = -1; dist[i] = INF; }
    int to_v[E], next_e[E];
    int64_t w_e[E];
    int64_t s = 1234567;
    for (int i = 0; i < E; i++) {
        s = (s * 48271) % 2147483647; int u = (int)(s % V);
        s = (s * 48271) % 2147483647; int v = (int)(s % V);
        s = (s * 48271) % 2147483647; int64_t w = (s % 100) + 1;
        to_v[i] = v; w_e[i] = w; next_e[i] = head[u]; head[u] = i;
    }
    int64_t *hd = malloc(E * 2 * sizeof(int64_t));
    int *hv = malloc(E * 2 * sizeof(int));
    int hsz = 0;
    dist[0] = 0;
    hd[hsz] = 0; hv[hsz] = 0; hsz++;
    while (hsz > 0) {
        int64_t d = hd[0]; int u = hv[0];
        hsz--; hd[0] = hd[hsz]; hv[0] = hv[hsz];
        int idx = 0;
        for (;;) {
            int l = idx * 2 + 1, r = idx * 2 + 2, sm = idx;
            if (l < hsz && hd[l] < hd[sm]) sm = l;
            if (r < hsz && hd[r] < hd[sm]) sm = r;
            if (sm == idx) break;
            int64_t td = hd[idx]; hd[idx] = hd[sm]; hd[sm] = td;
            int tv = hv[idx]; hv[idx] = hv[sm]; hv[sm] = tv;
            idx = sm;
        }
        if (d != dist[u]) continue;
        for (int e = head[u]; e >= 0; e = next_e[e]) {
            int v = to_v[e];
            int64_t nd = d + w_e[e];
            if (nd < dist[v]) {
                dist[v] = nd;
                int c = hsz++; hd[c] = nd; hv[c] = v;
                while (c > 0) {
                    int p = (c - 1) / 2;
                    if (hd[c] < hd[p]) {
                        int64_t td = hd[c]; hd[c] = hd[p]; hd[p] = td;
                        int tv = hv[c]; hv[c] = hv[p]; hv[p] = tv;
                        c = p;
                    } else break;
                }
            }
        }
    }
    int64_t total = 0, reach = 0;
    for (int i = 0; i < V; i++) if (dist[i] < INF) { total += dist[i]; reach++; }
    printf("dijkstra=%lld,%lld\n", (long long)reach, (long long)total);
    free(hd); free(hv);
    return 0;
}
