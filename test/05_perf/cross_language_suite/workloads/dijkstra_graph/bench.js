const V = 1000, E = 6000, INF = 1000000000000;
const head = new Int32Array(V).fill(-1);
const dist = new Float64Array(V).fill(INF);
const toV = new Int32Array(E), wE = new Int32Array(E), nextE = new Int32Array(E);
let s = 1234567;
for (let i = 0; i < E; i++) {
  s = (s * 48271) % 2147483647; const u = s % V;
  s = (s * 48271) % 2147483647; const v = s % V;
  s = (s * 48271) % 2147483647; const w = (s % 100) + 1;
  toV[i] = v; wE[i] = w; nextE[i] = head[u]; head[u] = i;
}
const hd = [], hv = [];
dist[0] = 0; hd.push(0); hv.push(0);
while (hd.length > 0) {
  const d = hd[0], u = hv[0];
  const ld = hd.pop(), lv = hv.pop();
  if (hd.length > 0) {
    hd[0] = ld; hv[0] = lv;
    let idx = 0, sz = hd.length;
    while (true) {
      let l = idx * 2 + 1, r = idx * 2 + 2, sm = idx;
      if (l < sz && hd[l] < hd[sm]) sm = l;
      if (r < sz && hd[r] < hd[sm]) sm = r;
      if (sm === idx) break;
      let td = hd[idx]; hd[idx] = hd[sm]; hd[sm] = td;
      let tv = hv[idx]; hv[idx] = hv[sm]; hv[sm] = tv;
      idx = sm;
    }
  }
  if (d !== dist[u]) continue;
  for (let e = head[u]; e >= 0; e = nextE[e]) {
    const v = toV[e], nd = d + wE[e];
    if (nd < dist[v]) {
      dist[v] = nd;
      let c = hd.length; hd.push(nd); hv.push(v);
      while (c > 0) {
        const p = (c - 1) >> 1;
        if (hd[c] < hd[p]) {
          let td = hd[c]; hd[c] = hd[p]; hd[p] = td;
          let tv = hv[c]; hv[c] = hv[p]; hv[p] = tv;
          c = p;
        } else break;
      }
    }
  }
}
let total = 0, reach = 0;
for (let i = 0; i < V; i++) if (dist[i] < INF) { total += dist[i]; reach++; }
console.log(`dijkstra=${reach},${total}`);
