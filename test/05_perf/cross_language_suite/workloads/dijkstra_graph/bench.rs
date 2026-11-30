use std::cmp::Reverse;
use std::collections::BinaryHeap;

fn main() {
    const V: usize = 1000;
    const E: usize = 6000;
    const INF: i64 = 1_000_000_000_000;
    let mut adj = vec![Vec::new(); V];
    let mut s: i64 = 1234567;
    for _ in 0..E {
        s = (s * 48271) % 2147483647; let u = (s % V as i64) as usize;
        s = (s * 48271) % 2147483647; let v = (s % V as i64) as usize;
        s = (s * 48271) % 2147483647; let w = (s % 100) + 1;
        adj[u].push((v, w));
    }
    let mut dist = vec![INF; V];
    dist[0] = 0;
    let mut heap = BinaryHeap::new();
    heap.push(Reverse((0i64, 0usize)));
    while let Some(Reverse((d, u))) = heap.pop() {
        if d != dist[u] { continue; }
        for &(v, w) in &adj[u] {
            let nd = d + w;
            if nd < dist[v] {
                dist[v] = nd;
                heap.push(Reverse((nd, v)));
            }
        }
    }
    let mut total = 0i64;
    let mut reach = 0i64;
    for &d in &dist { if d < INF { total += d; reach += 1; } }
    println!("dijkstra={},{}", reach, total);
}
