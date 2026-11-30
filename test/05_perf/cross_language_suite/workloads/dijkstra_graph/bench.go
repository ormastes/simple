package main

import "fmt"

const (
	V = 1000
	E = 6000
)

func main() {
	const INF int64 = 1000000000000
	var head [V]int
	var dist [V]int64
	for i := 0; i < V; i++ {
		head[i] = -1
		dist[i] = INF
	}
	var toV, nextE [E]int
	var wE [E]int64
	var s int64 = 1234567
	for i := 0; i < E; i++ {
		s = (s * 48271) % 2147483647
		u := int(s % V)
		s = (s * 48271) % 2147483647
		v := int(s % V)
		s = (s * 48271) % 2147483647
		w := (s % 100) + 1
		toV[i] = v
		wE[i] = w
		nextE[i] = head[u]
		head[u] = i
	}
	hd := make([]int64, E*2)
	hv := make([]int, E*2)
	hsz := 0
	dist[0] = 0
	hd[hsz] = 0
	hv[hsz] = 0
	hsz++
	for hsz > 0 {
		d := hd[0]
		u := hv[0]
		hsz--
		hd[0] = hd[hsz]
		hv[0] = hv[hsz]
		idx := 0
		for {
			l, r, sm := idx*2+1, idx*2+2, idx
			if l < hsz && hd[l] < hd[sm] {
				sm = l
			}
			if r < hsz && hd[r] < hd[sm] {
				sm = r
			}
			if sm == idx {
				break
			}
			hd[idx], hd[sm] = hd[sm], hd[idx]
			hv[idx], hv[sm] = hv[sm], hv[idx]
			idx = sm
		}
		if d != dist[u] {
			continue
		}
		for e := head[u]; e >= 0; e = nextE[e] {
			v := toV[e]
			nd := d + wE[e]
			if nd < dist[v] {
				dist[v] = nd
				c := hsz
				hsz++
				hd[c] = nd
				hv[c] = v
				for c > 0 {
					p := (c - 1) / 2
					if hd[c] < hd[p] {
						hd[c], hd[p] = hd[p], hd[c]
						hv[c], hv[p] = hv[p], hv[c]
						c = p
					} else {
						break
					}
				}
			}
		}
	}
	var total, reach int64
	for i := 0; i < V; i++ {
		if dist[i] < INF {
			total += dist[i]
			reach++
		}
	}
	fmt.Printf("dijkstra=%d,%d\n", reach, total)
}
