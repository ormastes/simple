package main

import (
	"fmt"
	"os"
	"strconv"
)

func decimal(s string, max int) (int, bool) {
	n, err := strconv.Atoi(s)
	return n, err == nil && n >= 0 && n <= max && strconv.Itoa(n) == s
}

func bfs(offsets, targets []int32) []int32 {
	n := len(offsets) - 1
	distances := make([]int32, n)
	for i := range distances {
		distances[i] = -1
	}
	queue := make([]int32, 0, n)
	distances[0] = 0
	queue = append(queue, 0)
	for head := 0; head < len(queue); head++ {
		u := int(queue[head])
		for e := offsets[u]; e < offsets[u+1]; e++ {
			v := targets[e]
			if distances[v] == -1 {
				distances[v] = distances[u] + 1
				queue = append(queue, v)
			}
		}
	}
	return distances
}

func main() {
	if len(os.Args) != 3 {
		os.Exit(2)
	}
	n, ok := decimal(os.Args[1], 100000)
	degree, ok2 := decimal(os.Args[2], 16)
	if !ok || !ok2 || n == 0 || degree == 0 {
		os.Exit(2)
	}
	active := n - n/8
	state := int64(1234567)
	offsets := make([]int32, n+1)
	targets := make([]int32, n*degree)
	for u := 0; u < n; u++ {
		offsets[u] = int32(u * degree)
		lo, hi := 0, active
		if u >= active {
			lo, hi = active, n
		}
		for j := 0; j < degree; j++ {
			state = state * 48271 % 2147483647
			v := lo + int(state%int64(hi-lo))
			if j == 0 {
				v = lo + (u-lo+1)%(hi-lo)
			}
			targets[u*degree+j] = int32(v)
		}
	}
	offsets[n] = int32(n * degree)
	distances := bfs(offsets, targets)
	reachable, farthest, digest := 0, int32(0), int64(0)
	for _, d := range distances {
		if d >= 0 {
			reachable++
		}
		if d > farthest {
			farthest = d
		}
		digest = (digest*131 + int64(d) + 1) % 1000000007
	}
	if reachable != active {
		os.Exit(1)
	}
	fmt.Printf("csr_bfs=%d,%d,%d\n", digest, reachable, farthest)
}
