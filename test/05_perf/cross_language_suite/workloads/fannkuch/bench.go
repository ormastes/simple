package main

import "fmt"

const N = 9

func main() {
	var perm, perm1, count [N]int
	for i := 0; i < N; i++ {
		perm1[i] = i
	}
	var maxFlips, checksum, permCount int64
	r := N
	for {
		for r != 1 {
			count[r-1] = r
			r--
		}
		for k := 0; k < N; k++ {
			perm[k] = perm1[k]
		}
		var flips int64
		for perm[0] != 0 {
			p0 := perm[0]
			half := (p0 + 1) / 2
			for lo := 0; lo < half; lo++ {
				hi := p0 - lo
				perm[lo], perm[hi] = perm[hi], perm[lo]
			}
			flips++
		}
		if flips > maxFlips {
			maxFlips = flips
		}
		if permCount%2 == 0 {
			checksum += flips
		} else {
			checksum -= flips
		}
		permCount++
		for {
			if r == N {
				fmt.Printf("fannkuch=%d,%d\n", checksum, maxFlips)
				return
			}
			p0 := perm1[0]
			for j := 0; j < r; j++ {
				perm1[j] = perm1[j+1]
			}
			perm1[r] = p0
			count[r]--
			if count[r] > 0 {
				break
			}
			r++
		}
	}
}
