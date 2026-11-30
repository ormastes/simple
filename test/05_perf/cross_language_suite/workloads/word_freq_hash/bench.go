package main

import "fmt"

type Slot struct {
	key  string
	val  int64
	used bool
}

func fnv1a(s string) uint64 {
	h := uint64(1469598103934665603)
	for i := 0; i < len(s); i++ {
		h ^= uint64(s[i])
		h *= 1099511628211
	}
	return h
}

func main() {
	var vocab [500]string
	for i := range vocab {
		vocab[i] = fmt.Sprintf("word_%d", i)
	}
	const CAP = 2048
	tab := make([]Slot, CAP)
	var s int64 = 1234567
	for i := 0; i < 30000; i++ {
		s = (s * 48271) % 2147483647
		w := vocab[s%500]
		idx := fnv1a(w) & (CAP - 1)
		for tab[idx].used && tab[idx].key != w {
			idx = (idx + 1) & (CAP - 1)
		}
		if !tab[idx].used {
			tab[idx].used = true
			tab[idx].key = w
		}
		tab[idx].val++
	}
	var uniq, maxCnt, chk int64
	for i := 0; i < CAP; i++ {
		if tab[i].used {
			c := tab[i].val
			uniq++
			if c > maxCnt {
				maxCnt = c
			}
			chk = (chk + c*c) % 1000000007
		}
	}
	fmt.Printf("word_freq=%d,%d,%d\n", uniq, maxCnt, chk)
}
