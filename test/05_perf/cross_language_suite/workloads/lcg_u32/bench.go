package main

import (
	"fmt"
	"os"
	"strconv"
)

func main() {
	if len(os.Args) != 3 {
		os.Exit(2)
	}
	seed, errSeed := strconv.ParseUint(os.Args[1], 10, 32)
	count, errCount := strconv.ParseUint(os.Args[2], 10, 64)
	if errSeed != nil || errCount != nil || count > 10000000 ||
		strconv.FormatUint(seed, 10) != os.Args[1] || strconv.FormatUint(count, 10) != os.Args[2] {
		os.Exit(2)
	}
	state := uint32(seed)
	for i := uint64(0); i < count; i++ {
		state = state*1664525 + 1013904223
	}
	fmt.Printf("lcg_u32=%d\n", state)
}
