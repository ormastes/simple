package main

import (
    "fmt"
    "os"
    "strconv"
)

func main() {
    if len(os.Args) != 2 { os.Exit(2) }
    count, err := strconv.Atoi(os.Args[1])
    if err != nil || count < 0 || count > 1000000 || strconv.Itoa(count) != os.Args[1] { os.Exit(2) }
    pattern := [13]byte{97,237,149,156,240,159,153,130,101,204,129,90,32}
    offsets := [7]int{0,1,4,8,11,12,13}
    length := count / 6 * 13 + offsets[count % 6]
    bytes := make([]byte, length)
    written := 0
    for i := 0; i < count; i++ {
        fragment := i % 6
        for j := offsets[fragment]; j < offsets[fragment+1]; j++ {
            bytes[written] = pattern[j]
            written++
        }
    }
    var hash uint64

    offset, countScalars, hits, last := 0, 0, 0, -1
    for offset < length {
        first := uint64(bytes[offset])
        scalar, width := first, 1
        if first >= 240 { width, scalar = 4, first % 8
        } else if first >= 224 { width, scalar = 3, first % 16
        } else if first >= 192 { width, scalar = 2, first % 32 }
        for j := 1; j < width; j++ {
            scalar = scalar * 64 + uint64(bytes[offset+j]) % 64
        }
        hash = (hash * 131 + scalar) % 1000000007
        if scalar == 128578 { hits++; last = countScalars }
        countScalars++
        offset += width
    }
    fmt.Printf("scalar_count=%d hash=%d hits=%d last=%d\n", countScalars, hash, hits, last)
}
