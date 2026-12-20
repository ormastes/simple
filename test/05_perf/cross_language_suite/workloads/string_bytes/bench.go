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

    for _, byteValue := range bytes {
        hash = (hash * 131 + uint64(byteValue)) % 1000000007
    }
    fmt.Printf("text_bytes=%d hash=%d\n", length, hash)
}
