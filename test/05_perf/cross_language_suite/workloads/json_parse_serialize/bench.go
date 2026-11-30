package main

import (
	"fmt"
	"strconv"
)

type Item struct {
	id   int64
	name [24]byte
	nlen int
	val  int64
	ok   bool
}

func skipWs(s []byte, p int) int {
	for p < len(s) && (s[p] == ' ' || s[p] == '\n' || s[p] == '\r' || s[p] == '\t') {
		p++
	}
	return p
}

// parseStr returns new position or -1; copies into buf (cap bytes incl. NUL), returns length.
func parseStr(s []byte, p int, buf []byte) (int, int) {
	if p >= len(s) || s[p] != '"' {
		return -1, 0
	}
	p++
	n := 0
	for p < len(s) && s[p] != '"' {
		if s[p] == '\\' && p+1 < len(s) {
			p++
		}
		if n+1 < len(buf) {
			buf[n] = s[p]
			n++
		}
		p++
	}
	if p >= len(s) || s[p] != '"' {
		return -1, 0
	}
	return p + 1, n
}

func parseInt64(s []byte, p int) (int64, int) {
	q := p
	for q < len(s) && (s[q] == ' ' || s[q] == '\n' || s[q] == '\r' || s[q] == '\t' || s[q] == '\v' || s[q] == '\f') {
		q++
	}
	st := q
	if q < len(s) && (s[q] == '+' || s[q] == '-') {
		q++
	}
	ds := q
	for q < len(s) && s[q] >= '0' && s[q] <= '9' {
		q++
	}
	if q == ds {
		return 0, -1
	}
	v, _ := strconv.ParseInt(string(s[st:q]), 10, 64)
	return v, q
}

func hasPrefix(s []byte, p int, t string) bool {
	return p+len(t) <= len(s) && string(s[p:p+len(t)]) == t
}

func parseItems(s []byte, items []Item) int {
	p := skipWs(s, 0)
	if p >= len(s) || s[p] != '[' {
		return -1
	}
	p = skipWs(s, p+1)
	n := 0
	for p < len(s) && s[p] != ']' {
		if s[p] != '{' || n >= len(items) {
			return -1
		}
		p = skipWs(s, p+1)
		var it Item
		for p < len(s) && s[p] != '}' {
			var key [32]byte
			var kl int
			p, kl = parseStr(s, p, key[:])
			if p < 0 {
				return -1
			}
			k := string(key[:kl])
			p = skipWs(s, p)
			if p >= len(s) || s[p] != ':' {
				return -1
			}
			p = skipWs(s, p+1)
			switch k {
			case "id":
				it.id, p = parseInt64(s, p)
			case "val":
				it.val, p = parseInt64(s, p)
			case "name":
				p, it.nlen = parseStr(s, p, it.name[:])
			case "ok":
				if hasPrefix(s, p, "true") {
					it.ok = true
					p += 4
				} else if hasPrefix(s, p, "false") {
					it.ok = false
					p += 5
				} else {
					return -1
				}
			default:
				return -1
			}
			if p < 0 {
				return -1
			}
			p = skipWs(s, p)
			if p < len(s) && s[p] == ',' {
				p = skipWs(s, p+1)
			}
		}
		if p >= len(s) || s[p] != '}' {
			return -1
		}
		items[n] = it
		n++
		p = skipWs(s, p+1)
		if p < len(s) && s[p] == ',' {
			p = skipWs(s, p+1)
		}
	}
	return n
}

func main() {
	payload := make([]byte, 0, 16384)
	out := make([]byte, 0, 16384)
	payload = append(payload, '[')
	for i := 0; i < 100; i++ {
		if i > 0 {
			payload = append(payload, ',')
		}
		ok := "false"
		if i%2 == 0 {
			ok = "true"
		}
		payload = append(payload, fmt.Sprintf("{\"id\":%d,\"name\":\"item_%d\",\"val\":%d,\"ok\":%s}", i, i, (i*37+13)%1000, ok)...)
	}
	payload = append(payload, ']')

	var totalBytes, sumVals int64
	items := make([]Item, 128)
	for r := 0; r < 20; r++ {
		n := parseItems(payload, items)
		out = out[:0]
		out = append(out, '[')
		for i := 0; i < n; i++ {
			sumVals += items[i].id + items[i].val
			if i > 0 {
				out = append(out, ',')
			}
			out = append(out, `{"id":`...)
			out = strconv.AppendInt(out, items[i].id, 10)
			out = append(out, `,"name":"`...)
			out = append(out, items[i].name[:items[i].nlen]...)
			out = append(out, `","val":`...)
			out = strconv.AppendInt(out, items[i].val, 10)
			if items[i].ok {
				out = append(out, `,"ok":true}`...)
			} else {
				out = append(out, `,"ok":false}`...)
			}
		}
		out = append(out, ']')
		totalBytes += int64(len(out))
	}
	fmt.Printf("json_chk=%d,%d\n", totalBytes, sumVals)
}
