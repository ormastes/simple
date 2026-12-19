# SCV: invalid-UTF-8 fast-import/pack path lines collapse to "?" (possible silent file loss)

Date: 2026-12-19
Status: open (P3)
Found by: review of PR #18440 (src/compiler/80.driver/scv/core.spl scv_line_bytes_to_text)

Valid UTF-8 lines now decode exactly (#18440). When a line is NOT valid UTF-8,
the fallback maps every byte >= 0x80 on that line to "?". Two distinct
invalid-UTF-8 path names in one fast-import stream can therefore map to the
same path and one file is silently lost (the class #18440 fixed, now limited to
invalid input).

Fix direction: reject a path/command line that is not valid UTF-8 with an
ERROR instead of decoding it lossily (keep "?" only for diagnostic text), and
add a spec with two invalid-UTF-8 names. Related, pre-existing: git C-style
octal quoting (`"\303\251.txt"`, core.quotePath) is not decoded on import.
