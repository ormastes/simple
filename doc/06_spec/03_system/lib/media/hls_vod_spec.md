# Clear HLS VOD playlist intake

Executable source: `test/03_system/lib/media/hls_vod_spec.spl`.

The Pure Simple media facade reads bounded clear VOD media playlists with relative ASCII segment basenames. Successful intake returns segment metadata. Network fetch, adaptive selection and decoded playback require separate evidence.

## reads ordered relative segment names and decimal durations through the media facade

```simple
val vod = read_clear_vod("#EXTM3U\r\n#EXT-X-VERSION:3\r\n#EXT-X-PLAYLIST-TYPE:VOD\r\n#EXT-X-TARGETDURATION:3\r\n#EXTINF:2.125,\r\na.ts\r\n#EXTINF:3,\r\nb.ts\r\n#EXT-X-ENDLIST\r\n").unwrap()
expect(vod.segments.len()).to_equal(2)
expect(vod.segments[0].name).to_equal("a.ts")
expect(vod.segments[1].name).to_equal("b.ts")
expect(vod.duration_ms).to_equal(5125)
```

## rejects traversal, incomplete playlists and unsupported media tags

```simple
val prefix = "#EXTM3U\n#EXT-X-TARGETDURATION:2\n#EXTINF:2,\n"
for tail in ["../a.ts\n#EXT-X-ENDLIST", "a.ts", "#EXT-X-KEY:METHOD=AES-128\na.ts\n#EXT-X-ENDLIST", "#EXT-X-ENDLIST", "a.ts\n#EXT-X-ENDLIST\nb.ts"]:
    expect(read_clear_vod(prefix + tail).is_err()).to_equal(true)
```

## checks version and rounded target duration before admitting fractional segments

```simple
val header = "#EXTM3U\n#EXT-X-TARGETDURATION:2\n"
val segment = "#EXTINF:2.499,\na.ts\n"
expect(read_clear_vod(header + segment + "#EXT-X-ENDLIST").is_err()).to_equal(true)
expect(read_clear_vod(header + "#EXT-X-VERSION:2\n" + segment + "#EXT-X-ENDLIST").is_err()).to_equal(true)
expect(read_clear_vod(header + segment + "#EXT-X-VERSION:3\n#EXT-X-ENDLIST").unwrap().duration_ms).to_equal(2499)
expect(read_clear_vod(header + "#EXT-X-VERSION:3\n#EXTINF:2.500,\na.ts\n#EXT-X-ENDLIST").is_err()).to_equal(true)
```

## admits 256 segments and rejects the next segment

```simple
var manifest = "#EXTM3U\n#EXT-X-TARGETDURATION:1\n"
var i = 0
while i < 256:
    manifest = manifest + "#EXTINF:1,\na.ts\n"
    i = i + 1
expect(read_clear_vod(manifest + "#EXT-X-ENDLIST").unwrap().segments.len()).to_equal(256)
expect(read_clear_vod(manifest + "#EXTINF:1,\nb.ts\n#EXT-X-ENDLIST").is_err()).to_equal(true)
```
