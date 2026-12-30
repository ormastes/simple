# HLS rendition selection specification

The selector accepts a bounded clear master playlist with BANDWIDTH and CODECS declarations and local variant filenames. The bandwidth scenarios exercise selection on supplied metadata.

## switches between supported variants as available bandwidth changes

```simple
val codecs = ["avc1.42e01e", "mp4a.40.2"]
expect(select_hls_rendition(master_playlist(), 2000000, codecs).unwrap().name).to_equal("high.m3u8")
expect(select_hls_rendition(master_playlist(), 500000, codecs).unwrap().name).to_equal("low.m3u8")
expect(select_hls_rendition(master_playlist(), 499999, codecs).is_err()).to_equal(true)
```

## keeps adaptive playback on the lowest supported variant below every declared rate

```simple
val codecs = ["avc1.42e01e", "mp4a.40.2"]
expect(select_adaptive_hls_rendition(master_playlist(), 499999, codecs).unwrap().name).to_equal("low.m3u8")
expect(select_adaptive_hls_rendition(master_playlist(), 2000000, codecs).unwrap().name).to_equal("high.m3u8")
expect(select_adaptive_hls_rendition(master_playlist(), 499999, ["ec-3"]).is_err()).to_equal(true)
expect(select_adaptive_hls_rendition(master_playlist(), 0, codecs).is_err()).to_equal(true)
```

## requires every listed codec and checks all variant paths

```simple
expect(select_hls_rendition(master_playlist(), 2000000, ["avc1.42e01e"]).is_err()).to_equal(true)
val unsafe_path = master_playlist() + "#EXT-X-STREAM-INF:BANDWIDTH=2,CODECS=\"v\"\n../other.m3u8"
expect(select_hls_rendition(unsafe_path, 2000000, ["avc1.42e01e", "mp4a.40.2"]).is_err()).to_equal(true)
```

## rejects incomplete, overflowing and duplicate declarations

```simple
val prefix = "#EXTM3U\n#EXT-X-STREAM-INF:"
expect(select_hls_rendition(prefix + "BANDWIDTH=1,CODECS=\"v\"", 2, ["v"]).is_err()).to_equal(true)
expect(select_hls_rendition(master_playlist() + "#EXT-X-STREAM-INF:BANDWIDTH=11111111111111111111,CODECS=\"v\"\nv", 500000, ["avc1.42e01e", "mp4a.40.2"]).is_err()).to_equal(true)
expect(select_hls_rendition(prefix + "BANDWIDTH=1,BANDWIDTH=2,CODECS=\"v\"\nv", 2, ["v"]).is_err()).to_equal(true)
```
