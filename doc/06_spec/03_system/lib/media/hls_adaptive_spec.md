# Adaptive clear HLS VOD

The scenario builds a native client and a native loopback origin, then runs `test/fixtures/media/hls/native_adaptive/run.shs`. The runner compares the origin's own request log with the full expected order of 39 requests.

- **Held:** the first segment uses the initial 4,000 bit/s budget. Its measured transfer permits the 32,000 bit/s rendition for the second segment. The origin holds that body for 600 ms, so the third selection drops to the lower rung.
- **Steady:** the same playlists without the hold keep the higher rung for the third segment. The hold is the only difference, so the transfer time decides the rung.
- **Slow:** the origin holds the first segment for 2,500 ms, so the measured budget falls below every declared rate. The second segment stays on the lowest rendition, and its faster transfer restores the higher rung.
- **Refused:** a stale cursor, a rendition whose second segment starts 1,000 ms late, and a rendition whose second segment lasts 2,000 ms instead of 1,000 ms each return `unaligned rendition timeline`. The origin logs two manifests and no segment for each refusal.

The client checks the payload bytes against the fixture files, the next budget against elapsed milliseconds and received bytes, start times of 0, 1,000 and 2,000 ms, and the end of the playlist. The payloads reuse two independent AVC fixtures. Playlist bandwidths, durations and start times are test metadata; no presentation timestamp is decoded.
