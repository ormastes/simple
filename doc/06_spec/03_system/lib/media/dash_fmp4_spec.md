# DASH AVC fragment samples

The executable specification in `test/03_system/lib/media/dash_fmp4_spec.spl` uses two independently encoded clear AVC renditions under `test/fixtures/media/dash`.

| Scenario | Expected observation |
| --- | --- |
| Read low and high fragments with their initialization segments | Each yields two samples at 90,000 ticks per second. The second sample begins at decode time 3,600. The first payload starts at byte 120. |
| Change the declared codec, fragment track identifier, or run offset | The demuxer rejects each mismatch, including an offset pointing outside the media payload. |
| Increase the first SPS length beyond the end of the configuration box | The demuxer reports an invalid AVC parameter set. |
