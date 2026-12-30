# Acquiring AVC over bounded HLS

The executable scenarios in `test/03_system/lib/media/hls_acquire_spec.spl` use a loopback origin serving two clear MPEG-TS variants. They verify bandwidth selection, exact fetched bytes, HTTP errors, and the path from a fresh acquisition to indexed AVC NALs. The expected IDR payload sizes are 12 and 16 bytes. The timestamp fixture encodes distinct PTS and DTS values of 7 and 3 ticks at 90 kHz. Corrupted PSI and discontinuities must return errors.

The demuxer accepts segments up to 3 MiB with one program, a single AVC stream, packet-local PAT and PMT sections, and complete Annex B NALs within each PES. The output is a sequence of timestamped PES payloads with length-prefixed AVC NAL spans. Picture decoding, audio presentation and browser playback require separate evidence.
