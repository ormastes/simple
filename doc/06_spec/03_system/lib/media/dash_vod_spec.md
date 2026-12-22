# Static DASH video acquisition

The executable selection spec reads the controlled origin's MPD and checks the 200,000 and 300,000 bit/s AVC representations. It checks selection at and below the higher threshold, insufficient budget, a mismatched codec, a dynamic manifest, a parent-directory reference and a protected adaptation set.

The native acceptance client in `test/fixtures/media/dash/verify_acquisition.spl` requests both renditions from a loopback HTTP origin. `test/fixtures/media/dash/run.shs` builds both programs and compares the origin's request log with the expected six requests. The client checks the initialization and media associations through each selected representation, fragment bytes, sample ranges, track timescale and decode timestamps against the fixture oracle. The scope is a clear static MPD, one period and one adaptation set, with local filenames and a per-representation SegmentList. Output is compressed AVC sample data.

The API retains the selected initialization segment for downstream decoder setup. Segment selection is by index. Sample times come from the initialization track and fragment metadata. MPD period offsets and SegmentList durations are outside the presentation scheduling scope.
