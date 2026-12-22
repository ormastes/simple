# Unfragmented MOV video sample selection

The SPipe spec reads a two-frame MOV containing 32×16 ProRes 422 pictures produced by FFmpeg. Its first scenario selects the second sample, checks the track timescale of 12,288 and the 512-tick decode time and duration, then decodes the packet through the Pure Simple decoder. All 512 visible luma samples should equal 640. The second scenario requests index 2 and expects a typed failure.

The reader admits a single self-contained video track with 32-bit offsets and a uniform samples-per-chunk mapping. Edited, composition-shifted and fragmented timelines are outside the supported subset.

Boundary cases cover a chunk starting before mdat, an oversized sample count and an unexpected top-level movie fragment.

The DNxHR scenario reads the second frame of a two-frame 258×130 MOV. FFmpeg independently decoded its visible Y, U and V planes to 160, 192 and 64 respectively. The first frame yields 80, 100 and 160. The executable scenario checks the AVdh tag, geometry, 512/12288 timestamp and duration, and all 67,080 visible samples of the selected frame.
