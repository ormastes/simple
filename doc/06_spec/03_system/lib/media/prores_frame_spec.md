# Progressive ProRes 422 frame reconstruction

Decode one version-zero progressive 4:2:2 elementary frame into three visible 10-bit sample planes using the scalar Pure Simple slice and inverse-transform implementations. The frame reader validates packet and picture lengths, declared matrix storage, slice geometry, cumulative payload size and caller resource limits.

The FFmpeg fixture contains four slices in a 34 × 18 picture. Each macroblock row ends in a one-macroblock slice after a two-macroblock slice. The reference decoder supplies 612 luma samples and 306 samples for each chroma plane. The SPipe checks compare visible samples including both cropped edges. The generator under `test/fixtures/media/prores` recreates the packet and tightly packed little-endian reference planes.

Negative scenarios alter the picture length and slice count. The missing-chroma-matrix scenario removes the matching chroma matrix and verifies inheritance from luma against the same reference pixels. The output budget scenario sets the limit one byte below the space required for unpacked i64 samples.
