# ProRes 422 HQ in MOV

The system scenario selects the second sample in a two-frame, 24 fps, progressive 32×16 movie generated with FFmpeg prores_ks at the HQ profile. It checks the apch sample entry, decode time and duration, then compares all 1,024 visible 10-bit Y, U and V samples against FFmpeg’s decoded planar little-endian reference.
