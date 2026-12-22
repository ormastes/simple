# Native DNxHR SQ movie selection

The DNxHR scenario reads the second frame of a two-frame 258×130 MOV. FFmpeg independently decoded its visible Y, U and V planes to 160, 192 and 64 respectively. The first frame yields 80, 100 and 160. The executable scenario checks the AVdh tag, the visible sample count for each plane, 512/12288 timestamp and duration, and all 67,080 visible samples of the selected frame.
