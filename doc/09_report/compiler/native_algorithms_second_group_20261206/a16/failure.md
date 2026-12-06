# A16 hosted pool reduction

Linux diagnostic compiler ef38c164 from run 47627857821 built exact source 676eb35f. Final mold arguments include four app objects, the generated entry, 53 same-source runtime objects and five system startup objects. Both supplied runtime archives were opened, and neither was a final linker input.

The independent oracle sums (i * 48271 + 12345) % 65521 in integer arithmetic for every i from zero through n-1. Across twelve sizes and one, two or four workers, 28 of 36 runs returned the expected total. All exited 0 with empty stderr. At 17 items and two workers, Simple returned 305877 versus 550226 expected. At 24 items and one worker it returned 97120 versus 776960 expected. No performance timing was taken.

All 36 outputs match applying the runtime integer unbox operation to each raw partition sum before adding the results. The ELF contains a lifted callback returning its accumulated raw integer in RAX and a dispatch function calling the callback then rt_value_unbox_int. Captured runtime_thread.o defines the dispatcher, submit and join. Captured runtime_native.o defines rt_value_unbox_int. These observations identify a callback return convention mismatch in this producer and provider pairing. The ELF is 98896 bytes, SHA-256 f17ed758ff28fefd4f84a437b3a2209c90fcc87e93ea27a1afcdbaf5c9ec7c8e.
