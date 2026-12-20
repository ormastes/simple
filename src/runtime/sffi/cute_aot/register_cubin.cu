#include <stdint.h>

// nvcc emits the CUDA Runtime registration scaffold for this entry. The
// build rejects the scaffold's fatbin and substitutes the validated CuTe
// cubin before linking. Never deploy the intermediate object.
extern "C" __global__ void SIMPLE_CUTE_KERNEL_ENTRY(
    const uint16_t *, const uint16_t *, float *) {}
