# ProRes weighted DC CUDA hardware control

A standalone numerical control ran on NVIDIA GB10 with driver 580.173.02 and CUDA 13.0.88. It checked every signed 16-bit weighted DC value and repeated the first value in a partial final workgroup. All 65,537 output samples matched the independent host expression. Upload and readback each transferred 131,074 bytes. Timing and fixed-function decode were outside the control.

## Provider integration gap

At release revision ee9caa897ad, [ProcessingIr](../../../src/lib/common/processing/processing_ir.spl) holds one unsigned constant and rectangular fill geometry. It has no input buffer binding, signed element type, per-element expression, or codec operation. The validator rejects a new operation ID as unsupported. The [CUDA lowering](../../../src/lib/gc_async_mut/processing/cuda_fill_u32.spl) accepts only the unsigned fill operation. The [existing rejection spec](../../../test/01_unit/lib/gc_async_mut/processing/cuda_fill_u32_validation_spec.spl) also checks the refusal of rectangular fill. These are static findings. This experiment exercised only the standalone device route.

The proposed Simple slice should introduce a bounded typed input/output job alongside the legacy fill descriptor, preserve existing constructors and ABI v1, lower the checked signed transform to the CUDA provider, and issue a real upload, submit, completion and readback via its session owner. Verify the returned device identity and each sample against the scalar Simple routine and independent fixtures. The control below measures arithmetic only and supplies no provider admission receipt.

## Reproduction

Save the following control to `prores_dc_device_control.cu` and run `nvcc -arch=sm_121 prores_dc_device_control.cu -o prores_dc_device_control && ./prores_dc_device_control` on the specified hardware.

```cuda
#include <cuda_runtime.h>
#include <cstdio>
#include <vector>
#define CHECK(call) do { auto e=(call); if(e!=cudaSuccess){std::fprintf(stderr,"%s %s\n",#call,cudaGetErrorString(e));return 1;} }while(0)
__global__ void reconstruct(const short *dc, unsigned short *pixels, int count){
 int i=blockIdx.x*blockDim.x+threadIdx.x;
 if(i<count){int row=(dc[i]+1)>>1;pixels[i]=max(4,min(1019,512+((row+8)>>4)));}
}
int main(){
 const int count=65537;
 std::vector<short> input(count);std::vector<unsigned short> output(count);
 for(int i=0;i<count;i++)input[i]=(i%65536)-32768;
 short* d;unsigned short* p; cudaDeviceProp prop;
 CHECK(cudaGetDeviceProperties(&prop,0));CHECK(cudaMalloc(&d,2*count));CHECK(cudaMalloc(&p,2*count));
 CHECK(cudaMemcpy(d,input.data(),2*count,cudaMemcpyHostToDevice));
 reconstruct<<<(count+127)/128,128>>>(d,p,count);CHECK(cudaGetLastError());CHECK(cudaDeviceSynchronize());
 CHECK(cudaMemcpy(output.data(),p,2*count,cudaMemcpyDeviceToHost));CHECK(cudaFree(p));CHECK(cudaFree(d));
 for(int i=0;i<count;i++){int v=input[i]+17;int ref=512+(v>=0?v/32:-((-v+31)/32));if(ref<4)ref=4;if(ref>1019)ref=1019;if(output[i]!=ref)return 2;}
 std::printf("%s: %d outputs matched; %d bytes per transfer\n",prop.name,count,2*count);
}
```
