# Progressive ProRes 10-bit inverse transform

The scalar entry takes 64 quantized coefficients in progressive scan order, the selected plane's 64 raster-order quantization weights, and an already-expanded slice quantizer. It returns 64 row-major sample codes. Out-of-range arithmetic and unsupported column widths return typed errors before pixels are published.

The primary SPipe scenario consumes the coded luma plane of a 16×16 ProRes 422 fixture and reconstructs all four blocks. Each of its 256 pixel codes must exactly match FFmpeg's separate decoder. The asymmetric source and nonuniform luma matrix exercise horizontal and vertical frequencies. The fixture generator records how to regenerate the inputs and expected rows with PyAV and FFmpeg.

The second scenario checks malformed dimensions, an invalid expanded quantizer, a DC-only regression for all 64 samples, and dequantization overflow.
