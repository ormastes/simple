#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    const int n = 120;
    const int nn = n * n;
    double *a = malloc(nn * sizeof(double));
    double *b = malloc(nn * sizeof(double));
    double *c = calloc(nn, sizeof(double));
    double tmp = 1.0 / (double)n / (double)n;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            a[i * n + j] = tmp * (double)(i - j) * (double)(i + j);
            b[i * n + j] = tmp * ((double)(j - i) + 1.0) * ((double)(i + j) + 1.0);
        }
    }
    for (int i = 0; i < n; i++) {
        int row = i * n;
        for (int k = 0; k < n; k++) {
            double aik = a[row + k];
            int bk = k * n;
            for (int j = 0; j < n; j++) c[row + j] += aik * b[bk + j];
        }
    }
    double sum = 0.0;
    for (int i = 0; i < nn; i++) sum += c[i];
    printf("matmul=%lld\n", (long long)(sum * 1000.0));
    free(a); free(b); free(c);
    return 0;
}
