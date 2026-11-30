#include <math.h>
#include <stdint.h>
#include <stdio.h>

static double eval_a(int i, int j) {
    int ij = i + j;
    return 1.0 / (double)(ij * (ij + 1) / 2 + i + 1);
}
static void mult_av(int n, const double *v, double *av) {
    for (int i = 0; i < n; i++) {
        double s = 0.0;
        for (int j = 0; j < n; j++) s += eval_a(i, j) * v[j];
        av[i] = s;
    }
}
static void mult_atv(int n, const double *v, double *atv) {
    for (int i = 0; i < n; i++) {
        double s = 0.0;
        for (int j = 0; j < n; j++) s += eval_a(j, i) * v[j];
        atv[i] = s;
    }
}
static void mult_atav(int n, const double *v, double *tmp, double *out) {
    mult_av(n, v, tmp);
    mult_atv(n, tmp, out);
}
int main(void) {
    enum { N = 200 };
    double u[N], v[N], tmp[N];
    for (int i = 0; i < N; i++) { u[i] = 1.0; v[i] = 0.0; tmp[i] = 0.0; }
    for (int it = 0; it < 10; it++) {
        mult_atav(N, u, tmp, v);
        mult_atav(N, v, tmp, u);
    }
    double vbv = 0.0, vv = 0.0;
    for (int i = 0; i < N; i++) { vbv += u[i] * v[i]; vv += v[i] * v[i]; }
    printf("spectral=%lld\n", (long long)(sqrt(vbv / vv) * 1000000.0));
    return 0;
}
