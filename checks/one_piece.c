/* Words of cost <= m, counted over the pairs (corner state, place of one further piece).   (Table 10; called by partitions.py)

   usage: one_piece FILE THREADS D [DUMP]

   FILE holds 32-bit integers: the number NC of corner states, the number of possible starting places of the piece (one
   for a wing, four for a centre colour) and the places; the costs of the 64 syllables v(1) + 4 v(2) + 16 v(3); the
   layers la[a][x] of the 24 places and their images ro[a][x] under the rotation about the axis a; and for each axis the
   NC/4 orbits (s, g s, g^2 s, g^3 s) of the outer turn g = r_{a,3} on the corner states.  The place x is moved only by
   the turn of its own layer; this is used to sum over v(1) and v(2) in advance.  Numbers as in product.c.             */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "parallel.h"
#define K 24
typedef float vec __attribute__((vector_size(16)));         /* the four states of an orbit */
static int NC, ns, *start, *cost, *la, *ro, *orbit, from[3][4][K], a, m, report;
static float *P[3][3], w[4][3][4][4], base;                 /* w[l][c-1][q][t]: syllables with cost c, v(3) = q and v(l) = t */
static double low, sum;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static int *ints(FILE *f, size_t n) { int *p = malloc(4 * n); if (!p || fread(p, 4, n, f) != n) { fprintf(stderr, "bad file\n"); exit(1); } return p; }

static void extend(size_t lo, size_t hi) {
    const int *o = orbit + (size_t)a * NC;
    for (size_t b = lo; b < hi; b++) {
        vec R[4][3][K];                                     /* R[q][c-1][x]: P_{m-c,a} at (g^-q s, x) */
        for (int c = 0; c < 3; c++) {
            float *p = P[(m - c + 2) % 3][a];
            for (int x = 0; x < K; x++) {
                float v[4];
                for (int k = 0; k < 4; k++) v[k] = p[(size_t)o[4 * b + k] * K + x];
                for (int q = 0; q < 4; q++) for (int k = 0; k < 4; k++) R[q][c][x][k] = v[(k - q + 4) & 3];
            }
        }
        for (int x = 0; x < K; x++) {
            int l = la[a * K + x];
            vec e = {0, 0, 0, 0};
            for (int q = 0; q < 4; q++)
                for (int t = l == 3 ? q : 0; t < (l == 0 ? 1 : l == 3 ? q + 1 : 4); t++) {
                    int y = from[a][t][x];
                    e += w[l][0][q][t] * R[q][0][y] + w[l][1][q][t] * R[q][1][y] + w[l][2][q][t] * R[q][2][y];
                }
            for (int k = 0; k < 4; k++) P[m % 3][a][(size_t)o[4 * b + k] * K + x] = e[k];
        }
    }
}
static void combine(size_t lo, size_t hi) {
    float *e0 = P[m % 3][0], *e1 = P[m % 3][1], *e2 = P[m % 3][2];
    double l = 1e300, s = 0;
    for (size_t i = lo * K; i < hi * K; i++) {
        float f0 = e0[i], f1 = e1[i], f2 = e2[i];
        if (report) {
            double v = (double)f0 + f1 + f2;
            if (i < K) for (int k = 0; k < ns; k++) if ((int)i == start[k]) v += base;
            s += v; if (v < l) l = v;
        }
        e0[i] = f1 + f2; e1[i] = f0 + f2; e2[i] = f0 + f1;
    }
    pthread_mutex_lock(&lock); if (l < low) low = l; sum += s; pthread_mutex_unlock(&lock);
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "rb");
    int *h = ints(f, 2), D = atoi(argv[3]);
    threads = atoi(argv[2]); NC = h[0]; ns = h[1];
    size_t n = (size_t)NC * K;
    if (9 * n * sizeof(float) > 3500000000u) { fprintf(stderr, "refused: more than 3.5 GB\n"); return 2; }
    start = ints(f, ns); cost = ints(f, 64); la = ints(f, 3 * K); ro = ints(f, 3 * K); orbit = ints(f, 3 * (size_t)NC);
    fclose(f);
    for (a = 0; a < 3; a++) for (int x = 0; x < K; x++) for (int t = 0, y = x; t < 4; t++, y = ro[a * K + y]) from[a][t][y] = x;
    double A[4] = {0}, lo = 1e-6, hi = 1;
    for (int u = 1; u < 64; u++) A[cost[u]]++;
    for (int i = 0; i < 200; i++) { double x = (lo + hi) / 2; if (2 * (A[1] * x + A[2] * x * x + A[3] * x * x * x) < 1) lo = x; else hi = x; }
    double lambda = 1 / lo, N = exp(lgamma(8) + 6 * log(3) + 2 * lgamma(25) - 6 * lgamma(5));
    for (int u = 1; u < 64; u++) {
        int v[4] = {0, u & 3, u >> 2 & 3, u >> 4};
        for (int l = 0; l < 4; l++) w[l][cost[u] - 1][v[3]][v[l]] += pow(lambda, -cost[u]);
    }
    for (int s = 0; s < 3; s++) for (a = 0; a < 3; a++) if (!(P[s][a] = calloc(n, sizeof(float)))) return 1;
    for (a = 0; a < 3; a++) for (int k = 0; k < ns; k++) P[0][a][start[k]] = 1;       /* the corner state 1 has number 0 */
    for (m = 1; m <= D; m++) {
        for (a = 0; a < 3; a++) parallel(NC / 4, 4096, extend);
        base = pow(lambda, -m); low = 1e300; sum = 0; report = m >= D - 1;
        if (argc > 4 && m == D) {
            FILE *g = fopen(argv[4], "wb");
            for (size_t i = 0; i < n; i++) {
                double v = (double)P[m % 3][0][i] + P[m % 3][1][i] + P[m % 3][2][i];
                if (i < K) for (int k = 0; k < ns; k++) if ((int)i == start[k]) v += base;
                v *= pow(lambda, m); fwrite(&v, 8, 1, g);
            }
            fclose(g);
        }
        parallel(NC, 4096, combine);
        for (a = 0; a < 3; a++) for (int k = 0; k < ns; k++) P[m % 3][a][start[k]] += base;
        if (report) printf("%d %zu %.8g %.8g\n", m, n, low * pow(lambda, m) / (N * ns / n), sum * pow(lambda, m) / (N * ns));
    }
    return 0;
}
