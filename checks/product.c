/* Words of cost <= m, counted over the classes of a product partition X x Y.   (Table 11; called by partitions.py)

   usage: product FILE THREADS D [DUMP]

   FILE holds 32-bit integers: nx, ny, the class of the solved position in X, the number of such classes in Y and the
   classes themselves; the costs of the 64 syllables v(1) + 4 v(2) + 16 v(3); and for X and Y and each turn r_{a,l}
   (a = 0,1,2; l = 1,2,3) the permutation of the classes.  A new syllable is put in front of the word, so all pieces
   are moved by it.  P[m%3][a] is the number of words of cost <= m that do not end in V_a, divided by lambda^m, in
   single precision.  Only non-negative numbers are added, so the relative error is below 2e-4.                     */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "parallel.h"
static int nx, ny, solved, ns, *start, cost[64], *Y[3][64], *member[3], *first[3], orbits[3], minus[64][64], a, m, report;
static unsigned char *at[3];                                /* at[a][64 o + u]: the syllable u leads from the first class z[0] of the orbit o to z[at] */
static float *P[3][3], w[4], base;
static double low, sum;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static void *need(size_t bytes) { void *p = calloc(bytes, 1); if (!p) { fprintf(stderr, "out of memory\n"); exit(1); } return p; }
static int *ints(FILE *f, size_t n) { int *p = need(4 * n); if (fread(p, 4, n, f) != n) { fprintf(stderr, "bad file\n"); exit(1); } return p; }

static void extend(size_t lo, size_t hi) {                  /* E_{m,a} for the orbits lo..hi-1 of V_a on X, in place of P_{m-3,a} */
    float *buffer = malloc(64 * sizeof(float) * ny);
    for (size_t o = lo; o < hi; o++) {
        const int *z = member[a] + first[a][o], k = first[a][o + 1] - first[a][o];
        const unsigned char *t = at[a] + 64 * o;
        int by[64];                                         /* by[i]: a syllable that leads from z[0] to z[i] */
        for (int u = 0; u < 64; u++) by[t[u]] = u;
        if (ny == 1) {
            float p[4][64];
            for (int c = 1; c < 4; c++) for (int i = 0; i < k; i++) p[c][i] = w[c] * P[(m - c + 3) % 3][a][z[i]];
            for (int i = 0; i < k; i++) {                   /* u leads to z[i] from the class that by[i] - u leads to from z[0] */
                float e = 0;
                for (int u = 1; u < 64; u++) e += p[cost[u]][t[minus[by[i]][u]]];
                P[m % 3][a][z[i]] = e;
            }
            continue;
        }
        memset(buffer, 0, sizeof(float) * ny * k);
        for (int i = 0; i < k; i++) {
            float *e = buffer + (size_t)i * ny;
            for (int u = 1; u < 64; u++) {
                const int c = cost[u], *g = Y[a][u];
                const float *p = P[(m - c + 3) % 3][a] + (size_t)z[t[minus[by[i]][u]]] * ny, f = w[c];
                for (int y = 0; y < ny; y++) e[y] += f * p[g[y]];
            }
        }
        for (int i = 0; i < k; i++) memcpy(P[m % 3][a] + (size_t)z[i] * ny, buffer + (size_t)i * ny, sizeof(float) * ny);
    }
    free(buffer);
}
static void combine(size_t lo, size_t hi) {                 /* W_m = 1 + sum of E_{m,a};  P_{m,a} = 1 + sum of E_{m,b}, b != a */
    float *e0 = P[m % 3][0], *e1 = P[m % 3][1], *e2 = P[m % 3][2];
    double l = 1e300, s = 0;
    for (size_t x = lo; x < hi; x++)
        for (size_t i = x * ny; i < (x + 1) * ny; i++) {
            float f0 = e0[i], f1 = e1[i], f2 = e2[i];
            if (report) {
                double v = (double)f0 + f1 + f2;
                if ((int)x == solved) for (int k = 0; k < ns; k++) if (i == x * ny + start[k]) v += base;
                s += v; if (v < l) l = v;
            }
            e0[i] = f1 + f2; e1[i] = f0 + f2; e2[i] = f0 + f1;
        }
    pthread_mutex_lock(&lock); if (l < low) low = l; sum += s; pthread_mutex_unlock(&lock);
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "rb");
    int *h = ints(f, 4), D = atoi(argv[3]);
    threads = atoi(argv[2]); nx = h[0]; ny = h[1]; solved = h[2]; ns = h[3]; start = ints(f, ns);
    memcpy(cost, ints(f, 64), sizeof cost);
    size_t n = (size_t)nx * ny;
    if (9 * n * sizeof(float) > 2500000000u) { fprintf(stderr, "refused: more than 2.5 GB\n"); return 2; }
    int *X[3][3];
    for (a = 0; a < 3; a++) for (int l = 0; l < 3; l++) X[a][l] = ints(f, nx);
    for (a = 0; a < 3; a++) {                               /* Y[a][u][y]: class from which the syllable u leads to y */
        int *b[3][4];
        for (int l = 0; l < 3; l++) {
            int *g = ints(f, ny);
            for (int k = 0; k < 4; k++) b[l][k] = need(4 * (size_t)ny);
            for (int y = 0; y < ny; y++) for (int k = 0, t = y; k < 4; k++, t = g[t]) b[l][k][t] = y;
            free(g);
        }
        for (int u = 0; u < 64; u++) {
            Y[a][u] = need(4 * (size_t)ny);
            for (int y = 0; y < ny; y++) Y[a][u][y] = b[0][u & 3][b[1][u >> 2 & 3][b[2][u >> 4][y]]];
        }
    }
    fclose(f);
    for (int u = 0; u < 64; u++) for (int v = 0; v < 64; v++)
        minus[u][v] = ((u & 3) - (v & 3) + 4) % 4 + 4 * (((u >> 2 & 3) - (v >> 2 & 3) + 4) % 4) + 16 * (((u >> 4) - (v >> 4) + 4) % 4);
    char *seen = need(nx);
    for (a = 0; a < 3; a++) {                               /* the orbits of V_a on X */
        member[a] = need(4 * (size_t)nx); first[a] = need(4 * ((size_t)nx + 1));
        memset(seen, 0, nx);
        for (int x = 0; x < nx; x++) if (!seen[x]) {
            int *z = member[a] + first[a][orbits[a]], k = 0;
            if (orbits[a] % 4096 == 0 && !(at[a] = realloc(at[a], 64 * ((size_t)orbits[a] + 4096)))) return 1;
            for (int u = 0; u < 64; u++) {
                int y = x, i = 0;
                for (int j = 0; j < (u & 3); j++) y = X[a][0][y];
                for (int j = 0; j < (u >> 2 & 3); j++) y = X[a][1][y];
                for (int j = 0; j < u >> 4; j++) y = X[a][2][y];
                while (i < k && z[i] != y) i++;
                if (i == k) { z[k++] = y; seen[y] = 1; }
                at[a][64 * (size_t)orbits[a] + u] = i;
            }
            first[a][orbits[a] + 1] = first[a][orbits[a]] + k;
            orbits[a]++;
        }
    }
    double A[4] = {0}, lo = 1e-6, hi = 1;                   /* the axis polynomial and its growth rate lambda */
    for (int u = 1; u < 64; u++) A[cost[u]]++;
    for (int i = 0; i < 200; i++) { double x = (lo + hi) / 2; if (2 * (A[1] * x + A[2] * x * x + A[3] * x * x * x) < 1) lo = x; else hi = x; }
    double lambda = 1 / lo, N = exp(lgamma(8) + 6 * log(3) + 2 * lgamma(25) - 6 * lgamma(5));
    for (int c = 1; c < 4; c++) w[c] = pow(lambda, -c);
    for (int s = 0; s < 3; s++) for (a = 0; a < 3; a++) P[s][a] = need(n * sizeof(float));
    for (a = 0; a < 3; a++) for (int k = 0; k < ns; k++) P[0][a][(size_t)solved * ny + start[k]] = 1;
    for (m = 1; m <= D; m++) {
        for (a = 0; a < 3; a++) parallel(orbits[a], 1 + orbits[a] / 512, extend);
        base = pow(lambda, -m); low = 1e300; sum = 0; report = m >= D - 1;
        if (argc > 4 && m == D) {
            FILE *g = fopen(argv[4], "wb");
            for (size_t i = 0; i < n; i++) {
                double v = (double)P[m % 3][0][i] + P[m % 3][1][i] + P[m % 3][2][i];
                for (int k = 0; k < ns; k++) if (i == (size_t)solved * ny + start[k]) v += base;
                v *= pow(lambda, m); fwrite(&v, 8, 1, g);
            }
            fclose(g);
        }
        parallel(nx, 1 + nx / 512, combine);
        for (a = 0; a < 3; a++) for (int k = 0; k < ns; k++) P[m % 3][a][(size_t)solved * ny + start[k]] += base;
        /* a class has N ns/n positions */
        if (report) printf("%d %zu %.8g %.8g\n", m, n, low * pow(lambda, m) / (N * ns / n), sum * pow(lambda, m) / (N * ns));
    }
    return 0;
}
