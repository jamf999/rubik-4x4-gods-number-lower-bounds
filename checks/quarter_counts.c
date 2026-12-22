/* Words per corner state of the 4x4x4 cube, in exact integers, for single-slice quarter turns (and, as a
   check, for BTM and SSTM).

   usage: quarter_counts METRIC DMAX      METRIC = SSTM-q, SSTM or BTM

   Independent of paper/checks: the corner states are found by a breadth-first search on the images of seven
   reference stickers (no ranking), words are extended on the LEFT, and the syllable costs come from closed
   formulas or a relaxation, not from the tables of the paper.  Integers have three limbs of 56 bits.

   Memory: NC*(12 history + 3 + 2)*24 bytes + 3 transition tables + hash = about 1.7 GB; the program refuses to
   start if that estimate exceeds 3 GB. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <dispatch/dispatch.h>
#define CHUNKS 120
#define FOR_STATES(s) dispatch_apply(CHUNKS, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^(size_t k_) { \
    for (uint32_t s = (uint32_t)(k_ * NC / CHUNKS); s < (uint32_t)((k_ + 1) * NC / CHUNKS); s++)
#define END_STATES })

#define NC 3674160
#define MASK ((1ULL << 56) - 1)
typedef struct { uint64_t l[3]; } num;
typedef unsigned __int128 u128;

static void die(const char *s) { fprintf(stderr, "FAILED: %s\n", s); exit(1); }
static void carry(num *x) {
    x->l[1] += x->l[0] >> 56; x->l[0] &= MASK;
    x->l[2] += x->l[1] >> 56; x->l[1] &= MASK;
    if (x->l[2] >> 56) die("overflow");
}
static int cmp(const num *a, const num *b) {
    for (int i = 2; i >= 0; i--) if (a->l[i] != b->l[i]) return a->l[i] < b->l[i] ? -1 : 1;
    return 0;
}
static void print(const num *x) {                       /* decimal, by repeated division */
    num y = *x; char s[64]; int n = 0;
    do {
        uint64_t r = 0;
        for (int i = 2; i >= 0; i--) { u128 t = ((u128)r << 56) | y.l[i]; y.l[i] = (uint64_t)(t / 10); r = (uint64_t)(t % 10); }
        s[n++] = (char)('0' + r);
    } while (y.l[0] | y.l[1] | y.l[2]);
    while (n) putchar(s[--n]);
}
static double dbl(const num *x) { return ((double)x->l[2] * 72057594037927936.0 + (double)x->l[1]) * 72057594037927936.0 + (double)x->l[0]; }

/* ---------- syllables: v = (v1,v2,v3) stands for r1^v1 r2^v2 r3^v3; layer 0 is brought back to 0 by a rotation */
static int Aq[4][8], top;
static void syllables(const char *metric) {
    int cost[64];
    if (!strcmp(metric, "SSTM-q")) {                    /* every layer separately, best common shift t */
        const int d[4] = {0, 1, 2, 1};
        for (int v = 0; v < 64; v++) {
            cost[v] = 99;
            for (int t = 0; t < 4; t++) {
                int c = d[t] + d[(v / 16 + t) % 4] + d[(v / 4 % 4 + t) % 4] + d[(v % 4 + t) % 4];
                if (c < cost[v]) cost[v] = c;
            }
        }
    } else {                                            /* relaxation over the allowed blocks, three angles */
        int btm = !strcmp(metric, "BTM");
        if (!btm && strcmp(metric, "SSTM")) die("metric");
        for (int v = 0; v < 64; v++) cost[v] = v ? 99 : 0;
        for (int round = 0; round < 8; round++)
            for (int v = 0; v < 64; v++)
                for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) for (int t = 1; t < 4; t++) {
                    if ((i == 0 && j == 3) || (!btm && i != j)) continue;
                    int e[4]; for (int l = 0; l < 4; l++) e[l] = (i <= l && l <= j) ? t : 0;
                    int w1 = (v / 16 + e[1] - e[0] + 4) % 4, w2 = (v / 4 % 4 + e[2] - e[0] + 4) % 4, w3 = (v % 4 + e[3] - e[0] + 4) % 4;
                    int w = 16 * w1 + 4 * w2 + w3;
                    if (cost[v] + 1 < cost[w]) cost[w] = cost[v] + 1;
                }
    }
    memset(Aq, 0, sizeof Aq); top = 0;
    for (int v = 1; v < 64; v++) { Aq[v % 4][cost[v]]++; if (cost[v] > top) top = cost[v]; }
    printf("%s: syllables by corner action q (rows) and cost 1..%d:", metric, top);
    for (int q = 0; q < 4; q++) { printf("  [%d]", q); for (int c = 1; c <= top; c++) printf(" %d", Aq[q][c]); }
    puts("");
}

/* ---------- corner states */
static int stick[24][6];                                /* corner position (3 coords 0/1) and outward normal (axis, sign) */
static uint8_t gam[3][24];                              /* the turn of the layer 3 about each axis on the 24 stickers */
static uint32_t *next_[3];                              /* next_[a][s] = number of gamma_a * s */
static uint64_t *keys;
static uint32_t *slot;                                  /* hash table */
#define HB 23
static uint32_t find(uint64_t k, uint32_t *count, int insert) {
    uint64_t h = (k * 0x9E3779B97F4A7C15ULL) >> (64 - HB);
    while (slot[h]) { if (keys[slot[h] - 1] == k) return slot[h] - 1; h = (h + 1) & ((1u << HB) - 1); }
    if (!insert) die("unknown state");
    if (*count >= NC) die("too many states");
    keys[*count] = k; slot[h] = ++*count; return *count - 1;
}
static void corners(void) {
    int n = 0;
    for (int c = 0; c < 8; c++) for (int a = 0; a < 3; a++) {
        stick[n][0] = c >> 2 & 1; stick[n][1] = c >> 1 & 1; stick[n][2] = c & 1; stick[n][3] = a; n++;
    }
    for (int a = 0; a < 3; a++) for (int s = 0; s < 24; s++) {
        int p[3] = {stick[s][0], stick[s][1], stick[s][2]}, ax = stick[s][3], b = (a + 1) % 3, c = (a + 2) % 3;
        if (p[a] != 1) { gam[a][s] = (uint8_t)s; continue; }
        int q[3]; q[a] = p[a]; q[b] = 1 - p[c]; q[c] = p[b];            /* rotation about a: (b,c) -> (-c,b) */
        int nx = ax == a ? a : ax == b ? c : b;                         /* and the normals with it */
        gam[a][s] = (uint8_t)(3 * (4 * q[0] + 2 * q[1] + q[2]) + nx);
    }
    keys = malloc(NC * sizeof *keys); slot = calloc(1u << HB, sizeof *slot);
    for (int a = 0; a < 3; a++) next_[a] = malloc(NC * sizeof(uint32_t));
    uint32_t count = 0; uint64_t id = 0;
    for (int i = 0; i < 7; i++) id |= (uint64_t)(3 * (i + 1)) << (5 * i);   /* images of the sticker 3c of the corners c = 1..7 */
    find(id, &count, 1);
    for (uint32_t s = 0; s < count; s++) for (int a = 0; a < 3; a++) {
        uint64_t k = keys[s], r = 0;
        for (int i = 0; i < 7; i++) r |= (uint64_t)gam[a][k >> (5 * i) & 31] << (5 * i);
        next_[a][s] = find(r, &count, 1);
    }
    if (count != NC) die("number of corner states");
    free(slot);
}
static int corner_sign(uint64_t k) {
    int p[7], s = 1;
    for (int i = 0; i < 7; i++) p[i] = (int)(k >> (5 * i) & 31) / 3;
    for (int i = 0; i < 7; i++) for (int j = i + 1; j < 7; j++) if (p[i] > p[j]) s = -s;
    return s;
}

int main(int argc, char **argv) {
    if (argc != 3) die("usage: quarter_counts METRIC DMAX");
    int dmax = atoi(argv[2]), quarter = !strcmp(argv[1], "SSTM-q");
    double gb = (double)NC * ((4 * 3 + 3 + 2) * sizeof(num) + 3 * 4 + 8) / 1e9;
    fprintf(stderr, "memory needed: about %.2f GB\n", gb);
    if (gb > 3.0) die("too much memory");
    syllables(argv[1]); corners();
    printf("corner states: %d, all reached\n", NC);
    num *P[4][3], *E[3], *cum[2];                       /* P[c-1][a] = P_{m-c,a}; cum[parity of the cost] */
    for (int c = 0; c < 4; c++) for (int a = 0; a < 3; a++) P[c][a] = calloc(NC, sizeof(num));
    for (int a = 0; a < 3; a++) { E[a] = calloc(NC, sizeof(num)); P[0][a][0].l[0] = 1; }
    for (int e = 0; e < 2; e++) cum[e] = calloc(NC, sizeof(num));
    cum[0][0].l[0] = 1;
    /* F = (24!)^2/24^6 and F/2 */
    num F = {{0, 0, 0}}; { const char *f = "2014391545704297545527166474649600000000"; for (; *f; f++) { F.l[0] = F.l[0] * 10 + (uint64_t)(*f - '0'); F.l[1] *= 10; F.l[2] *= 10; carry(&F); } }
    num H = F; H.l[1] |= (H.l[2] & 1) << 56; H.l[2] >>= 1; H.l[0] |= (H.l[1] & 1) << 56; H.l[1] >>= 1; if (H.l[0] & 1) die("F odd"); H.l[0] >>= 1;
    for (int m = 1; m <= dmax; m++) {
        for (int a = 0; a < 3; a++) {
            const uint32_t *t = next_[a];
            num *Ea = E[a]; num *Pa[4] = {P[0][a], P[1][a], P[2][a], P[3][a]}; num **Pp = Pa;
            FOR_STATES(s) {                             /* E(s) = sum A[q][c] P_{m-c,a}(gamma^-q s) */
                uint32_t s1 = t[s], s2 = t[s1], s3 = t[s2];
                const uint32_t from[4] = {s, s3, s2, s1};
                num x = {{0, 0, 0}};
                for (int q = 0; q < 4; q++) for (int c = 1; c <= top; c++) if (Aq[q][c]) {
                    const num *y = &Pp[c - 1][from[q]];
                    for (int i = 0; i < 3; i++) x.l[i] += (uint64_t)Aq[q][c] * y->l[i];
                }
                carry(&x); Ea[s] = x;
            } END_STATES;
        }
        num *old[3] = {P[3][0], P[3][1], P[3][2]};
        for (int c = 3; c > 0; c--) for (int a = 0; a < 3; a++) P[c][a] = P[c - 1][a];
        for (int a = 0; a < 3; a++) P[0][a] = old[a];
        num *E0[3] = {E[0], E[1], E[2]}, *Q0[3] = {P[0][0], P[0][1], P[0][2]}, **Ep = E0, **Qp = Q0, *C = cum[m & 1];
        FOR_STATES(s) {
            for (int a = 0; a < 3; a++) {
                num x; for (int i = 0; i < 3; i++) x.l[i] = Ep[(a + 1) % 3][s].l[i] + Ep[(a + 2) % 3][s].l[i];
                carry(&x); Qp[a][s] = x;
            }
            num *w = &C[s];
            for (int i = 0; i < 3; i++) w->l[i] += Ep[0][s].l[i] + Ep[1][s].l[i] + Ep[2][s].l[i];
            carry(w);
        } END_STATES;
        if (m < dmax - 2) continue;
        /* report: quarter turns -> words with the parity of m against F/2; otherwise all words against F */
        num best = {{~0ULL, ~0ULL, ~0ULL}}, tot = {{0, 0, 0}}; uint32_t states = 0, below = 0, arg = 0;
        const num *cap = quarter ? &H : &F;
        for (uint32_t s = 0; s < NC; s++) {
            num x = cum[m & 1][s];
            if (!quarter) { for (int i = 0; i < 3; i++) x.l[i] += cum[!(m & 1)][s].l[i]; carry(&x); }
            int c = cmp(&x, &best);
            if (c < 0) { best = x; states = 1; arg = s; } else if (c == 0) states++;
            if (cmp(&x, cap) < 0) below++;
            for (int i = 0; i < 3; i++) tot.l[i] += x.l[i];
            carry(&tot);
        }
        printf("\n%s, %s of cost <= %d\n  total over all corner states  ", argv[1], quarter ? (m & 1 ? "words of odd cost" : "words of even cost") : "words", m); print(&tot);
        printf("\n  minimum over corner states    "); print(&best);
        printf("   at %u states\n  positions to be covered       ", states); print(cap);
        printf("   (%s)\n  ratio                         %.6f\n  states with ratio < 1         %u\n", quarter ? "F/2" : "F", dbl(&best) / dbl(cap), below);
        printf("  first least-hit state         corner sign %+d, corner i goes to:", corner_sign(keys[arg]));
        for (int i = 0; i < 7; i++) printf(" %d.%d", (int)(keys[arg] >> (5 * i) & 31) / 3, (int)(keys[arg] >> (5 * i) & 31) % 3);
        puts(""); fflush(stdout);
    }
    return 0;
}
