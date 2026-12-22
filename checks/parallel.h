/* parallel(n, chunk, f) calls f(i, j) on ranges [i, j) that cover 0..n-1, in `threads` threads. */
#include <pthread.h>
#include <stddef.h>
static int threads = 1;
static size_t par_n, par_chunk, par_next;
static void (*par_f)(size_t, size_t);
static void *par_run(void *unused) {
    size_t i;
    while ((i = __atomic_fetch_add(&par_next, par_chunk, __ATOMIC_RELAXED)) < par_n)
        par_f(i, i + par_chunk < par_n ? i + par_chunk : par_n);
    return unused;
}
static void parallel(size_t n, size_t chunk, void (*f)(size_t, size_t)) {
    pthread_t t[64];
    par_n = n; par_chunk = chunk; par_next = 0; par_f = f;
    for (int i = 1; i < threads; i++) pthread_create(&t[i], 0, par_run, 0);
    par_run(0);
    for (int i = 1; i < threads; i++) pthread_join(t[i], 0);
}
