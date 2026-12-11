/* Independent exact count at widths >= 4. Sieve a necessary smoothness bound,
   then test v_p((2n)!) >= 2v_p((n+k)!) directly using Legendre's formula. */
typedef __SIZE_TYPE__ size_t;
extern void *calloc(size_t, size_t);
extern void free(void *);
extern unsigned long strtoul(const char *, char **, int);
extern int printf(const char *, ...);

static unsigned fact_valuation(unsigned n, unsigned p) {
    unsigned v = 0;
    while ((n /= p) > 0) v += n;
    return v;
}

static int compatible(unsigned n, unsigned k, unsigned p) {
    return fact_valuation(2*n, p) >= 2*fact_valuation(n+k, p);
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    unsigned limit = strtoul(argv[1], 0, 10);
    if (!limit || limit > 500000000) return 1;
    unsigned last = limit + 14;
    unsigned char *composite = calloc((size_t)last+1, 1);
    unsigned char *obstruction = calloc((size_t)last+1, 1);
    unsigned *small_primes = calloc(65536, sizeof(unsigned));
    if (!composite || !obstruction || !small_primes) return 2;
    unsigned used = 0;
    for (unsigned p = 2; p <= last; ++p) {
        if (composite[p]) continue;
        if (p <= last/p) {
            small_primes[used++] = p;
            for (unsigned m = p*p; m <= last; m += p) composite[m] = 1;
        }
        /* A divisor p with p^2 > 2m prevents a square-window ending at m
           or beyond and starting before m, since B(n) contains at most one p. */
        unsigned long long bound = ((unsigned long long)p*p-1)/2;
        unsigned end = bound < last ? (unsigned)bound : last;
        for (unsigned m = p; m <= end; m += p) obstruction[m] = 1;
    }
    free(composite);
    unsigned counts[15] = {0};
    for (unsigned n=1; n<=limit; ++n) {
        if (obstruction[n+1] || obstruction[n+2] || obstruction[n+3] || obstruction[n+4])
            continue;
        unsigned width = 0;
        for (unsigned k=1; k<=14; ++k) {
            if (obstruction[n+k]) break;
            unsigned m = n+k;
            int ok = 1;
            /* Only primes dividing this newly appended integer can turn an
               already valid window into an invalid one. */
            for (unsigned i=0; i<used && small_primes[i]<=m/small_primes[i]; ++i) {
                unsigned p=small_primes[i];
                if (m % p) continue;
                if (!compatible(n,k,p)) { ok = 0; break; }
                do {m /= p;} while (m % p == 0);
            }
            if (!ok || (m>1 && !compatible(n,k,m))) break;
            width = k;
            if (k>=4) ++counts[k];
        }
        if (width>=5) printf("w %u %u\n",n,width);
    }
    for (unsigned i=4; i<=14; ++i) printf("count %u %u\n",i,counts[i]);
    free(obstruction);
    free(small_primes);
    return 0;
}
