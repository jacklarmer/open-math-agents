/* Enumerate maximal widths of ((n+k)!)^2 | (2n)! by Kummer carries. */
typedef __SIZE_TYPE__ size_t;
extern void *calloc(size_t, size_t);
extern void free(void *);
extern unsigned long strtoul(const char *, char **, int);
extern int printf(const char *, ...);
extern int putchar(int);

enum { max_width = 14 };

static unsigned central_valuation(unsigned n, unsigned p) {
    unsigned carry = 0, valuation = 0;
    while (n || carry) {
        unsigned digit = n % p;
        carry = (2 * digit + carry >= p);
        valuation += carry;
        n /= p;
    }
    return valuation;
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    unsigned limit = (unsigned)strtoul(argv[1], 0, 10);
    if (limit < 1 || limit > 500000000) return 1;
    unsigned last = limit + max_width;
    unsigned short *factor = calloc((size_t)last + 1, sizeof *factor);
    if (!factor) return 2;
    for (unsigned p = 2; p <= last / p; ++p)
        if (!factor[p])
            for (unsigned m = p * p; m <= last; m += p)
                if (!factor[m]) factor[m] = p;
    unsigned long long counts[max_width + 1] = {0};
    for (unsigned n = 1; n <= limit; ++n) {
        unsigned remaining[max_width + 1] = {0}, seen[max_width + 1] = {0};
        unsigned width = 0;
        for (unsigned k = 1; k <= max_width; ++k) {
            unsigned m = n + k;
            int ok = 1;
            while (m > 1) {
                unsigned p = factor[m] ? factor[m] : m;
                unsigned power = 0;
                do { m /= p; ++power; } while (m % p == 0);
                /* Larger primes occur in at most one of the successor integers. */
                unsigned budget;
                if (p <= max_width && seen[p]) {
                    budget = remaining[p];
                } else {
                    budget = central_valuation(n, p);
                }
                if (2 * power > budget) { ok = 0; break; }
                if (p <= max_width) {
                    seen[p] = 1;
                    remaining[p] = budget - 2 * power;
                }
            }
            if (!ok) break;
            width = k;
            ++counts[k];
        }
        if (width >= 5) printf("w %u %u\n", n, width);
        if (n == 1000000 || n == limit) {
            printf("c %u", n);
            for (unsigned i = 1; i <= max_width; ++i) printf(" %llu", counts[i]);
            putchar('\n');
        }
    }
    free(factor);
    return 0;
}
