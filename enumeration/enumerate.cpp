// Independent exhaustive check in Z/110. Build with any C++11 compiler.
// This declaration also supports minimal C++ toolchains without stdio headers.
extern "C" int printf(const char*, ...);

constexpr int modulus = 110;
constexpr int point_count = 6;
constexpr int subset_count = 1 << (point_count - 1);

// Entry m is the sum of the five centered points whose bits are set in m.
// Reject this center as soon as two DISTINCT subset masks have the same sum.
bool distinct_subsets(const int points[point_count], int center, int sums[subset_count]) {
    bool seen[modulus] = {};
    seen[0] = true;
    sums[0] = 0;
    int size = 1;
    for (int j = 0; j < point_count; ++j) {
        if (j == center) continue;
        const int increment = (points[j] - points[center] + modulus) % modulus;
        for (int mask = 0; mask < size; ++mask) {
            int value = (sums[mask] + increment) % modulus;
            if (seen[value]) return false;
            seen[value] = true;
            sums[mask + size] = value;
        }
        size *= 2;
    }
    return true;
}

int main() {
    unsigned total = 0, distinct = 0, full = 0;
    unsigned first_full[point_count] = {};
    for (int a = 2; a < modulus - 3; ++a)
    for (int b = a + 1; b < modulus - 2; ++b)
    for (int c = b + 1; c < modulus - 1; ++c)
    for (int d = c + 1; d < modulus; ++d) {
        ++total;
        const int points[point_count] = {0, 1, a, b, c, d};
        int sums[point_count][subset_count];
        bool collision = false;
        for (int i = 0; i < point_count; ++i) {
            if (!distinct_subsets(points, i, sums[i])) {
                collision = true;
                break;
            }
        }
        if (collision) continue;
        ++distinct;
        // Ordinary pair differences of subset sums at the SAME center.
        bool covered[modulus] = {};
        unsigned coverage = 0;
        for (int i = 0; i < point_count; ++i) {
            for (int x : sums[i]) {
                for (int y : sums[i]) {
                    int value = (x - y + modulus) % modulus;
                    if (!covered[value]) {
                        covered[value] = true;
                        ++coverage;
                    }
                }
            }
            if (coverage == modulus) {
                ++full;
                ++first_full[i];
                break;
            }
        }
    }
    printf("{\"modulus\":110,\"anchors\":[0,1],\"enumerated\":%u,"
           "\"collisionFreeAtAllSixCenters\":%u,\"coverAll110Differences\":%u,"
           "\"firstFullAfterCenter\":[%u,%u,%u,%u,%u,%u]}\n",
           total, distinct, full, first_full[0], first_full[1], first_full[2],
           first_full[3], first_full[4], first_full[5]);
    return (total == 5359095 && distinct == 54084 && full == distinct) ? 0 : 1;
}
