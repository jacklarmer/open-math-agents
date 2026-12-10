/* Reuse the checked positive-subset-sum update, and enumerate every set
   once directly from {0,3}, including the case in which all points are
   multiples of three. */
#define main triple_census_main
#include "../triples.c"
#undef main

static void list_eight(int size, const sums old[], const int choices[], int length) {
    for (int i = 0; i + (8-size) <= length; ++i) {
        const int x = choices[i];
        sums next[8];
        if (!append_point(old, size, x, next)) continue;
        points[size] = x;
        if (size+1 == 8) {
            for (int j = 0; j < 8; ++j) printf("%s%d", j ? " " : "", points[j]);
            printf("\n");
        } else {
            int remaining[mod], n = 0;
            for (int j = i+1; j < length; ++j) {
                if (compatible[x][choices[j]]) remaining[n++] = choices[j];
            }
            list_eight(size+1, next, remaining, n);
        }
    }
}

int main(void) {
    for (int a = 0; a < mod; ++a) for (int x = 0; x < mod; ++x) {
        const int d = a > x ? a-x : x-a;
        compatible[a][x] = a != x && (d%2 == 0 || d%3 == 0 || d%7 == 0 || d%11 == 0);
    }
    points[0] = 0;
    points[1] = 3;
    sums empty = {{1}}, pair[2];
    if (!append_sum(&empty, 3, &pair[0]) || !append_sum(&empty, -3, &pair[1])) return 2;
    int choices[mod], n = 0;
    for (int x = 0; x < mod; ++x)
        if (compatible[0][x] && compatible[3][x]) choices[n++] = x;
    list_eight(2, pair, choices, n);
    return 0;
}
