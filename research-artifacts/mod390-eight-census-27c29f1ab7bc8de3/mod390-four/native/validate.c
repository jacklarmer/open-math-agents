/* Direct checks for the signed displacement and the centered subset masks. */
#define main enumeration_main
#include "search.c"
#undef main

static void put(sums *row, int n) {
    row->bits[n / 64] |= 1ULL << (n % 64);
}

static int get(const sums *row, int n) {
    return (int)((row->bits[n / 64] >> (n % 64)) & 1);
}

static int equal(const sums *a, const sums *b) {
    for (int w=0; w<word_count; ++w) if (a->bits[w] != b->bits[w]) return 0;
    return 1;
}

static unsigned state = 40231937U;
static unsigned next(void) {
    state = state*1664525U+1013904223U;
    return state;
}

static int check_rotation(const sums *input, int d) {
    sums direct = *input, accelerated;
    int distinct=1;
    for (int t=0; t<mod; ++t) if (get(input,t)) {
        const int shifted=(t+d+mod)%mod;
        if (get(input,shifted)) distinct=0;
        put(&direct,shifted);
    }
    int answer=extend_sums(input,d,&accelerated);
    return answer == distinct && (!answer || equal(&direct,&accelerated));
}

static int direct_centers(int count) {
    for (int center=0; center<count; ++center) {
        unsigned char seen[mod]={0};
        for (int subset=0; subset<(1<<count); ++subset) if (!((subset>>center)&1)) {
            int sum=0;
            for (int j=0; j<count; ++j) if ((subset>>j)&1)
                sum=(sum+mod+points[j]-points[center])%mod;
            if (seen[sum]) return 0;
            seen[sum]=1;
        }
    }
    return 1;
}

static int incremental_centers(int count) {
    sums rows[total_points]={{{1}}};
    for (int length=1; length<count; ++length) {
        sums fresh[total_points];
        if (!extend_points(rows,length,points[length],fresh)) return 0;
        for (int i=0; i<=length; ++i) rows[i]=fresh[i];
    }
    return 1;
}

int main(void) {
    unsigned long long rotations=0;
    for (int t=0; t<mod; ++t) {
        sums one={{0}}; put(&one,t);
        for (int d=1-mod; d<mod; ++d) {
            if (!check_rotation(&one,d)) return 1;
            ++rotations;
        }
    }
    for (int trial=0; trial<2000; ++trial) {
        sums mask={{0}};
        int cnt=2+(int)(next()%32);
        for (int i=0; i<cnt; ++i) put(&mask,(int)(next()%mod));
        for (int d=1-mod; d<mod; ++d) {
            if (!check_rotation(&mask,d)) return 2;
            ++rotations;
        }
    }
    int successful=0, rejected=0;
    for (int trial=0; trial<25000; ++trial) {
        const int length=3+trial%7;
        points[0]=0; points[1]=3;
        for (int i=2; i<length; ++i) {
            int b;
            for (;;) {
                b=(int)(next()%mod);
                int j=0; while (j<i && points[j]!=b) ++j;
                if (j==i) break;
            }
            points[i]=b;
        }
        const int answer=direct_centers(length);
        if (incremental_centers(length)!=answer) return 3;
        if (answer) ++successful; else ++rejected;
    }
    printf("{\"signedRotations\":%llu,\"directCenteredChecks\":%d,\"positive\":%d,\"negative\":%d}\n",rotations,successful+rejected,successful,rejected);
    return !(successful && rejected);
}
