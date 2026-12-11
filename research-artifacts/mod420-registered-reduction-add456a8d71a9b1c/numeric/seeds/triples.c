/* Positive centered subset-sum census for fixed triples {0,3,b} in Z/420.
   The six additional points are ordered among themselves; they are free
   to precede b numerically and may be inside or outside the class 0 mod 3. */
extern int printf(const char *, ...);
extern int atoi(const char *);

enum { mod=420, words=(mod+63)/64, target=9 };
typedef unsigned long long word;
typedef struct { word bits[words]; } sums;
static int points[target];
static unsigned char compatible[mod][mod];
static word tried[target+1], accepted[target+1][target+1];

/* Rotate the old positive-sum support by delta, rejecting an intersection
   before joining. The final physical word contains only mod % 64 residues. */
static int append_sum(const sums *old, int delta, sums *next) {
    if (delta < 0) delta += mod;
    const int q=delta/64, r=delta%64, back=(mod-delta)/64, rem=(mod-delta)%64;
    for (int i=0; i<words; ++i) {
        const int lo=i-q, hi=i+back;
        word shifted=0;
        if (lo>=0) shifted |= old->bits[lo]<<r;
        if (r && lo>=1) shifted |= old->bits[lo-1]>>(64-r);
        if (hi<words) shifted |= old->bits[hi]>>rem;
        if (rem && hi+1<words) shifted |= old->bits[hi+1]<<(64-rem);
        if (i==words-1) shifted &= (1ULL<<(mod%64))-1;
        if (old->bits[i] & shifted) return 0;
        next->bits[i]=old->bits[i] | shifted;
    }
    return 1;
}

static int append_point(const sums old[], int size, int x, sums next[]) {
    for (int i=0; i<size; ++i)
        if (!append_sum(&old[i],x-points[i],&next[i])) return 0;
    sums new_center={{1}};
    for (int i=0; i<size; ++i) {
        sums step;
        if (!append_sum(&new_center,points[i]-x,&step)) return 0;
        new_center=step;
    }
    next[size]=new_center;
    return 1;
}

static void search(int size, int outside, const sums old[], const int choices[], int length) {
    for (int i=0; i<length; ++i) {
        const int x=choices[i];
        sums next[target];
        ++tried[size+1];
        if (!append_point(old,size,x,next)) continue;
        const int new_outside=outside+(x%3!=0);
        ++accepted[size+1][new_outside];
        points[size]=x;
        if (size+1==target) {
            printf("survivor");
            for (int k=0; k<target; ++k) printf(" %d",points[k]);
            printf("\n");
            continue;
        }
        int remaining[mod], n=0;
        for (int j=i+1; j<length; ++j)
            if (compatible[x][choices[j]]) remaining[n++]=choices[j];
        search(size+1,new_outside,next,remaining,n);
    }
}

int main(int argc, char **argv) {
    if (argc!=2) return 2;
    const int b=atoi(argv[1]);
    if (b<0 || b>=mod || b%3==0) return 2;
    for (int a=0; a<mod; ++a) for (int x=0; x<mod; ++x) {
        const int d=a>x?a-x:x-a;
        compatible[a][x]=(a!=x) && (d%2==0 || d%3==0 || d%7==0 || d%5==0);
    }
    if (!compatible[0][b] || !compatible[3][b]) return 2;
    points[0]=0;
    points[1]=3;
    points[2]=b;
    sums empty={{1}}, pair[2], triple[3];
    if (!append_sum(&empty,3,&pair[0]) || !append_sum(&empty,-3,&pair[1])) return 3;
    int choices[mod], count=0;
    for (int x=0; x<mod; ++x)
        if (compatible[0][x] && compatible[3][x] && compatible[b][x]) choices[count++]=x;
    const int valid=append_point(pair,2,b,triple);
    if (valid) search(3,1,triple,choices,count);
    printf("{\"b\":%d,\"initialCandidates\":%d,\"tripleUnique\":%d,\"tried\":[",b,count,valid);
    for (int i=4; i<=target; ++i) printf("%s%llu",i==4?"":",",tried[i]);
    printf("],\"acceptedByOutsiders\":[");
    for (int i=4; i<=target; ++i) {
        printf("%s[",i==4?"":",");
        for (int j=0; j<=7; ++j) printf("%s%llu",j?",":"",accepted[i][j]);
        printf("]");
    }
    printf("]}\n");
    return 0;
}
