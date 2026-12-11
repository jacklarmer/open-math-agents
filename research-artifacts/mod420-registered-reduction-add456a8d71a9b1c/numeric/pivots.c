/* Scan size-nine sets in Z/420 with marked pair {0,g}. Set earliest=1 to
   exclude all smaller odd pair-gcd classes. Every surviving set is printed. */
extern int printf(const char *, ...);
extern int atoi(const char *);
enum { mod = 420, words = (mod + 63) / 64, target = 9 };
typedef unsigned long long word;
typedef struct { word bits[words]; } sums;
static int points[target];
static unsigned char compatible[mod][mod];
static word tried[target+1], kept[target+1];
static int example8[target-1];

static int gcd(int a, int b) {
    while (b) { int r=a%b; a=b; b=r; }
    return a;
}

/* Cyclic shift and disjoint union of positive subset-sum supports. */
static int extend_sums(const sums *old, int d, sums *joined) {
    if (d<0) d+=mod;
    const int low=d/64, rem=d%64, high=(mod-d)/64, back=(mod-d)%64;
    for (int i=0; i<words; ++i) {
        word shifted=0;
        const int left=i-low, right=i+high;
        if (left>=0) shifted|=old->bits[left]<<rem;
        if (rem && left>=1) shifted|=old->bits[left-1]>>(64-rem);
        if (right<words) shifted|=old->bits[right]>>back;
        if (back && right+1<words) shifted|=old->bits[right+1]<<(64-back);
        if (i==words-1) shifted&=(1ULL<<(mod%64))-1;
        if (shifted & old->bits[i]) return 0;
        joined->bits[i]=shifted|old->bits[i];
    }
    return 1;
}

static int add(const sums rows[], int n, int b, sums out[]) {
    for (int i=0; i<n; ++i)
        if (!extend_sums(rows+i,b-points[i],out+i)) return 0;
    sums now={{1}};
    for (int i=0; i<n; ++i) {
        sums next;
        if (!extend_sums(&now,points[i]-b,&next)) return 0;
        now=next;
    }
    out[n]=now;
    return 1;
}

static void visit(int n, const sums rows[], const int pool[], int count) {
    if (n==target) {
        printf("witness");
        for (int i=0;i<n;++i) printf(" %d",points[i]);
        printf("\n");
        return;
    }
    for (int i=0; i+target-n<=count; ++i) {
        int b=pool[i]; ++tried[n+1];
        sums next[target];
        if (!add(rows,n,b,next)) continue;
        points[n]=b; ++kept[n+1];
        if (n+1==8 && !example8[1]) for (int k=0;k<8;++k) example8[k]=points[k];
        int tail[mod], len=0;
        for (int j=i+1;j<count;++j) if (compatible[b][pool[j]]) tail[len++]=pool[j];
        visit(n+1,next,tail,len);
    }
}

int main(int argc, char **argv) {
    if (argc!=3) return 2;
    int g=atoi(argv[1]), earliest=atoi(argv[2]);
    if (g<=1 || g>=mod || mod%g || !(g%2)) return 2;
    for (int a=0;a<mod;++a) for (int b=0;b<mod;++b) {
        int d=gcd(mod,a>b?a-b:b-a);
        compatible[a][b]=a!=b && d>1 && (!earliest || !(d%2) || d>=g);
    }
    int pool[mod],len=0;
    points[0]=0; points[1]=g;
    for (int b=0;b<mod;++b) if (compatible[0][b]&&compatible[g][b]) pool[len++]=b;
    sums first={{1}}, rows[2];
    if (!extend_sums(&first,g,rows) || !extend_sums(&first,-g,rows+1)) return 3;
    visit(2,rows,pool,len);
    printf("{\"g\":%d,\"earliest\":%d,\"initial\":%d,\"tried\":[",g,earliest,len);
    for (int i=3;i<=9;++i) printf("%s%llu",i==3?"":",",tried[i]);
    printf("],\"kept\":[");
    for (int i=3;i<=9;++i) printf("%s%llu",i==3?"":",",kept[i]);
    printf("],\"example8\":[");
    for (int i=0;i<8;++i) printf("%s%d",i?",":"",example8[i]);
    printf("]}\n");
    return 0;
}
