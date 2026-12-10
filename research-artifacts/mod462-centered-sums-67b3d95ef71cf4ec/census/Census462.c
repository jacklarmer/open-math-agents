extern int printf(const char *, ...);

enum { mod = 462, word_count = (mod + 63) / 64, total_points = 9 };
typedef unsigned long long word;
typedef struct { word bits[word_count]; } sums;

static int points[total_points];
static unsigned char compatible[mod][mod];
static word tried[total_points + 1], kept[total_points + 1];
static word leaves[total_points + 1];
static int examples8[total_points][total_points-1];
static int minimum_outsiders=4;

/* Add an optional summand to every positive subset sum. A collision occurs
   precisely when the old and translated supports overlap. */
static int extend_sums(const sums *old, int delta, sums *joined) {
    if (delta < 0) delta += mod;
    const int offset = delta / 64, rem = delta % 64;
    const int back = (mod - delta) / 64, br = (mod - delta) % 64;
    for (int i = 0; i < word_count; ++i) {
        word shifted = 0;
        const int left = i - offset, right = i + back;
        if (left >= 0) shifted |= old->bits[left] << rem;
        if (rem && left >= 1) shifted |= old->bits[left-1] >> (64-rem);
        if (right < word_count) shifted |= old->bits[right] >> br;
        if (br && right+1 < word_count) shifted |= old->bits[right+1] << (64-br);
        if (i == word_count-1) shifted &= ((1ULL << (mod % 64)) - 1);
        if (shifted & old->bits[i]) return 0;
        joined->bits[i] = shifted | old->bits[i];
    }
    return 1;
}

static int extend_points(const sums before[], int count, int b, sums after[]) {
    for (int i = 0; i < count; ++i)
        if (!extend_sums(before+i, b-points[i], after+i)) return 0;
    sums new_center = {{1}};
    for (int i = 0; i < count; ++i) {
        sums step;
        if (!extend_sums(&new_center, points[i]-b, &step)) return 0;
        new_center = step;
    }
    after[count] = new_center;
    return 1;
}

static void visit(int count, const sums rows[], const int choices[], int length) {
    if (count==8) {
        for (int i=0; i<count; ++i) printf("%s%d",i==0?"":" ",points[i]);
        printf("\n");
        return;
    }
    for (int i=0; i+8-count<=length; ++i) {
        const int b=choices[i];
        sums next_rows[8];
        if (!extend_points(rows,count,b,next_rows)) continue;
        int remaining[mod], nremaining=0;
        for (int j=i+1; j<length; ++j)
            if (compatible[b][choices[j]]) remaining[nremaining++]=choices[j];
        points[count]=b;
        visit(count+1,next_rows,remaining,nremaining);
    }
}

int main(void) {
    for (int a=0; a<mod; ++a) for (int b=0; b<mod; ++b) {
        int d = a>b ? a-b : b-a;
        compatible[a][b] = a!=b && (d%2==0 || d%3==0 || d%11==0 || d%7==0);
    }
    points[0]=0; points[1]=3;
    sums zero={{1}}, anchors[2];
    if (!extend_sums(&zero,3,&anchors[0]) || !extend_sums(&zero,-3,&anchors[1])) return 1;
    int choices[mod], length=0;
    for (int b=0; b<mod; ++b)
        if (compatible[0][b] && compatible[3][b]) choices[length++]=b;
    visit(2,anchors,choices,length);
    return 0;
}
