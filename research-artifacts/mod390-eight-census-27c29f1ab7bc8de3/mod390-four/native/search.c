/* Independent positive-subset-sum search for nine residues modulo 390.
   The first points are 0 and 3. Extra points are in a fixed total order:
   first every nonmultiple of three, then all other multiples. All leaves
   have at least the requested number of nonmultiples (four by default)
   and no pair separated by a unit. */
extern int printf(const char *, ...);

enum { mod = 390, word_count = (mod + 63) / 64, total_points = 9 };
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

static void search(int count, int outsiders, const sums rows[], const int choices[], int length) {
    if (count == total_points) {
        ++leaves[outsiders];
        printf("survivor");
        for (int i=0; i<count; ++i) printf(" %d", points[i]);
        printf("\n");
        return;
    }
    const int need = total_points-count;
    for (int i=0; i+need<=length; ++i) {
        const int b=choices[i];
        if (outsiders < minimum_outsiders && b%3 == 0) break;
        const int last_required=i+minimum_outsiders-1-outsiders;
        if (outsiders < minimum_outsiders && (last_required >= length || choices[last_required]%3 == 0)) break;
        ++tried[count+1];
        sums next_rows[total_points];
        if (!extend_points(rows, count, b, next_rows)) continue;
        ++kept[count+1];
        int remaining[mod], nremaining=0;
        for (int j=i+1; j<length; ++j)
            if (compatible[b][choices[j]]) remaining[nremaining++]=choices[j];
        points[count]=b;
        const int new_outsiders=outsiders+(b%3 != 0);
        if (count+1==8 && examples8[new_outsiders][1]==0)
            for (int k=0; k<8; ++k) examples8[new_outsiders][k]=points[k];
        search(count+1, new_outsiders, next_rows, remaining, nremaining);
    }
}

int main(int argc, char **argv) {
    if (argc>2) return 3;
    if (argc==2) {
        if (!argv[1][0] || argv[1][1] || argv[1][0]<'0' || argv[1][0]>'7') return 3;
        minimum_outsiders=argv[1][0]-'0';
    }
    for (int i=0; i<mod; ++i) for (int j=0; j<mod; ++j) {
        const int d=i>j?i-j:j-i;
        compatible[i][j] = i!=j && (d%2 == 0 || d%3 == 0 || d%5 == 0 || d%13 == 0);
    }
    points[0]=0; points[1]=3;
    sums first = {{1}}, initial[2];
    if (!extend_sums(&first,3,&initial[0]) || !extend_sums(&first,-3,&initial[1])) return 2;
    int choices[mod], length=0;
    for (int phase=0; phase<2; ++phase) for (int b=0; b<mod; ++b)
        if ((b%3 == 0) == phase && compatible[0][b] && compatible[3][b]) choices[length++]=b;
    search(2,0,initial,choices,length);
    printf("{\"choices\":%d,\"tried\":[",length);
    for (int i=3; i<=9; ++i) printf("%s%llu",i==3?"":",",tried[i]);
    printf("],\"internallyUniquePrefixes\":[");
    for (int i=3; i<=9; ++i) printf("%s%llu",i==3?"":",",kept[i]);
    printf("],\"survivorsByOutsiders\":[");
    for (int i=minimum_outsiders; i<=7; ++i) printf("%s%llu",i==minimum_outsiders?"":",",leaves[i]);
    printf("],\"eightExamples\":[");
    int printed=0;
    for (int i=0; i<=6; ++i) if (examples8[i][1]) {
        printf("%s[",printed++?",":"");
        for (int j=0; j<8; ++j) printf("%s%d",j?",":"",examples8[i][j]);
        printf("]");
    }
    printf("]}\n");
    return 0;
}
