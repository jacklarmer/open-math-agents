/* Enumerate using signed differences, stored in seven 60-bit cyclic words.
   With 0 and 3 already present, generation needs one nonmultiple of 3. */
extern int printf(const char *, ...);
typedef unsigned long long Word;
enum { N = 420, Width = 60, Limbs = 7, Size = 8 };
typedef struct { Word words[Limbs]; } Support;
static const Word mask = (1ULL << Width) - 1;
static int points[Size];
static unsigned char compatible[N][N];

static int gcd420(int a) {
    int b = N;
    while (a) {
        int r = b % a;
        b = a;
        a = r;
    }
    return b;
}

static int contains(const Support *s, int d) {
    return (s->words[d/Width] >> (d%Width)) & 1;
}

static void add_signed(const Support *s, int d, Support *out) {
    const int ahead = d/Width, left = d%Width;
    const int back = (N-d)/Width, right = (N-d)%Width;
    for (int j=0; j<Limbs; j++) {
        int a = (j+Limbs-ahead)%Limbs, b = (j+Limbs-back)%Limbs;
        Word plus = (s->words[a] << left) | (s->words[(a+Limbs-1)%Limbs] >> (Width-left));
        Word minus = (s->words[b] << right) | (s->words[(b+Limbs-1)%Limbs] >> (Width-right));
        out->words[j] = (s->words[j] | plus | minus) & mask;
    }
}

static void visit(int count, const Support rows[], const int candidates[], int n, int generates) {
    for (int k=0; k+Size-count<=n; ++k) {
        int x = candidates[k];
        int next_generates = generates || x%3 != 0;
        if (count+1 == Size && !next_generates) continue;
        int valid = 1;
        for (int i=0; i<count; ++i) {
            if (contains(&rows[i],(N+x-points[i])%N)) { valid = 0; break; }
        }
        if (!valid) continue;
        Support center = {{1}};
        for (int i=0; i<count; ++i) {
            int d = (N+points[i]-x)%N;
            if (contains(&center,d)) { valid = 0; break; }
            Support extended;
            add_signed(&center,d,&extended);
            center = extended;
        }
        if (!valid) continue;
        points[count] = x;
        if (count+1 == Size) {
            for (int i=0; i<Size; ++i) printf(i+1==Size?"%d\n":"%d ",points[i]);
            continue;
        }
        int next[N], nnext = 0;
        for (int j=k+1; j<n; ++j) if (compatible[x][candidates[j]]) next[nnext++] = candidates[j];
        if (nnext < Size-count-1) continue;
        Support extended[Size];
        for (int i=0; i<count; ++i) add_signed(&rows[i],(N+x-points[i])%N,&extended[i]);
        extended[count] = center;
        visit(count+1,extended,next,nnext,next_generates);
    }
}

int main(void) {
    for (int x=0; x<N; ++x) for (int y=0; y<N; ++y)
        compatible[x][y] = x!=y && gcd420((N+y-x)%N)>1;
    int candidates[N], n=0;
    for (int x=0; x<N; ++x) if (compatible[0][x] && compatible[3][x]) candidates[n++]=x;
    points[0]=0; points[1]=3;
    Support initial={{1}}, rows[2];
    add_signed(&initial,3,&rows[0]);
    rows[1]=rows[0];
    visit(2,rows,candidates,n,0);
    return 0;
}
