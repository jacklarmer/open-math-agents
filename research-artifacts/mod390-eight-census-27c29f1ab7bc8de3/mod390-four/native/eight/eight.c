/* Enumerate all eight-points sets directly in their own right. */
#define main unused_nine_point_main
#include "../search.c"
#undef main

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
        compatible[a][b] = a!=b && (d%2==0 || d%3==0 || d%5==0 || d%13==0);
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
