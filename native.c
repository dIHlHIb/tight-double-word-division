/* C11. Use binary64, nearest-even, with contraction disabled. */
#include <assert.h>
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>

typedef struct { double h, l; } pair;
static int p;

/* Only positive and negative normal numbers of modest exponent, or zero.
   Use bit rounding for p=3,...,6 and hardware operations for binary64. */
static double rnd(double x) {
    if (p == 53 || x == 0) return x;
    uint64_t n, half = UINT64_C(1) << (52-p);
    memcpy(&n, &x, 8);
    n += half-1 + ((n >> (53-p)) & 1);
    n &= ~(2*half-1);
    memcpy(&x, &n, 8);
    return x;
}

static pair fast(double a, double b) {
    assert(fabs(a) >= fabs(b));
    double h = rnd(a+b);
    return (pair){h, rnd(b-rnd(h-a))};
}

static pair twosum(double a, double b) {
    double s = rnd(a+b), q = rnd(s-a);
    return (pair){s, rnd(rnd(a-rnd(s-q)) + rnd(b-q))};
}

/* DWDivDW2. The output of DWDivDW1 is computed too and must be the same. */
static pair divide(pair x, pair y) {
    double t = rnd(x.h/y.h);
    double c = rnd(y.h*t);
    double e = rnd(fma(y.h, t, -c));
    pair s = fast(c, rnd(y.l*t));
    pair h = fast(s.h, rnd(s.l+e));
    double pi = rnd(x.h-h.h);
    double d = rnd(x.l-h.l);
    double delta = rnd(pi+d);
    pair z = fast(t, rnd(delta/y.h));
    pair q = twosum(x.h, -h.h);
    pair z1 = fast(t, rnd(rnd(q.h + rnd(rnd(q.l-h.l)+x.l))/y.h));
    assert(z1.h == z.h && z1.l == z.l);
    return z;
}

static void report(long n, pair x, pair y) {
    pair z = divide(x, y);
    printf("%d %ld %a %a %a %a %a %a\n", p, n, x.h, x.l, y.h, y.l, z.h, z.l);
}

static void grid(void) {
    static pair a[20000];
    double u = ldexp(1, -p);
    int n = 0;
    for (double h=1; h<2; h+=2*u) {
        a[n++] = (pair){h, 0};
        for (int sign=-1; sign<=1; sign+=2)
            for (double l=u*u; l<=u; l+=ldexp(u,ilogb(l)+1))
                if (rnd(h+sign*l) == h) {
                    assert(n < 20000);
                    a[n++] = (pair){h,sign*l};
                }
    }
    double best_n=0, best_d=1;
    int I=0, J=0;
    for (int i=0; i<n; i++) for (int j=0; j<n; j++) {
        pair z = divide(a[i], a[j]);
        double X=a[i].h+a[i].l, Y=a[j].h+a[j].l, Z=z.h+z.l;
        assert(Z-z.h==z.l && fma(Z,Y,-(Z*Y))==0);
        double num=fabs(Z*Y-X)/(u*u);
        assert(2*num < 17*X);
        if (num*best_d > X*best_n) {
            best_n=num; best_d=X; I=i; J=j;
        }
    }
    report((long)n*n, a[I], a[J]);
}

int main(void) {
    _Static_assert(FLT_RADIX==2 && DBL_MANT_DIG==53 && sizeof(double)==8, "need binary64");
    assert(fegetround()==FE_TONEAREST);
    for (p=3; p<=6; p++) grid();
    p=53;
    pair x,y;
    while (scanf("%la,%la,%la,%la", &x.h,&x.l,&y.h,&y.l)==4) report(1,x,y);
    return 0;
}
