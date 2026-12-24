/* Binary64 operations with explicit midpoint repair, and separate small grids.
   Only finite normal-range examples are used. Compile with contraction off. */
#include <assert.h>
#include <stdio.h>
#include <float.h>
#include <math.h>
#include <fenv.h>

static int p;
static double u;
static long total, forced, exceptional;
static double best[6],num,den;

static double repair(double h, double error) {
    if (h*error<=0) return h;
    double n=nextafter(h,copysign(INFINITY,h));
    return 2*error==n-h ? n : h;
}
static double add53(double x,double y) {
    double s=x+y, b=s-x;
    double e=(x-(s-b))+(y-b);
    return repair(s,e);
}
static double mul53(double x,double y) {
    double h=x*y;
    return repair(h,fma(x,y,-h));
}
static void native(double x,double a,double y,double b) {
    assert(add53(x,a)==x && add53(y,b)==y);
    /* A quotient of two p-bit words cannot be a p-bit midpoint. */
    double t=x/y, c=mul53(y,t), e=fma(y,t,-c), v=mul53(b,t);
    double s=add53(c,v), f=add53(v,-add53(s,-c));
    double H=add53(e,f);
    double h=add53(s,H), l=add53(H,-add53(h,-s));
    double pi=add53(x,-h), d=add53(a,-l);
    double delta=add53(pi,d), g=delta/y;
    double z=add53(t,g), w=add53(g,-add53(z,-t));
    double words[]={x,a,y,b,t,c,e,v,s,f,h,l,pi,d,delta,g,z,w};
    printf("native 53");
    for(unsigned k=0;k<sizeof words/sizeof words[0];k++) printf(" %a",words[k]);
    putchar('\n');
}

static double r(double v) {
    if (!v) return v;
    int k;
    double x=frexp(fabs(v),&k);
    double a=ldexp(x,p);
    return copysign(ldexp(floor(a+0.5),k-p),v);
}
static void inspect(double x,double a,double y,double b) {
    double t=r(x/y),c=r(y*t),e=r(y*t-c),v=r(b*t);
    double s=r(c+v),f=r(v-r(s-c)),H=r(e+f);
    double h=r(s+H),l=r(H-r(h-s));
    double pi=r(x-h),d=r(a-l),delta=r(pi+d),g=r(delta/y);
    double z=r(t+g),w=r(g-r(z-t));
    assert(s+f==c+v && h+l==s+H && z+w==t+g);
    double P=fabs(t*(y+b)-h-l),E=fabs(d-a+l),F=fabs(delta-pi-d);
    double q=u*u;
    assert(P<=1.5*q && E<=q && F<=2*q && pi==x-h);
    if (y<=x || fabs(delta)>2*y*u) {
        assert(P+E+F<=4*q);
        if (E+F>2.5*q) {
            assert(P<=q);
            forced++;
            if (y>x) exceptional++;
        }
    }
    double X=x+a, diff=fabs((z+w)*(y+b)-X);
    assert(diff<9*X*q);
    if (diff*den>num*X) {
        double vals[]={x,a,y,b,z,w};
        for (int i=0;i<6;i++) best[i]=vals[i];
        num=diff;
        den=X;
    }
    total++;
}
static void grid(int prec) {
    p=prec;
    u=ldexp(1.0,-p);
    double low[3072],high[3072];
    int n=0;
    total=forced=exceptional=0;
    num=0; den=1;
    for (double x=1;x<2;x+=2*u) {
        high[n]=x;low[n++]=0;
        for (int j=-2*p;j<=-p;j++)
            for (int k=1<<(p-1);k<(1<<p);k++) {
                double a=ldexp(k,j-p+1);
                if (a>u) continue;
                for (int l=-1;l<=1;l+=2) if (r(x+l*a)==x) {
                    assert(n<3072);
                    high[n]=x;low[n++]=l*a;
                }
            }
    }
    for (int i=0;i<n;i++) for(int j=0;j<n;j++)
        inspect(high[i],low[i],high[j],low[j]);
    printf("grid %d %ld",p,total);
    for (int k=0;k<6;k++) printf(" %a",best[k]);
    putchar('\n');
    fprintf(stderr,"p=%d, checked %ld, joint lemma forced %ld, low quotient subset %ld\n",
            p,total,forced,exceptional);
}
int main(void) {
    _Static_assert(DBL_MANT_DIG==53 && FLT_RADIX==2,"requires binary64");
    assert(fegetround()==FE_TONEAREST);
    grid(4);
    grid(5);
    native(0x1.000000c055429p+0,-0x1.ffffff06f681dp-54,
           0x1.0000000b504f3p+0,0x1.ffffffe95f61cp-54);
}
