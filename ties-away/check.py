"""Independent fractions for the ties-away order. Python 3.9+."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys


def entry(p):
    n=1<<p
    u=F(1,n)
    j=2*(isqrt(n)//16)+1
    i=n//(4*j)
    L=2*j-2
    K=4*i*j-n+2*i-L
    m=K-6*j+5
    return (1+2*(i+j)*u,-u+m*u*u,1+2*j*u,u-L*u*u),(i,j,L,K,m)


def evaluate(p,data,test=False,even=False):
    n=1<<p
    u=F(1,n)
    def rn(v):
        if not v:
            return F(0)
        v=F(v)
        k=abs(v.numerator).bit_length()-v.denominator.bit_length()
        k-=abs(v)<F(2)**k
        step=2*u*F(2)**k
        if even:
            return round(v/step)*step
        r=abs(v)/step+F(1,2)
        return (r.numerator//r.denominator)*(step if v>0 else -step)
    def add(x,y):
        assert abs(x)>=abs(y)
        h=rn(x+y)
        l=rn(y-rn(h-x))
        assert h+l==x+y
        return h,l
    x,a,y,b=data
    assert all(v==rn(v) for v in data)
    assert x==rn(x+a) and y==rn(y+b)
    t=rn(x/y)
    c=rn(y*t)
    e=rn(y*t-c)
    assert c+e==y*t
    v=rn(b*t)
    s,f=add(c,v)
    h,l=add(s,rn(f+e))
    pi=rn(x-h)
    assert pi==x-h
    d=rn(a-l)
    delta=rn(pi+d)
    g=rn(delta/y)
    z,w=add(t,g)
    parts=tuple(r/u**2 for r in (t*(y+b)-h-l,d-a+l,delta-pi-d,g*y-delta,b*g))
    assert sum(parts)*u*u==(z+w)*(y+b)-(x+a)
    coeff=abs(sum(parts)/(x+a))
    assert coeff<9
    if 1<=x<2 and 1<=y<2 and (y<=x or abs(delta)>2*y*u):
        assert sum(map(abs,parts[:3]))<=4
    if test:
        i,j,L,K,m=entry(p)[1]
        assert t==1+2*i*u and v==u+(2*i-L)*u*u
        assert h==x+2*u and l==K*u*u
        assert d==-u-(6*j-4)*u*u and delta==-3*u-(6*j-2)*u*u
        assert g==-3*u and (z,w)==(t-2*u,-u)
        assert parts==(-2*i*L*u,-1,-2,-2,-3+3*L*u)
        assert coeff==(8+2*i*L*u-3*L*u)/(x+a)
    return (t,c,e,v,s,f,h,l,pi,d,delta,g,z,w),coeff


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for p in range(10,401):
        data,ij=entry(p)
        trace,c=evaluate(p,data,True)
        x,a,y,b=data
        u=F(1,2**p)
        for da,db in ((1,0),(-1,0),(0,1),(0,-1)):
            evaluate(p,(x,a+da*u*u,y,b+db*u*u))
        assert evaluate(p,(-4*x,-4*a,2*y,2*b))[1]==c
        if p in [10,11,12,16,24,53,113]:
            print(p,ij,"gap from nine",float(9-c),"exact coefficient",c)
            if p==53:
                print("binary64",*(float(v).hex() for v in data+trace))
    example=tuple(F(float.fromhex(t)) for t in ("0x1.006d2p+0","-0x1.ffd99ep-25","0x1.000266p+0","0x1.ff6b4cp-25"))
    assert evaluate(24,example)[1]==F(2531532476514304,281943648244529)
    if len(sys.argv)==2:
        lines=Path(sys.argv[1]).read_text().splitlines()
        for line in lines:
            tag,p,*values=line.split()
            p=int(p)
            if tag=="grid":
                n=int(values.pop(0))
                assert n=={4:270400,5:6635776}[p]
            else:
                assert tag=="native" and p==53
            v=tuple(F(float.fromhex(t)) for t in values)
            tr,c=evaluate(p,v[:4])
            if tag=="native":
                assert v[:4]==entry(53)[0] and tr==v[4:]
            else:
                assert tr[-2:]==v[4:]
                assert c=={4:F(736,135),5:F(8768,1441)}[p]
                print("small grid",p,n,c,float(c))
        assert len(lines)==3
    print("Checks passed.")


if __name__=="__main__":
    main()
