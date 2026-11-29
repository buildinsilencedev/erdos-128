"""Exact replay for the asymmetric ordinary Vega gate."""
from fractions import Fraction as F
import rational_polynomial as S
from higher_indices import graph

def control():
    i=3
    E=graph(i)
    w=tuple(map(F,(8,117,117,117,117,7,117,117,367,370,278,345,345,326,43,67)))
    n=sum(w)
    quota=n/2
    def degree(v):
        d=[F(0)]*len(w)
        for a,b in E:
            d[a]+=v[b]
            d[b]+=v[a]
        return d
    def cost(h):
        assert sum(h)==quota and all(0<=a<=b for a,b in zip(h,w))
        return sum(h[a]*h[b] for a,b in E)
    d=degree(w)
    R,G,U=[sum(w[i:j]) for i,j in ((0,3),(3,6),(6,8))]
    assert (n,min(d),R,G,U,n*n//50)==(2858,953,242,241,234,163363)
    f=[]
    for j in (0,1):
        k=1-j
        h=[F(0)]*len(w)
        h[j*3:j*3+3]=w[j*3:j*3+3]
        h[8+k]=w[8+k]
        h[11+k]=w[11+k]
        rho=quota-sum(h)
        for c in sorted((10,13),key=lambda c:degree(h)[c]):
            h[c]=min(w[c],rho)
            rho-=h[c]
        assert rho==0
        f.append(cost(h))
    assert sorted(f)==[167690,168576]
    density=sum(w[a]*w[b] for a,b in E if a<3<=b<6)/(R*G)
    assert density==F(17255,58322)
    h=[F(0)]*len(w)
    for a,b in E:
        if b==14:
            h[a]=w[a]
        if a==14:
            h[b]=w[b]
    h[:3]=w[:3]
    h[3]=105
    assert cost(h)==128504
    sigma=(d[14]-d[15])/2
    dblue=(w[10]-w[13])/2
    assert -sigma*dblue==276
    print('Control:',n,'degree',min(d),'R/G/U',R,G,U,'cutoff',n*n//50)
    print('Exterior top-ups',*f,'red–green density',density,'actual witness',cost(h),
          'blue covariance',-sigma*dblue)

def algebra():
    s,a,e,t,z=S.symbols("s a e t z")
    Q=S.Rational
    B=(6*s+3)**2/50
    f1=(s-a)*(s+Q(1,2)-z)
    plus=(s-a-t+e)*(s+Q(1,2)-z+t-2*e)
    minus=(s-a+t-e)*(s+Q(1,2)-z-t+2*e)
    assert S.expand((plus+minus)/2+(t/2-2*e)**2/2-f1)==-Q(7,8)*t*t+2*t*e
    slack0=S.expand(B-s*(s+Q(1,2))-(Q(3,4)-s/2)**2/2)
    assert slack0.coeff(s,2)<0
    assert (slack0.subs(s,1),slack0.subs(s,Q(127,100)))==(Q(71,800),Q(2351,2000000))
    print('Exact polynomial checks: exterior bound and small-s endpoints.')

if __name__=='__main__':
    control()
    algebra()
