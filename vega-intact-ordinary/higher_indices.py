"""Exact controls and polynomial replay for the intact ordinary Vega proof."""
from fractions import Fraction as F
from itertools import combinations
import rational_polynomial as S

def graph(i):
    L=3*i-1
    edges=[]
    edges.extend((r,i+g) for r in range(i) for g in range(r,i))
    edges.extend((i+g,2*i+b) for g in range(i) for b in range(g,i-1))
    edges.extend((r,2*i+b) for b in range(i-1) for r in range(b+1,i))
    edges.extend((j,L+j//i+k) for j in range(L) for k in (0,3))
    edges.extend((L+j,L+3+k) for j in range(3) for k in range(3) if j!=k)
    edges.extend((L+j,L+6) for j in range(3))
    edges.extend((L+3+j,L+7) for j in range(3))
    edges.append((L+6,L+7))
    assert all(a<b for a,b in edges) and len(set(edges))==len(edges)
    assert all(not ((a,b) in edges and (a,c) in edges and (b,c) in edges)
               for a,b,c in combinations(range(L+8),3))
    return edges

def degrees(w,edges):
    out=[F(0)]*len(w)
    for a,b in edges:
        out[a]+=w[b]
        out[b]+=w[a]
    return out

def price(h,edges):
    return sum(h[a]*h[b] for a,b in edges)

def okay(w,h):
    return sum(h)==sum(w)/2 and all(0<=x<=y for x,y in zip(h,w))

def controls():
    i=3
    L=3*i-1
    es=graph(i)
    core=((0,1,2),(3,4,5),(6,7))
    for inc in (0,300):
        w=tuple(map(F,(168,96,204,204,84,36,96,216,
                      *(x+inc for x in (527,383,376,529,385,368)),13,11)))
        n=sum(w)
        deg=degrees(w,es)
        assert (n,min(deg),n*n//50)==((3696,1233,273208) if not inc else (5496,1833,604120))
        R,G,U=m=[sum(w[j] for j in C) for C in core]
        assert (R,G,U)==(468,324,312)
        v=(R+G)/(2*U)
        t=(R-G)/(2*U)
        lam=(v-F(1,2))/(2*v-F(1,2)-2*t*t)
        assert lam==F(260,653)
        sig=(deg[L+6]-deg[L+7])/2
        b=[(w[L+j]+w[L+3+j])/2 for j in range(3)]
        d=[(w[L+j]-w[L+3+j])/2 for j in range(3)]
        assert -sig*(d[0]+d[1])/2==1
        assert lam*(v/2-t*t)==(1-lam)*(v-F(1,2))/2

        def direction(j,k):
            hs=[]
            for tip in (L+6,L+7):
                occupied=[F(0)]*len(w)
                for x,y in es:
                    if x==tip:
                        occupied[y]=w[y]
                    if y==tip:
                        occupied[x]=w[x]
                for q in core[j]:
                    occupied[q]=w[q]
                rem=n/2-sum(occupied)
                assert rem==(R+G+U)/2-m[j]+(sig if tip==L+7 else -sig)
                assert 0<=rem<=m[k]
                for q in core[k]:
                    occupied[q]=rem*w[q]/m[k]
                assert okay(w,occupied)
                hs.append(price(occupied,es))
            theta=sum(w[x]*w[y] for x,y in es
                      if (x in core[j] and y in core[k]) or (x in core[k] and y in core[j]))/(m[j]*m[k])
            hh=(R+G+U)/2-m[j]
            ans=sum(hs)/2
            assert ans==m[j]*b[j]+hh*b[k]-sig*d[k]+theta*m[j]*hh
            return ans
        ds=[direction(j,k) for j,k in [(0,1),(1,0),(2,0),(2,1)]]
        F2=lam*(ds[0]+ds[1])/2+(1-lam)*(ds[2]+ds[3])/2
        assert F2==(F(7141862555,25467) if not inc else F(11359197755,25467))
        fs=[]
        for j in (0,1):
            k=1-j
            h=[F(0)]*len(w)
            for q in (*core[j],L+k,L+k+3):
                h[q]=w[q]
            rem=n/2-sum(h)
            p=degrees(h,es)
            for q in sorted((L+2,L+5),key=lambda q:(p[q],q)):
                h[q]=min(rem,w[q])
                rem-=h[q]
            assert rem==0 and okay(w,h)
            fs.append(price(h,es))
        assert fs==([234884,246836] if not inc else [623384,635336])
        if not inc:
            assert max(fs)<n*n/50<F2
        else:
            assert F2<n*n/50<min(fs)
        print('d',inc,'n',n,'min degree',min(deg),'budget',n*n//50,
              'exterior',*fs,'lambda',lam,'covariance',1,'four-direction mean',F2)

def parity():
    E=graph(3)
    for odd in (0,1):
        w=tuple(map(F,(168+odd,96,204,204,84,36,96,216,
                      527,383,376,529,385,368,13,11)))
        n=sum(w)
        assert min(degrees(w,E))>=n/3
        h=[F(0)]*len(w)
        for j in (0,1,2,9,12):
            h[j]=w[j]
        need=n/2-sum(h)
        prices=degrees(h,E)
        for j in sorted((10,13),key=lambda j:prices[j]):
            h[j]=min(need,w[j])
            need-=h[j]
        assert okay(w,h) and price(h,E)<=n*n/50
        if odd:
            part=[j for j,u in enumerate(h) if u.denominator!=1]
            assert len(part)==1 and h[part[0]].denominator==2
            h[part[0]]-=F(1,2)
        assert sum(h)==n//2 and all(u.denominator==1 for u in h)
        assert price(h,E)<=n*n//50
        print('Parity control:',n,'vertices, quota',sum(h),'cost',price(h,E),'cutoff',n*n//50)

def algebra():
    Q=S.Rational
    v,t,a,e,g,p,s,z,X=S.symbols('v t a e g p s z X')
    b=(s-a+t-e,s-a-t+e,1+p-g)
    m=(v+t,v-t,S.Integer(1))
    h=(Q(1,2)-t,Q(1,2)+t,v-Q(1,2))
    def cost(j,k):
        return m[j]*b[j]+h[j]*b[k]+Q(2,3)*m[j]*h[j]
    G0=(s-a)*(v+Q(1,2))+v/3
    E=4*t*t/3-2*t*e
    J=2*(v-1)/3-a+g
    assert S.expand((cost(0,1)+cost(1,0))/2-G0-E)==0
    assert S.expand((cost(2,0)+cost(2,1))/2-G0+J).subs(p,s-v)==0
    assert S.expand(J.subs(v,1+2*a+z)-(a+2*z)/3-g)==0
    assert S.expand(a+2*(t-2*e)-3*E-(a-e)-(1-2*t)*(2*t-3*e))==0

    v0=1+2*a+z
    q=Q(1,4)-2*a-(s-v0)/2
    F1=(s-a)*(s+Q(1,2)-z)+q*q/2+8*a*a/7
    F2=(G0+a*a/4).subs(v,v0)
    D=(6*s+3)**2/50
    poly=52*s*s-73*s+13+(225-100*s)*a+Q(475,14)*a*a+50*(s-a-1)*z
    assert S.expand(350*D-50*(4*F1+3*F2)-poly+100*q*q)==0
    edge0=poly.subs(z,0)-100*Q(23,200)**2
    want0=Q(28383,10000)+98*a+Q(475,14)*a*a+(Q(1477,25)-100*a)*X+52*X*X
    assert S.expand(edge0.subs(s,X+Q(127,100))-want0)==0
    far=(poly-100*q*q).subs(z,s-1-2*a)
    wantfar=Q(7779,5000)+a*(Q(315,2)-Q(3725,14)*a)+(Q(2152,25)-250*a)*X+102*X*X
    assert S.expand(far.subs(s,X+Q(127,100))-wantfar)==0
    assert Q(1477,25)-100*Q(1,8)>0 and Q(2152,25)-250*Q(1,8)>0
    assert Q(315,2)-Q(3725,14)*Q(1,8)>0
    assert Q(28383,10000)>Q(7779,5000)
    print('Coefficient equalization algebra and scalar endpoints verified; normalized margin',F(7779,1750000))

if __name__=='__main__':
    controls()
    algebra()
    parity()
