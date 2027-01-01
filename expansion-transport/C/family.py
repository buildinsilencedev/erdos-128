"""Parametric proof for real r>=16, by finite differences of degree <=2 polynomials."""
from gate import Host,bits,combinations
if not __debug__:raise RuntimeError("assertions required")
G=Host(8,[(i,j)for i,j in combinations(range(8),2)if j-i in(1,4,7)])
assert G.saturated
V=G.V;H=255
assert all((j-i)%5 in (1,4) for i,j in G.E if i!=0)
def coeff(y):
    a,b,c=y
    # twice the coefficients, in r-16
    return (2*a,4*b-3*a-c,c-2*b+a)
def pos(y,strict=False):
    c=coeff(y)
    assert min(c)>=0 and (not strict or c[0]>0), (y,c)
def check(r):
    a=2*r+1;N=10*r+8;h=N//2;w=(a,)*5+(1,)*3
    A=4*r+3;B=2*r*r+2*r+1;gain=3*a*a+4*a+1
    assert sum(w)==N
    yield 25*A-4*N,True
    yield 2*N-5*A,True
    mass=[sum(w[i]for i in bits(X))for X in range(256)]
    assert mass[1+4+32]==A and (1+4+32)in G.ind
    for X in G.ind[1:]:
        nb=0
        for i in bits(X):nb|=G.A[i]
        yield A-mass[X],False
        yield 5*A*mass[nb]-3*N*mass[X],True
    e=[[0]*256 for X in range(256)]
    for X in range(1,256):
        i=(X&-X).bit_length()-1
        for Y in range(256):e[X][Y]=e[X&(X-1)][Y]+w[i]*mass[G.A[i]&Y]
    for X in range(256):
        for Y in range(256):
            p=mass[X&Y];c=mass[H^(X|Y)];x=mass[X]-p;y=mass[Y]-p
            lhs=400*e[X][Y]+4*N*(c-p)
            yield lhs-e[H^X][H^Y],False
            yield lhs-N*min(x+y,2*x+p+c,2*y+p+c),False
    sA=(0,a,0,r,a,0,1,1)
    sB=(0,a,r,0,a,0,1,1)
    def mirror(s):return tuple(s[(4-i)%8]for i in V)
    sols=[sA,sB,mirror(sA),mirror(sB)]
    count=0;mins=[]
    for X in range(256):
        q=h-mass[X]
        if q<0:continue
        for j in ([-1]if not q else [i for i in bits(H^X)if q<w[i]]):
            s=tuple(w[i]if X>>i&1 else q if i==j else 0 for i in V)
            count+=1
            if s in sols:mins.append(s);assert G.Q(s)==B
            else:yield G.Q(s)-B,True
    assert count==240 and sorted(mins)==sorted(sols)
    for s in [sA,sB]:
        t=tuple(x-y for x,y in zip(w,s))
        L=a+1;d=G.d(s)
        assert all((not x or v<=L) and (not y or v>=L)for x,y,v in zip(s,t,d))
        u=[max(L-x,0)for x in d]+[max(x-L,0)for x in d]
        u[6]-=r
        for x in u:yield x,False
        C=G.columns(s,t)
        for col,g in C:yield sum(u[i]*x for i,x in col)-g,False
        assert sum(x*y for x,y in zip(u,s+t))==gain
        if s==sA:
            packs=[{1:r,3:r,6:1,10:a},{1:r+1,4:a,7:1,8:a,11:r+1,13:1}]
        else:
            packs=[{6:1,10:1},{1:a,4:a,7:1,8:a,11:a,13:1}]
        vals=[g for col,g in C if dict(col)in packs]
        assert len(vals)==2 and sum(vals)==gain
        for i,x in enumerate(s+t):yield x-sum(c.get(i,0) for c in packs),False
        assert 25*(gain-sum(x*y for x,y in zip(w,d)))+2*N*N==95*r+28
        assert 2*N*N-100*B==120*r+28
if __name__=='__main__':
    n=0
    for triple in zip(*(check(r)for r in (16,17,18)),strict=True):
        y,s=zip(*triple);assert len(set(s))==1
        pos(y,s[0]);n+=1
    print(n,'polynomial signs certified on r >= 16')
    print('4 minimizing corners among 240. Every packing optimum has margin (95r+28)/(25(10r+8)^2).')
