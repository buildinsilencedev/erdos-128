"""Certify directed capacity endpoints via modular sufficient bounds for each fixed X."""
from gate import *
def check(G,w):
    H=G.H;N=sum(w)
    mass=[0]*(H+1)
    for m in range(1,H+1):mass[m]=mass[m&(m-1)]+w[(m&-m).bit_length()-1]
    d=G.d(w)
    fallback=0
    for X in range(H+1):
        x=mass[X];l=4*N*(N-x)
        h=[mass[A&X]for A in G.A]
        # Lhs 400e + 4N(c-p) minus e(complement)
        assert l-sum(v*(a-b)for v,a,b in zip(w,d,h))+sum(v*min(0,399*b+a-4*N) for v,a,b in zip(w,d,h))>=0
        # Lhs minus N times each of the three affine demand bounds
        if l-N*x+sum(v*min(0,400*b-5*N+2*N*(X>>i&1))for i,(v,b) in enumerate(zip(w,h)))>=0:continue
        if l-N*(N-x)+sum(v*min(0,400*b-5*N)for v,b in zip(w,h))>=0:continue
        if l-N*(N+x)+sum(v*min(0,400*b-3*N)for v,b in zip(w,h))>=0:continue
        # If no common affine bound succeeds, enumerate ambiguous columns.
        fallback+=1
        common=sum(1<<i for i,b in enumerate(h)if 400*b<=3*N)
        opt=sum(1<<i for i,b in enumerate(h)if 3*N<400*b<5*N)
        S=opt
        while True:
            Y=common|S;y=mass[Y];p=mass[X&Y]
            assert l+sum(w[i]*(400*h[i]-4*N)for i in bits(Y))>=N*min(x+y-2*p,N-abs(x-y))
            if S==0:break
            S=(S-1)&opt
    return fallback
if __name__=='__main__':
    G=Host(16,[(i,j)for i,j in combinations(range(16),2)if i^j in(1,2,4,8,15)])
    w=tuple(39 if i in (0,10,6,3,7,11,14,1,4,8) else 1 for i in G.V)
    print('16-vertex near-Petersen',w,'fallback X count',check(G,w))
