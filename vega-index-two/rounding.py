"""Replay one feasible half from each parity through vertex-unit rounding."""
from fractions import Fraction as F
from itertools import combinations
from third_face import A, B, cross, profile, scale
from third_face_plus import SPECS, objective

def rounding_control(sizes, mask, pivot):
    n = sum(sizes)
    caps = scale(sizes)
    assert all(sum(a*b for a,b in zip(row,caps))>=2 for row in A)
    h = profile(caps,mask,pivot)
    assert cross(h,h)<=B
    colors = []
    x = []
    for i, N in enumerate(sizes):
        left = h[i]*F(n,6)
        for _ in range(N):
            take=min(F(1),left)
            x.append(take)
            colors.append(i)
            left-=take
        assert not left
    edges=[(i,j) for i,j in combinations(range(n),2) if A[colors[i]][colors[j]]]
    def cost(y):
        return sum(y[i]*y[j] for i,j in edges)
    assert sum(x)==F(n,2)
    assert cost(x)==cross(h,h)*F(n*n,36)
    while True:
        free=[i for i,z in enumerate(x) if 0<z<1]
        if len(free)<2:
            break
        i,j=free[:2]
        candidates=[]
        for t in (-min(x[i],1-x[j]),min(1-x[i],x[j])):
            y=x.copy()
            y[i]+=t
            y[j]-=t
            candidates.append(y)
        y=min(candidates,key=cost)
        assert cost(y)<=cost(x) and sum(y)==sum(x)
        x=y
    if free:
        assert n%2 and x[free[0]]==F(1,2)
        x[free[0]]=0
    assert all(z in (0,1) for z in x)
    assert sum(x)==n//2 and cost(x)<=n*n//50
    print(f"{n} vertices: rounded quota {n//2}, induced edges {cost(x)}, cutoff {n*n//50}")

if __name__=="__main__":
    odd=(2,1,1,2,1,0,1,2,1,1,2,1)
    even=(8,7,6,7,5,3,4,8,4,3,8,3)
    for sizes,spec in [(odd,SPECS[3]),(even,SPECS[1])]:
        w=scale(sizes)
        law=spec[2]
        assert objective(w,w,law)<=B
        _,mask,pivot=min(law,key=lambda r:cross(profile(w,*r[1:]),profile(w,*r[1:])))
        rounding_control(sizes,mask,pivot)
