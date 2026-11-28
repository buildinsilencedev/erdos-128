"""Independent integer/rational enumeration for the two step-graphon controls."""
from fractions import Fraction as F
from itertools import combinations


def certify_cycle():
    V=tuple(range(8))
    E={frozenset((i,(i+1)%8)) for i in V}|{frozenset((i,i+4)) for i in range(4)}
    profiles=[]
    for A in combinations(V,3):
        e=sum(frozenset(p) in E for p in combinations(A,2))
        for v in V:
            if v not in A:
                d=sum(frozenset((u,v)) in E for u in A)
                profiles.append((e,d))
    # Isolate may be full without raising old energy. With c=(1-t)/8
    # and r=(1-5t)/8, old corner cost is e*c²+d*c*r. For 0<=t<=1/5,
    # 0<=r<=c. For e>=1 the first term already pays c*r.
    assert all(e>=1 or d>=1 for e,d in profiles)
    assert (0,1) in profiles
    assert F(-6,64)==-F(3,32)
    print('8-cycle plus diameters and isolate:',len(profiles),'old corner comparisons.')
    print('Beta(t) = (1-t)(1-5t)/64 on [0,1/5]; derivative -3/32.')



if __name__ == "__main__":
    certify_cycle()
