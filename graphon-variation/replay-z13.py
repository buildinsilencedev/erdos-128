"""Independent integer/rational enumeration for the two step-graphon controls."""
from fractions import Fraction as F
from itertools import combinations


def certify_z13():
    V=tuple(range(13))
    S=(0,2,4,6)
    D={1,5,8,12}
    E={frozenset((i,j)) for i,j in combinations(V,2) if (j-i)%13 in D}
    aut={a for a in range(1,13) if {a*d%13 for d in D}==D}
    assert aut=={1,5,8,12}
    I={frozenset((a*x+b)%13 for x in S) for a in aut for b in V}
    assert len(I)==26 and all(not (frozenset(p) in E) for A in I for p in combinations(A,2))
    assert all(not all(frozenset(p) in E for p in combinations(A,2)) for A in combinations(V,3))
    target=(12,4,-28)
    M=1000
    assert 12+F(14,M)<13<14-F(14,M)
    compares=0
    old_opt=0
    optimal_linear=[]
    exact_attainers=0
    least_bernstein=None
    for full in combinations(V,6):
        A=set(full)
        edge_count=sum(frozenset(p) in E for p in combinations(A,2))
        for v in V:
            if v in A: continue
            degree=sum(frozenset((v,j)) in E for j in A)
            old_cost=4*edge_count+2*degree
            if old_cost==target[0]:
                old_opt+=1
                assert degree==2
            features=sorted((len(A & N),int(v in N)) for N in I)
            # All new types have mass t/26. Sorting by (full old neighbors,
            # pivot-neighbor bit) is valid since 0 < pivot occupation < 2(1-t)
            # in units 1/26 for this entire interval.
            a=b=0
            best_slope=None
            for k in range(27):
                if k:
                    x,y=features[k-1]
                    a+=x
                    b+=y
                r=12-k
                assert 1-14*F(1,M)>0 and 1+12*F(1,M)<2-2*F(1,M)
                q=(old_cost,-8*edge_count+(2*r-2)*degree+2*a+b,
                   4*edge_count-2*r*degree-2*a+r*b)
                A0,A1,A2=(x-y for x,y in zip(q,target))
                # Bernstein coefficients of the difference on [0,1/M],
                # scaled by 2M².
                bern=(2*M*M*A0,2*M*M*A0+M*A1,
                      2*M*M*A0+2*M*A1+2*A2)
                assert min(bern)>=0,(full,v,k,q)
                least_bernstein=min(bern) if least_bernstein is None else min(least_bernstein,*bern)
                compares+=1
                exact_attainers+=q==target
                best_slope=q[1] if best_slope is None else min(best_slope,q[1])
            if old_cost==target[0]:
                optimal_linear.append(best_slope)
    assert compares==324324 and old_opt==52 and exact_attainers>0
    assert set(optimal_linear)=={4}
    t=F(1,1000)
    v=sum(a*t**i for i,a in enumerate(target))/676
    assert v==F(3000993,169000000) and F(target[1],676)==F(1,169)
    print('Z13:',len(I),'independent types,',compares,'exact corner comparisons,',old_opt,'base optimal corners.')
    print('Scaled Bernstein minimum:',least_bernstein,'exact polynomial attainers:',exact_attainers)
    print('Beta(t) = (12+4t-28t²)/676 on [0,1/1000].')
    print('Derivative 1/169; beta(1/1000) =',v)



if __name__ == "__main__":
    certify_z13()
