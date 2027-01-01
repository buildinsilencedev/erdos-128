"""Independent unit and double-capacity controls for the exact-quota second moment."""
from itertools import product, combinations
from fractions import Fraction as F
import json,sys
if not __debug__: raise RuntimeError()
pairs=list(combinations(range(5),2))
graphs=[('C5',5,2,lambda i,j:(i-j)%5 in (1,4)),('Petersen',10,1,lambda i,j:set(pairs[i]).isdisjoint(pairs[j])),('Clebsch',16,1,lambda i,j:(i^j) in {1,2,4,8,15})]
data={}
for name,n,w,adj in graphs:
    V=range(n)
    edges=[(i,j) for i,j in combinations(V,2) if adj(i,j)]
    assert edges and all(not adj(i,k) or not adj(j,k) for i,j in edges for k in V)
    def cost(x):return sum(x[i]*x[j] for i,j in edges)
    # An even total of identical integral capacities gives integral corner amounts.
    xs=[v for v in product(range(w+1),repeat=n) if 2*sum(v)==w*n and sum(0<a<w for a in v)<=1]
    b=min(map(cost,xs));mins=[x for x in xs if cost(x)==b]
    C=[F(sum(x[i]*x[j] for x in mins),len(mins)*w*w) for i,j in edges]
    assert len(set(C))==1
    rho=F(2*len(edges),n*n);beta=F(b,(n*w)**2)
    mean=F(2,n*n)*sum(C);second=F(2,n*n)*sum(z*z for z in C)
    assert rho*second==mean**2 and mean==2*beta
    data[name]={'minima':mins,'edges':edges,'joint':str(C[0]),'R2':str(mean)}
    print(name,len(xs),len(mins),'constant edge joint',C[0],'R2 = 2 beta =',mean)
    if name!='Clebsch':continue
    def parts(A):
        for a in combinations(sorted(A),4):
            a=set(a);b=A-a
            if all(not adj(i,j) for z in (a,b) for i,j in combinations(z,2)):yield a,b
    saved=[]
    for x in mins:
        A={i for i in V if x[i]};B=set(V)-A
        assert sum(adj(i,j) for i in A for j in B)==32
        a,b,c,d=next((a,b,c,d) for a,b in parts(A) for c,d in parts(B)
                     if all(sum(adj(i,j) for i in u for j in v)==12 for u,v in ((a,c),(b,d))))
        saved.append([sorted(z) for z in (a,c,b,d)])
    data[name]['paired_columns']=saved
    assert F(3,40)/2<F(12,256) and F(24,256)>F(61,800)
    assert F(5,24)**2*F(1,8)<F(3,40)**2
    print('Clebsch, two disjoint gain-12 legal exchanges at each of',len(saved),'minima')
with open(sys.argv[1],'w') as stream:json.dump(data,stream)
