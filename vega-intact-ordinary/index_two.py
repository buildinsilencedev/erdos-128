"""Exact graph, generator and copositive certificate replay."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from struct import Struct

N=13
EDGES=sorted({tuple(sorted(e)) for e in (
    [(i,(i+2)%5) for i in range(5)]
    + [(i,j+i//2) for i in range(5) for j in (5,8)]
    + [(5+i,8+j) for i in range(3) for j in range(3) if i!=j]
    + [(11,j) for j in (5,6,7,12)]
    + [(12,j) for j in (8,9,10)]
)})
A=[[int(tuple(sorted((i,j))) in EDGES) for j in range(N)] for i in range(N)]
M=[[3*x-1 for x in row] for row in A]
FULL=[(0,3),(11,12),(4,)]
for j,k in [(1,0),(2,3),(7,12),(10,11)]:
    FULL += [(j,),(j,k)]
for j,k,t in [(5,3,12),(6,0,12),(8,3,11),(9,0,11)]:
    FULL += [(j,),(j,k),(j,t),(j,k,t)]

LIMIT=F(1,50)
DIGEST='afafaa186bf8dad50d6c82c6f2e41f3adbbb18d0b1669361fa2d2e0f26a1a67f'

def degree(w):
    return [sum(a*b for a,b in zip(row,w)) for row in A]

def eliminate():
    work=[[F(x) for x in row]+[F(i==j) for j in range(N)] for i,row in enumerate(M)]
    det=F(1)
    for j in range(N):
        i=next(i for i in range(j,N) if work[i][j])
        if i!=j:
            work[i],work[j]=work[j],work[i]
            det=-det
        p=work[j][j]
        det*=p
        work[j]=[x/p for x in work[j]]
        for i in range(N):
            if i!=j:
                p=work[i][j]
                work[i]=[x-p*y for x,y in zip(work[i],work[j])]
    assert det==-531441
    inv=[[3*x for x in row[N:]] for row in work]
    assert all(sum(M[i][k]*inv[k][j] for k in range(N))==3*(i==j)
               for i in range(N) for j in range(N))
    for i,terms in {0:{0:1,3:-1,2:1,5:1,8:1},3:{0:-1,3:1,1:1,6:1,9:1},
                    11:{11:1,12:-1,5:1,6:1,7:1},12:{11:-1,12:1,8:1,9:1,10:1}}.items():
        assert inv[i]==[terms.get(j,0) for j in range(N)]
    assert min(x for i,row in enumerate(inv) if i not in (0,3,11,12) for x in row)>=0
    print('Graph: 28 edges, triangle-free, det(3A-J)=-531441')
    return inv

class Reader:
    def __init__(self,b):
        self.b=b
        self.offset=0

    def take(self,n):
        b=self.b[self.offset:self.offset+n]
        assert len(b)==n
        self.offset+=n
        return b

    def read(self,pattern):
        form=Struct('<'+pattern)
        return form.unpack(self.take(form.size))

def generators(inv):
    caps=[]
    for support in FULL:
        s=[int(j in support) for j in range(N)]
        t=tuple(sum(x*y for x,y in zip(row,s)) for row in inv)
        assert min(t)>=0 and sum(t)>0
        assert [3*d-sum(t) for d in degree(t)]==[3*x for x in s]
        caps.append(t)
    return caps

def packet(reader,inv):
    v,n,m,f,K=reader.read('BBBBI')
    assert (v,n,m,f)==(13,27,74,58)
    T=[tuple(reader.take(v)) for _ in range(n)]
    C=[tuple(reader.take(v)) for _ in range(n)]
    sizes=list(map(sum,T))
    assert T==generators(inv) and C==T and all(s>0 for s in sizes)
    weights=reader.read(f'{m}H')
    assert m>0 and all(weights)
    outcomes=[tuple(zip(*(reader.take(n) for _ in range(v)))) for _ in range(m)]
    for o in outcomes:
        assert all(sum(h)==size and all(x<=2*c for x,c in zip(h,cap))
                   for h,size,cap in zip(o,sizes,C))
    assert K>0
    correction=[[F(0)]*n for _ in range(n)]
    for _ in range(f):
        i,j,a,b,u=reader.read('BBBBH')
        assert i<n and j<n and i!=j and u>0
        d=F(u,K)
        correction[i][i]+=d*a*a
        correction[j][j]+=d*b*b
        correction[i][j]-=d*a*b
        correction[j][i]-=d*a*b
    edges=[(i,j) for i,j in EDGES if j<v]
    values=[]
    pairs=list(combinations_with_replacement(range(n),2))
    for i,j in pairs:
        cost=F(sum(w*sum(o[i][x]*o[j][y]+o[i][y]*o[j][x] for x,y in edges)
                   for w,o in zip(weights,outcomes)),8*sum(weights)*sizes[i]*sizes[j])
        values.append(cost+correction[i][j])
    got=(n,len(pairs),m,sum(weights),f,max(values))
    want=(27,378,74,1644,58,F(3551,177552))
    assert got==want,(got,want)
    assert max(values)<LIMIT
    print(*got,'gap',LIMIT-max(values))

def main():
    assert len(EDGES)==28 and all(not(A[i][j] and A[j][k] and A[k][i])
                                  for i,j,k in combinations(range(N),3))
    inv=eliminate()
    data=Path(__file__).with_name('index-two.bin').read_bytes()
    assert sha256(data).hexdigest()==DIGEST
    r=Reader(data)
    packet(r,inv)
    assert r.offset==len(data)

if __name__=='__main__':
    main()
