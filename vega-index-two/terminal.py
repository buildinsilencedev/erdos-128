from fractions import Fraction as F
from itertools import combinations
import capacity as old

def template():
    C={(min(i,(i+1)%5),max(i,(i+1)%5)) for i in range(5)}
    C.update((i,5+(i+j)%5) for i in range(5) for j in (1,-1))
    C.update((i,10) for i in range(5,10))
    C.update((i,11) for i in (0,5,7,8))
    a=tuple(tuple(int(tuple(sorted((i,j))) in C) for j in range(12)) for i in range(12))
    assert not any(a[i][j] and a[i][k] and a[j][k] for i,j,k in combinations(range(12),3))
    return a,sorted(C)

def iso(a,b):
    def step(f):
        i=len(f)
        if i==len(a):return f
        for v in range(len(b)):
            if v not in f and sum(a[i])==sum(b[v]) and all(a[i][j]==b[v][w] for j,w in enumerate(f)):
                q=step(f+(v,))
                if q is not None:return q
        return None
    return step(())

def rank(rows):
    rows=[list(map(F,r)) for r in rows]
    h=0
    for j in range(len(rows[0])):
        p=next((k for k in range(h,len(rows)) if rows[k][j]),None)
        if p is not None:
            rows[h],rows[p]=rows[p],rows[h]
            for k in range(h+1,len(rows)):
                s=rows[k][j]/rows[h][j]
                rows[k]=[x-s*y for x,y in zip(rows[k],rows[h])]
            h+=1
    return h

def faces(a,vs):
    outside=(0,1,2,3,4,10,11)
    deg=[[old.dot(row,w) for row in a] for w in vs]
    fs={}
    for mask in range(1<<len(outside)):
        T=tuple(v for j,v in enumerate(outside) if mask&(1<<j))
        U=[v for v in range(12) if v!=10 and not any(a[t][v] for t in T)]
        ind=frozenset(i for i,w in enumerate(vs) if all(deg[i][t]==F(1,3) for t in T)
                      and not any(w[v] for v in U))
        if ind:
            fs.setdefault(ind,[]).append(T)
    return [(T,ind) for ind,T in fs.items() if not any(ind<x for x in fs)]

def main():
    a,e=template()
    b,_,q=old.template(2,0,1)
    p=iso(a,b); assert p and all(a[i][j]==b[p[i]][p[j]] for i in range(12) for j in range(12))
    c,_,_=old.template(2,1,0)
    t=iso(a,c);assert t and all(a[i][j]==c[t[i]][t[j]] for i in range(12) for j in range(12))
    old.D=F(1,3)
    v,*_=old.vertices(b,q)
    vs=[tuple(w[i] for i in p) for w in v]
    assert len(vs)==17
    fs=faces(a,vs)
    assert len(fs)==7
    print("Singly deleted isomorphisms",p,t)
    for T,ind in fs:
        zeros=[i for i in range(12) if all(vs[j][i]==0 for j in ind)]
        print(T, "vertices",len(ind),"zeros",zeros,"dimension",rank([(1,)+vs[i] for i in ind])-1)
    reflect=tuple((i//5)*5+(-i)%5 for i in range(10))+(10,11)
    assert all(a[i][j]==a[reflect[i]][reflect[j]] for i in range(12) for j in range(12))
    vi={w:i for i,w in enumerate(vs)}
    def image(ids):
        return frozenset(vi[tuple(vs[j][k] for k in reflect)] for j in ids)
    keys={ids for _,ids in fs}
    assert all(image(ids) in keys for ids in keys)
    assert len({min(tuple(sorted(ids)),tuple(sorted(image(ids)))) for ids in keys})==5
    expected={((0,1,4),11,(),8),((0,3,4),12,(),8),((0,2,3,11),9,(),7)}
    actual=set()
    for ties,ids in fs:
        zero=tuple(i for i in range(12) if all(vs[j][i]==0 for j in ids))
        if ()==zero:
            for T in ties:
                if T!=(0,1,2):
                    actual.add((T,len(ids),zero,rank([(1,)+vs[i] for i in ids])-1))
    assert actual==expected
    zero_faces = {T for ties,ids in fs for T in ties
                  if all(vs[j][11]==0 for j in ids)}
    assert zero_faces=={(1,2,3),(2,3,4),(2,3,11)}
    return a,e,vs,fs

if __name__=="__main__":
    main()
