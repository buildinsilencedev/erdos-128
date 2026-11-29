from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import first_face_walls as hc

E = {(i,(i+1)%5) for i in range(5)}
E |= {(i,5+(i+j)%5) for i in range(5) for j in (-1,1)}
E |= {(i,10) for i in range(5,10)}
E |= {(i,11) for i in (0,5,7,8)}
E = sorted({tuple(sorted(e)) for e in E})
A = tuple(tuple(int(tuple(sorted((i,j))) in E) for j in range(12))
          for i in range(12))
assert set(E) == {tuple(sorted(e)) for e in hc.E}
B = F(18,25)

def cap(rec):
    x,y,u,v,z,t0,r = rec
    w = 2-x-y-u-v
    return (t0-x,2-z-r-y,2-z-u,2-t0-v,z-w,x,y,u,v,w,z,r)

def delta(rec):
    p = cap(rec)
    return tuple(1+p[i+5]-p[(i-1)%5]-p[(i+1)%5]-(p[11] if i in (0,2,3) else 0)
                 for i in range(5))

def polytope():
    rows = [(e,0) for e in hc.UNIT]+[((F(-1),)*7,F(6))]
    constraints = [hc.affine(lambda v,i=i:cap(v)[i]) for i in range(12)]
    constraints += [hc.affine(lambda v,row=row:hc.dot(row,cap(v))-2) for row in A]
    return hc.cuts({hc.Z,*[hc.axis(i,6) for i in range(7)]},rows,constraints)

def chart(base,rows,pattern,split=0):
    extra = [hc.affine(lambda v,i=i,s=s:s*delta(v)[i])
             for i,s in enumerate((1 if c=='+' else -1 for c in pattern),1)]
    if split:
        extra.append(hc.affine(lambda v:split*delta(v)[0]))
    points, all_rows = hc.cuts(base,rows,extra)
    return sorted(points), all_rows

def profile(w,mask,k):
    assert not mask & (1<<k)
    h = [w[i] if mask & (1<<i) else F(0) for i in range(12)]
    h[k] = 3-sum(h)
    assert sum(h)==3 and h[10]==0 and all(0<=x<=a for x,a in zip(h,w)), (w,mask,k,h)
    return tuple(h)

def cross(a,b):
    return sum(a[i]*b[j]+a[j]*b[i] for i,j in E)/2

def energy(a):
    return cross(a,a)

charts = [
    ('++++',0,[(12,489,9),(1,933,3),(9,933,6),(3,2930,7)],B),
    ('--++',0,[(1,421,9),(2,2410,9),(1,2898,3),(1,2920,1)],F(32,45)),
    ('-++-',0,[(3,233,8),(4,421,9),(1,2802,8)],F(23,32)),
    ('++--',1,[(1,361,7),(1,933,6),(1,2740,6),(4,2772,5)],F(5,7)),
    ('++--',-1,[(5,425,6),(17,756,11),(2,933,4),(1,933,6)],B),
    ('-+++',1,[(1,421,9),(1,3026,3)],F(11,16)),
    ('+++-',1,[(1,361,7),(2,756,8),(1,933,6),(1,2804,0),(2,3026,2)],F(5,7)),
]

def verify_fixed(base,rows):
    all_coeff = []
    covered = {name for name,_,_,_ in charts}
    for name in map(''.join,product('+-',repeat=4)):
        if name not in covered:
            points,_ = chart(base,rows,name)
            # The strict sign pattern is realizable iff the vertex average
            # has every indicated inequality strict. Boundaries are covered
            # by applying this test to the relative interior of the full face.
            assert not points or any(all(delta(v)[i]==0 for v in points)
                                     for i in range(1,5)), (name,points)
    assert any(all(d != 0 for d in delta(v)[1:]) for v in base) or all(
        any(delta(v)[i]!=0 for v in base) for i in range(1,5))
    for name,split,law,expected in charts:
        vs,_ = chart(base,rows,name,split)
        ws = list(map(cap,vs))
        assert all(sum(w)==6 and min(w)>=0 and min(hc.dot(row,w) for row in A)>=2
                   and all(hc.dot(A[i],w)==2 for i in (0,4,3))
                   for w in ws)
        den = sum(n for n,_,_ in law)
        hs = [[profile(w,M,k) for _,M,k in law] for w in ws]
        vals = [sum(n*cross(x,y) for (n,_,_),x,y in zip(law,a,b))/den
                for a,b in combinations_with_replacement(hs,2)]
        assert max(vals)==expected,(name,split,len(vs),max(vals),expected)
        print(name,split,len(vs),len(vals),max(vals),vals.count(B),flush=True)
        all_coeff.extend(vals)
    assert len(all_coeff)==616 and all_coeff.count(B)==7


def scale(v):
    return tuple(F(6*x,sum(v)) for x in v)

def anchor(name):
    return scale((2,1,2,1,1,0,1,1,2,1,2,1) if name=='-+++'
                 else (2,1,1,2,1,0,1,2,1,1,2,1))

def rec(w):
    return (*w[5:9],w[10],w[0]+w[5],w[11])

if __name__ == '__main__':
    verify_fixed(*polytope())
