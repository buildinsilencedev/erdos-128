from fractions import Fraction as F
from itertools import combinations_with_replacement
import re
import first_face_walls as hc
A,E=hc.A,hc.E
B=F(18,25)

def cap(rec):
    x,y,u,v,z,p1=rec
    w=2-x-y-u-v
    ell=p1+y-z
    b=2-z-u-v-ell
    return (y+w,p1,v+ell,u+b,z+b-w,x,y,u,v,w,z,u+v-z)

def delta(rec):
    P,a,U,V,c,x,y,u,v,w,z,r=cap(rec)
    d=(x+P-1,1+y-P-U,1+u-a-V-r,1+v-U-c-r,1+w-P-V)
    assert d[2]-d[1]==hc.dot(A[6],cap(rec))-2
    assert d[3]-d[4]==hc.dot(A[9],cap(rec))-2
    assert d[1]+d[4]==z-P
    return d

def polytope():
    hc.N=6
    hc.Z=(F(0),)*6
    hc.UNIT=[hc.axis(i) for i in range(6)]
    start={hc.Z,*[hc.axis(i,6) for i in range(6)]}
    rows=[(v,0) for v in hc.UNIT]+[((F(-1),)*6,F(6))]
    constraints=[hc.affine(lambda v,i=i:cap(v)[i]) for i in range(12)]
    constraints += [hc.affine(lambda v,row=row:hc.dot(row,cap(v))-2) for row in A]
    return hc.cuts(start,rows,constraints)

def chamber(base,rows,sgn,split=None):
    extra=[hc.affine(lambda w,i=i,s=s:s*delta(w)[i]) for i,s in enumerate(sgn,1)]
    if split is not None:
        f,sign=split
        extra.append(hc.affine(lambda v:sign*f(v)))
    v,_=hc.cuts(base,rows,extra)
    return sorted(v,key=lambda q:(*q[:5],q[5]+q[1]-q[4]))

PLUS="""A17E4F9 A17E6F7 A17E6F7 A19E3F8 A19E3F8 A19E3F8
A17E4F9 A17E5F8 A19E3F8 A19E3F8 A19E3F8""".split()

MINUS="""A259E35F187G239 A192E83F245G200 A255E111F288G66 A372E160F188
A224E162F242G92 A235E111F310G64 A366E63F225G66 A365E35F253G67
A434E35F185G66 A325E35F185G175 A289E125F242G64 A399E35F185G101
A369E102F185G64 A358E35F261G66""".split()

ACTIONS=dict(zip("ABCDEFGHIJ",[(489,9),(933,3),(933,4),(978,2),(978,3),
                               (2922,4),(421,9),(2410,9),(2890,5),(874,11)]))

def profile(p,a):
    w=cap(p)
    mask,j=ACTIONS[a]
    assert not mask&(1<<j)
    h=[w[i] if mask&(1<<i) else F(0) for i in range(12)]
    h[j]=3-sum(h)
    assert sum(h)==3 and h[10]==0 and all(0<=x<=c for x,c in zip(h,w)),(a,p,h,w)
    return h

def energy(h):
    return sum(h[i]*h[j] for i,j in E)

def bilinear(a,b):
    mid=tuple((x+y)/2 for x,y in zip(a,b))
    M=2*energy(mid)-(energy(a)+energy(b))/2
    assert M==sum(a[i]*b[j]+a[j]*b[i] for i,j in E)/2
    return M

def parse(text):
    tokens = re.findall(r"([A-J])(\d+)",text)
    assert text=="".join(a+k for a,k in tokens)
    assert len({a for a,k in tokens})==len(tokens) and all(int(k)>0 for a,k in tokens)
    total=sum(int(k) for a,k in tokens)
    return {a:F(int(k),total) for a,k in tokens}

def main():
    base,rows=polytope()
    rel=lambda v:v[1]-cap(v)[9]
    d0=lambda v:delta(v)[0]
    configs=[
       ("++++",(1,1,1,1),None,["A3B1C2D1"]*15,120,F(5,7),2),
       ("-+++ y>=w",(-1,1,1,1),(rel,1),PLUS,286,B,3),
       ("-+++ y<=w",(-1,1,1,1),(rel,-1),MINUS,560,B,3),
       ("--++ delta0>=0",(-1,-1,1,1),(d0,1),["A1G1H1I4"]*10,55,F(5,7),2),
       ("--++ delta0<=0",(-1,-1,1,1),(d0,-1),["G1J3"]*9,45,F(23,32),2)]
    totals=[]
    for name,sgn,split,laws,nc,want,degree in configs:
        vs=chamber(base,rows,sgn,split)
        assert len(vs)==len(laws),(name,len(vs),len(laws),vs)
        for v in vs:
            w=cap(v)
            assert sum(w)==6 and sum(w[5:10])==2 and min(w)>=0
            assert all(hc.dot(row,w)>=2 for row in A)
            assert all(hc.dot(A[i],w)==2 for i in (0,2,3,11))
            assert all(s*d>=0 for s,d in zip(sgn,delta(v)[1:]))
        pi=[parse(p) for p in laws]
        action={a:[profile(v,a) for v in vs] for a in set().union(*pi)}
        T={(i,j):{a:bilinear(h[i],h[j]) for a,h in action.items()}
          for i,j in combinations_with_replacement(range(len(vs)),2)}
        if degree==2:
            assert all(p==pi[0] for p in pi)
            records=[(hc.dot_map(pi[0],s),t) for t,s in T.items()]
        else:
            records=[((hc.dot_map(pi[i],T[j,k])+hc.dot_map(pi[j],T[i,k])
                         +hc.dot_map(pi[k],T[i,j]))/3,(i,j,k))
                     for i,j,k in combinations_with_replacement(range(len(vs)),3)]
        for val,ids in records:
            assert val<=B,(name,ids,val,[vs[i] for i in ids])
        vals=[c for c,_ in records]
        assert len(vals)==nc and max(vals)==want,(name,len(vals),max(vals),nc,want)
        totals.extend(vals)
        print(name,"vertices",len(vs),"coefficients",len(vals),"maximum",max(vals),
              "ties",vals.count(B),flush=True)
    gap=min(B-c for c in totals if c<B)
    assert len(totals)==1066 and totals.count(B)==4 and gap==F(1,64800)
    print("Total coefficients",len(totals),"ties",totals.count(B),"smallest positive gap",gap)

if __name__=="__main__":
    main()
