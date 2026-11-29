from fractions import Fraction as F
from itertools import combinations_with_replacement
import first_face_walls as hardened
A,E=hardened.A,hardened.E
B=F(18,25)

def coords(v):
    x,y,u,t,z=v
    w=2-x-y-u-t
    return x,y,u,t,w,z,z-y,z-w

def expanded(v):
    x,y,u,t,w,z,a,c=coords(v)
    return x,y,u,t,z,a,c

def k(v):
    x,y,u,t,w,z,a,c=coords(v)
    return 1+x-a-c

def polytopes(reflect=True):
    hardened.N=5
    hardened.Z=(F(0),)*5
    hardened.UNIT=[hardened.axis(i) for i in range(5)]
    vs={hardened.Z,*[hardened.axis(i,6) for i in range(5)]}
    rows=[(v,0) for v in hardened.UNIT]+[((F(-1),)*5,F(6))]
    def breaks(v):
        x,y,u,t,w,z,a,c=coords(v)
        return [w,1-z,z-x-u,z-x-t,2-z-y-t,2-z-u-w,u+t+z-2]
    n=len(breaks(hardened.Z))
    affine=hardened.affine
    common,rows=hardened.cuts(vs,rows,[affine(lambda v,i=i:breaks(v)[i]) for i in range(n)])
    plus=[affine(lambda v:1-coords(v)[3]-coords(v)[4]),
          affine(lambda v:1-v[1]-v[2])]
    minus=[affine(lambda v:1-2*v[4]+v[0]+coords(v)[4])]
    for branch in ("add-r","equal-trims","paired-negative"):
        clauses=minus if branch=="paired-negative" else plus+[affine(k if branch=="add-r" else lambda v:-k(v))]
        if reflect and branch=="add-r":
            clauses=clauses+[affine(lambda v:v[1]-coords(v)[4])]
        verts,_=hardened.cuts(common,rows,clauses)
        yield branch,sorted(verts)

def direct(h):
    return sum(h[i]*h[j] for i,j in E)

def profiles(v,branch):
    x,y,u,t,w,z,a,c=coords(v)
    v0=expanded(v)
    cap=hardened.cap(v0)
    assert sum(cap)==6 and sum(cap[5:10])==2 and min(cap)>=0
    assert all(hardened.dot(row,cap)>=2 for row in A)
    assert all(hardened.dot(A[i],cap)==2 for i in (0,1,4))
    P,U,V=z-x,2-z-u,2-z-t
    d1,d2,d3,d4=1-t-w,P+c-1,P+a-1,1-y-u
    assert d2-d1>=P-V>=0 and d3-d4>=P-U>=0 and d1+d4==x
    if branch=="paired-negative":
        assert d1<=0 and d2<=0
        f1=hardened.profile(v0,'B',"both")
        f2=[cap[i] if i in hardened.prev.MASKS[1] else F(0) for i in range(12)]
        f2[11]+=d2
        hs=[f1,f2]
        assert direct(f1)==P*w+U*t+(1-t-w)*t
        assert direct(f2)==V*w+(x+u+t+P-1)*(x+t)-t*a
    else:
        assert min(d1,d2,d3,d4)>=0
        f0=[cap[i] if 6<=i<=9 else F(0) for i in range(12)]
        if branch=="add-r":
            assert k(v)>=0
            f0[1]=a;f0[4]=c;f0[11]=k(v)
            assert direct(f0)==u*a+t*c+(u+t)*k(v)
        else:
            assert k(v)<=0
            f0[1]=a+k(v)/2;f0[4]=c+k(v)/2
            assert direct(f0)==u*a+t*c+(u+t)*k(v)/2
        f1=[cap[i] if i in hardened.prev.MASKS[0] else F(0) for i in range(12)]
        f1[6]+=d1
        f4=hardened.profile(v0,'G',"both")
        hs=[f0,f1,f4]
        assert direct(f1)==P*w+U*t+d1*(P+U)
        assert direct(f4)==P*y+V*u+d4*(P+V)
    assert all(sum(h)==3 and h[10]==0 and all(0<=d<=c for d,c in zip(h,cap)) for h in hs)
    return hs

def average(vertices,branch):
    probs = (F(1,5),F(4,5)) if branch=="paired-negative" else (F(1,5),F(2,5),F(2,5))
    return sum(p*direct(x) for p,x in zip(probs,profiles(vertices,branch)))

def check(kind,v,vertices,pairs,best):
    assert len(v)==vertices,(kind,len(v),vertices)
    d=[average(x,kind) for x in v]
    scores=[]
    for i,j in combinations_with_replacement(range(len(v)),2):
        mid=tuple((a+b)/2 for a,b in zip(v[i],v[j]))
        val=2*average(mid,kind)-(d[i]+d[j])/2
        scores.append(val)
        assert val<=B,(kind,v[i],v[j],val)
    assert len(scores)==pairs and max(scores)==best, (kind,max(scores),best)
    print(kind,"vertices",len(v),"pairs",len(scores),"maximum",max(scores),"normalized",max(scores)/36,flush=True)

def main():
    for (kind,v),want in zip(polytopes(),[(9,45,F(57,80)),(9,45,F(7,10)),(6,21,F(7,10))]):
        check(kind,v,*want)
    print("Unreduced add-r chart:")
    kind,v=next(polytopes(False))
    check(kind,v,11,66,F(57,80))
    assert F(57,80)/36==F(19,960)<F(1,50)
    print("Normalized maximum for the last two sign cases:",F(19,960))

if __name__=='__main__':
    main()
