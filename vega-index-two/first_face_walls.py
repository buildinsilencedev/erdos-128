from fractions import Fraction as F
from itertools import combinations_with_replacement
import re
import first_face_rules as prev
A,E=prev.A,prev.E

N=7
Z=(F(0),)*N
B=F(18,25)

def axis(i,k=1):
    return tuple(F(k*(j==i)) for j in range(N))
UNIT=[axis(i) for i in range(N)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cap(v):
    x,y,u,t,z,a,c=v
    w=2-x-y-u-t
    return (z-x,a,2-z-u,2-z-t,c,x,y,u,t,w,z,x+u+t-a-c)

def affine(fun):
    b=fun(Z)
    return tuple(fun(e)-b for e in UNIT),b

def value(l,v):
    a,b=l
    return dot(a,v)+b

def full_rank(rows):
    m=[list(row) for row in rows]
    rank=0
    for j in range(N):
        i=next((i for i in range(rank,len(m)) if m[i][j]),None)
        if i is not None:
            m[rank],m[i]=m[i],m[rank]
            u=m[rank][j]
            for k in range(rank+1,len(m)):
                if m[k][j]:
                    p=m[k][j]
                    m[k]=[u*a-p*b for a,b in zip(m[k],m[rank])]
            rank+=1
    return rank==N

def clip(vertices,used,line):
    # A new vertex lies on a crossing old edge. Checking all
    # crossing pairs and keeping full active rank is exact.
    vals={v:value(line,v) for v in vertices}
    pos=[v for v in vertices if vals[v]>0]
    neg=[v for v in vertices if vals[v]<0]
    out={v for v in vertices if vals[v]>=0}
    for a in pos:
        for b in neg:
            v=tuple((vals[a]*y-vals[b]*x)/(vals[a]-vals[b]) for x,y in zip(a,b))
            if v in out:continue
            tight=[u for u,c in used if dot(u,v)+c==0]
            if len(tight)>=N-1 and full_rank(tight+[line[0]]):
                out.add(v)
    return out

def cuts(verts,used,lines):
    used=list(used)
    for l in lines:
        verts=clip(verts,used,l)
        used.append(l)
    return verts,used

def base():
    vs={Z,*[axis(i,6) for i in range(N)]}
    used=[(e,0) for e in UNIT]+[((F(-1),)*N,F(6))]
    inequalities=[affine(lambda v,i=i:cap(v)[i]) for i in range(12)]
    inequalities+=[affine(lambda v,r=row:dot(r,cap(v))-2) for row in A]
    inequalities += [affine(lambda v:cap(v)[8]+cap(v)[9]-1),
                     affine(lambda v:1-cap(v)[6]-cap(v)[7]),
                     affine(lambda v:v[5]+cap(v)[0]-1),
                     affine(lambda v:v[6]+cap(v)[0]-1)]
    return cuts(vs,used,inequalities)

def chart(vs,used,wall,branch,order):
    f={"L":lambda v:v[5]-v[4]+v[1],
       "R":lambda v:v[6]-v[4]+cap(v)[9],
       "D":lambda v:v[6]-1+cap(v)[0]}[wall]
    ls=[affine(f),affine(lambda v:-f(v))]
    if branch=="both":
        ls.append(affine(lambda v:1+v[0]-v[5]-v[6]))
        if order:
            ls.append(affine(lambda v:order*(v[1]-cap(v)[9])))
    else:
        ls.append(affine(lambda v:v[5]+v[6]-1-v[0]))
        ls.append(affine(lambda v:(v[3]-v[2]) if branch=="p1" else (v[2]-v[3])))
    vs,_=cuts(vs,used,ls)
    return sorted(vs)

L_SPECIAL="""B642C642D31E711F8G366
A359B727C634E330G350
A549B707C451F230G463
A829B459C659E1G452
A719B431C627D152E58G413
A549B468C669D188E108G418
A527B311C478D180F128G776
A428B186C492D203E147F142G802
A575B278C615D58E81G793
A530B178C648D50E147G847
A447C635D89E210G1019
A997B159C776D118G350
A409B144C663D21E244G919
A300B822C539E358G381""".split()
R_SPECIAL="""A12B43C50D9F11G55
A54B12C50D9G55
A43B23C50D9G55
A37B23C56D9G55
A30B12C50D9G79
A19B12C50D9E20G70
A32B12C50D21G65
A54B12C50D9G55
A27C50D21G82
A54B12C50D9G55
A44B16C50D15G55
A15B33C50D8G74
A24B42C50D9G55""".split()

def profile(v,a,branch):
    w=cap(v)
    if a=='A':
        x=[w[i] if 6<=i<=9 else F(0) for i in range(12)]
        if branch=="both":
            x[1]=w[1];x[4]=w[4]; k=11
        else:
            j,k=(1,4) if branch=="p1" else (4,1)
            x[j]=w[j]
        x[k]=3-sum(x)
    else:
        i,j={"B":(0,2),"C":(1,4),"D":(1,7),
             "E":(2,1),"F":(2,8),"G":(3,9)}[a]
        x=[w[k] if k in prev.MASKS[i] else F(0) for k in range(12)]
        extra=3-sum(x)
        assert extra<=0 if a=="B" else extra>=0
        x[j]+=extra
    assert sum(x)==3 and x[10]==0 and all(0<=u<=v for u,v in zip(x,w)), (v,a,x)
    return x

def parse(text):
    chunks=re.findall(r"([A-G])(\d*)",text)
    c={a:int(n or 1) for a,n in chunks}
    assert len(c)==len(chunks) and sum(c.values())>0
    return {a:F(n,sum(c.values())) for a,n in c.items()}

def fields():
    d=["A4B4"]*12
    for i,s in zip((1,4,5,7),("A3B4E1","A3B5","A3B5","A3B4C1")):
        d[i-1]=s
    return [
        ("L","both",1,["A1G4"]*9),("L","both",-1,L_SPECIAL),
        ("L","p1",0,d),("L","p4",0,["A1B2"]*12),
        ("R","both",1,["A1G4"]*11),("R","both",-1,R_SPECIAL),
        ("R","p1",0,["A1B1"]*11),("R","p4",0,["A1B1"]*7),
        ("D","both",0,["B1C2"]*7),("D","p1",0,["A1B1C1"]*5),
        ("D","p4",0,["B"]*4)]

def dot_map(prob,vals):
    return sum(p*vals[a] for a,p in prob.items())

def main():
    vs,used=base()
    counts=eq=0
    least=B
    print("Base hardened vertices",len(vs),flush=True)
    for wall,branch,order,rules in fields():
        v=chart(vs,used,wall,branch,order)
        assert len(v)==len(rules),(wall,branch,order,len(v),len(rules),v)
        assert all(sum(cap(p))==6 and min(cap(p))>=0 and sum(cap(p)[5:10])==2
                   and all(dot(row,cap(p))>=2 for row in A)
                   and all(dot(A[j],cap(p))==2 for j in (0,1,4)) for p in v)
        print("Chart",wall,branch,order,"vertices",len(v),flush=True)
        pi=[parse(s) for s in rules]
        hs={a:[profile(p,a,branch) for p in v] for a in set().union(*pi)}
        pairs={}
        for j,k in combinations_with_replacement(range(len(v)),2):
            pairs[j,k]={}
            for a,p in hs.items():
                mid=[(l+r)/2 for l,r in zip(p[j],p[k])]
                direct=lambda w:sum(w[l]*w[r] for l,r in E)
                polarized=2*direct(mid)-(direct(p[j])+direct(p[k]))/2
                assert polarized==prev.B(p[j],p[k])
                pairs[j,k][a]=polarized
        old_eq=eq
        old_count=counts
        for i,j,k in combinations_with_replacement(range(len(v)),3):
            c=(dot_map(pi[i],pairs[j,k])+dot_map(pi[j],pairs[i,k])+dot_map(pi[k],pairs[i,j]))/3
            assert c<=B, (wall,branch,order,(i,j,k),c,tuple(v[t] for t in (i,j,k)))
            counts+=1
            if c==B:eq+=1
            else:least=min(least,B-c)
        print("  coefficients",counts-old_count,"equalities",eq-old_eq,flush=True)
    assert (counts,eq,least)==(2703,7,F(1,129600))
    print("Total coefficients",counts,"equalities",eq,"smallest positive gap",least)

if __name__=="__main__":
    main()
