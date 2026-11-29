from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm
from third_face import A, B, cap, chart, cross, delta, hc, polytope, profile, rec, scale

RECORDS = """
100110110010 110010011010 111110111010 111121111020 211110111120
211110121011 212210122122 212220222021 221221121130 222210122121
222211121121 222221221020 312230233032 313220223132 322220133132
322310132232 323220223131 323221222131 323331233142 332221132131
332232231030 333220223130 333221222130 343331233140 343332232140
423230234142 424341334152 432320143242 433431243252 443232232140
453343242150 543531253362 544332342141
""".split()

def t(w):
    return w[1]+w[4]

def u(w):
    return w[2]+w[4]

SPECS = [
    ('T>=1+x',[lambda w:t(w)-1-w[5]],[(1,722,8),(1,425,6)],23,F(3,4),F(11,16),93),
    ('1<=T<=1+x',[lambda w:t(w)-1,lambda w:1+w[5]-t(w)],
     [(1,882,7),(1,978,5),(1,2804,8),(1,933,6),(2,361,7),(1,425,6)],25,F(43,56),F(156,217),142),
    ('T<=1,U>=1',[lambda w:1-t(w),lambda w:u(w)-1],
     [(3,425,6),(2,2804,1),(1,2922,4),(1,1010,11)],16,F(16,21),F(156,217),50),
    ('T<=1,U<=1',[lambda w:1-t(w),lambda w:1-u(w)],
     [(8,933,6),(5,2804,1),(3,2922,4),(4,1010,11)],11,F(31,40),B,14),
]

def objective(w,v,law):
    return sum(n*cross(profile(w,M,k),profile(v,M,k)) for n,M,k in law)/sum(n for n,_,_ in law)

def exact_max(C):
    """Enumerate PD supports via rational positive Schur complements."""
    n=len(C)
    den=lcm(*(c.denominator for row in C for c in row))
    mat=[[int(c*den) for c in row] for row in C]
    best=max(mat[i][i] for i in range(n))
    count=0
    pd_count=n
    for a in range(n):
        d=[mat[i][a]-mat[a][a] for i in range(n)]
        H=[[mat[i][a]+mat[a][j]-mat[i][j]-mat[a][a] for j in range(n)] for i in range(n)]

        def visit(indices, inverse, y, candidates):
            nonlocal best,count,pd_count
            for pos,j in enumerate(candidates):
                v=[H[i][j] for i in indices]
                inv_v=[sum(h*x for h,x in zip(row,v)) for row in inverse]
                schur=H[j][j]-sum(x*z for x,z in zip(v,inv_v))
                if schur<=0:
                    continue
                pd_count+=1
                r=1/F(schur)
                last=(d[j]-sum(x*z for x,z in zip(v,y)))*r
                yp=[x-last*z for x,z in zip(y,inv_v)]+[last]
                ix=(*indices,j)
                if min(yp)>0 and sum(yp)<1:
                    count+=1
                    value=mat[a][a]+sum(d[i]*x for i,x in zip(ix,yp))
                    best=max(best,value)
                nxt=[k for k in candidates[pos+1:] if H[j][j]+H[k][k]-2*H[j][k]>0]
                if nxt:
                    ip=[tuple(h+z*w*r for h,w in zip(row,inv_v))+(-z*r,)
                        for row,z in zip(inverse,inv_v)]
                    ip.append(tuple(-z*r for z in inv_v)+(r,))
                    visit(ix,ip,yp,nxt)
        visit((),[],[],[j for j in range(a+1,n) if H[j][j]>0])
    return F(best,den), count, pd_count

def verify_fixed_identities(base):
    for w in map(cap,[hc.Z,*hc.UNIT,*base]):
        deficit=lambda mask:3-sum(c for i,c in enumerate(w) if mask & (1<<i))
        assert deficit(1010)==1-t(w)
        assert deficit(978)==1+w[5]-t(w)
        assert deficit(1012)==1-u(w)

def main():
    full,rows=polytope()
    base,rows=chart(full,rows,'+++-',-1)
    verify_fixed_identities(base)
    supplied={scale(tuple(map(int,s))) for s in RECORDS}
    redundant=scale(tuple(map(int,"433431243252")))
    assert len(supplied)==33
    for label,domain,law,nv,largest,mx,want_count in SPECS:
        v,_=hc.cuts(base,rows,[hc.affine(lambda p:f(cap(p))) for f in domain])
        ws=sorted(map(cap,v))
        eligible={w for w in supplied if min(f(w) for f in domain)>=0}
        assert set(ws) | ({redundant} if nv==25 else set())==eligible,(label,set(ws)-eligible,eligible-set(ws))
        for w in ws:
            p=rec(w)
            assert cap(p)==w and min(w)>=0 and sum(w)==6 and sum(w[5:10])==2
            assert min(hc.dot(row,w) for row in A)>=2 and all(hc.dot(A[i],w)==2 for i in (0,4,3))
            dd=delta(p)
            assert dd[0]<=0 and min(dd[1:4])>=0 and dd[4]<=0
            assert min(f(w) for f in domain)>=0
        assert len(ws)==nv
        C=[[objective(w,v,law) for v in ws] for w in ws]
        assert max(map(max,C))==largest
        print(label,"vertices",nv,"largest coefficient",largest,flush=True)
        got,count,visited=exact_max(C)
        print("Maximum",got,"nonsingleton stationary candidates",count,"PD supports",visited,flush=True)
        assert got==mx and count==want_count,(label,got,count)
        if nv==25:
            assert cap(rec(redundant))==redundant and min(redundant)>=0
            dd=delta(rec(redundant))
            assert dd[0]<=0 and min(dd[1:4])>=0 and dd[4]<=0
            assert min(hc.dot(row,redundant) for row in A)>=2 and min(f(redundant) for f in domain)>=0
            control=scale((8,7,6,7,5,3,4,8,4,3,8,3))
            assert cap(rec(control))==control and all(hc.value(row,rec(control))>=0 for row in rows)
            assert min(f(control) for f in domain)>=0
            assert objective(control,control,law)*121==85 and 66**2//50==87
            print("66-vertex control: cost 85, cutoff 87.")
        if nv==11:
            anchor=scale((2,1,1,2,1,0,1,2,1,1,2,1))
            assert all(hc.value(row,rec(anchor))>=0 for row in rows)
            assert min(f(anchor) for f in domain)>=0 and objective(anchor,anchor,law)==B
            print("Last law tight at the specified anchor.")

if __name__=="__main__":
    main()
