"""Exact finite-column audit. SciPy proposes certificates, never decides a comparison."""
from fractions import Fraction as F
from itertools import combinations
from functools import cache
import json,sys,hashlib
from pathlib import Path
from math import lcm
if not __debug__:raise RuntimeError("assertions required")

def bits(m):
    while m:
        k=m&-m;yield k.bit_length()-1;m-=k

class Host:
    def __init__(self,n,E):
        self.n=n;self.V=range(n);self.H=(1<<n)-1
        self.E=tuple(sorted(tuple(sorted(e)) for e in E))
        self.A=A=[sum(1<<j for j in self.V if (min(i,j),max(i,j)) in self.E)for i in self.V]
        assert len(self.E)==sum(k.bit_count() for k in A)//2 and all(i<j and not A[i]&A[j] for i,j in self.E)
        self.saturated=all(A[i]>>j&1 or A[i]&A[j] for i,j in combinations(self.V,2))
        self.ind=[0]
        for i in self.V:self.ind.extend([k|(1<<i) for k in self.ind if not A[i]&k])
    def Q(self,x):return sum(x[i]*x[j] for i,j in self.E)
    def d(self,x):return tuple(sum(x[j] for j in bits(k)) for k in self.A)
    def corners(self,w):
        N=sum(w);h=N//2
        assert len(w)==self.n and min(w)>0 and h*2==N
        # DFS, pruning unreachable quotas. Each leaf records either all full/empty or one split.
        A=self.A;n=self.n;rem=[sum(w[i:]) for i in range(n+1)]
        best=N*N;mins=[];count=0;s=[0]*n
        def visit(i,k,c,available):
            nonlocal count,best,mins
            if k==0:
                count+=1
                if c<=best:
                    if c<best:best=c;mins=[]
                    mins.append(tuple(s))
                return
            if k>rem[i]:return
            visit(i+1,k,c,available)
            d=sum(s[j] for j in bits(A[i]&((1<<i)-1)))
            if w[i]<=k:
                s[i]=w[i];visit(i+1,k-w[i],c+d*w[i],available);s[i]=0
            if available and w[i]>1:
                # The unsplit tail has to take exactly k-z. Enumerate possible tails instead
                # of the individual values of z for large denominators.
                def tail(j,q,g,D):
                    nonlocal count,best,mins
                    if q<=0 or q>=rem[j]+w[i]:return
                    if j==n:
                        s[i]=q;visit(n,0,g+q*D,False);s[i]=0;return
                    tail(j+1,q,g,D)
                    s[j]=w[j];tail(j+1,q-w[j],g+w[j]*sum(s[l]for l in bits(A[j]&((1<<j)-1))),D+w[j]*(A[j]>>i&1));s[j]=0
                tail(i+1,k,c,d)
        visit(0,h,0,True)
        assert len(set(mins))==len(mins) and all(self.Q(s)==best and sum(s)==h for s in mins)
        return count,best,sorted(mins)
    def premises(self,w):
        N=sum(w);H=self.H;A=self.A;n=self.n
        mass=[0]*(H+1);nbr=[0]*(H+1)
        for m in range(1,H+1):
            i=(m&-m).bit_length()-1;u=m&(m-1)
            mass[m]=mass[u]+w[i];nbr[m]=nbr[u]|A[i]
        alpha=max(mass[m]for m in self.ind)
        ratio=min(F(mass[nbr[m]],mass[m]) for m in self.ind if m)
        # endpoint cut worst Y for fixed X. theta=0 is modular. theta=1, if one arc
        # fills whole column, remove neighbors and add all nonneighbors. Otherwise
        # maximize by excluding/including labels in cost order, or use exhaustive enumeration.
        full=399*min(w)>=8*N
        ok=True
        if not full and n>10:
            sys.path.insert(0,str(Path(__file__).parent))
            import caps
            caps.check(self,w)
        for X in range(H+1 if full or n<=10 else 0):
            if full:Y=H^nbr[X]
            else:
                assert n<=10,"direct cut check too large"
            for Y in ([Y] if full else range(H+1)):
                p=mass[X&Y];c=mass[H^(X|Y)];x=mass[X]-p;y=mass[Y]-p
                e=0 if full else sum(w[i]*mass[A[i]&Y] for i in bits(X))
                ec=sum(w[i]*mass[A[i]&(H^Y)]for i in bits(H^X))
                if 400*e+4*N*(c-p)<max(N*min(x+y,2*min(x,y)+p+c),ec):ok=False;break
            if not ok:break
        return dict(saturated=self.saturated,alpha=str(F(alpha,N)),alpha_range=4*N<25*alpha<10*N,
                    expansion=str(ratio),expansion_strict=ratio*alpha*5>3*N,transport=ok,
                    cut_mode='worst-Y' if full else 'enumerated' if n<=10 else 'modular',hereditary='unchecked')
    def columns(self,s,t):
        # Enumerate every column with one side full on its support, other at most one partial.
        # Dropping zero gains cannot hurt either nonnegative packing variant.
        n=self.n;A=self.A
        def sides(x):
            mask=sum(1<<i for i in self.V if x[i])
            return [(m,sum(x[i] for i in bits(m))) for m in self.ind if m and not m&~mask]
        C=[]
        for I,u in sides(s):
            for J,v in sides(t):
                g=sum(s[i]*sum(t[j]for j in bits(A[i]&J))for i in bits(I))
                if not g:continue
                for k in ([-1] if u==v else bits(I if u>v else J)):
                    if u>v and s[k]<=u-v or v>u and t[k]<=v-u:continue
                    a=tuple((i,s[i]-(u-v if i==k and u>v else 0))for i in bits(I))
                    b=tuple((n+j,t[j]-(v-u if j==k and v>u else 0))for j in bits(J))
                    gain=sum(x*y for i,x in a for j,y in b if A[i]>>(j-n)&1)
                    assert sum(x for i,x in a)==sum(y for j,y in b)==min(u,v) and gain
                    C.append((a+b,gain))
        return C

def simplex(C,b):
    # Exact fallback. Rows are equations with implicit slack basis, Bland's rule.
    n=len(C);m=len(b)
    T=[[F(dict(c).get(i,0))for c,g in C]+[F(i==j) for j in range(m)]+[F(v)]for i,v in enumerate(b)]
    T.append([F(-g)for c,g in C]+[F(0)]*(m+1));B=list(range(n,n+m))
    while True:
        j=next((j for j,x in enumerate(T[-1][:-1]) if x<0),None)
        if j is None:break
        _,_,i=min((r[-1]/r[j],B[i],i)for i,r in enumerate(T[:-1])if r[j]>0)
        B[i]=j;p=T[i]=[x/T[i][j] for x in T[i]]
        for k,r in enumerate(T):
            if k!=i and r[j]:T[k]=[x-r[j]*y for x,y in zip(r,p)]
    return {j:T[i][-1]for i,j in enumerate(B) if j<n and T[i][-1]},T[-1][n:-1]

def verify(C,b,z,u):
    assert len(u)==len(b) and min(u)>=0 and all(0<=j<len(C)and x>0 for j,x in z.items())
    use=[F(0)]*len(b);pr=F(0)
    for j,x in z.items():
        c,g=C[j];pr+=x*g
        for i,v in c:use[i]+=x*v
    assert all(x<=y for x,y in zip(use,b))
    # integer arithmetic across dual inequalities
    D=lcm(*(x.denominator for x in u));U=[int(x*D)for x in u]
    assert all(sum(U[i]*v for i,v in c)>=D*g for c,g in C)
    assert pr*D==sum(x*y for x,y in zip(U,b))
    return pr

def solve(C,b,cert=None):
    if cert is not None:
        z={int(j):F(x)for j,x in cert['z'].items()};u=list(map(F,cert['u']))
    elif not C:z={};u=[F(0)]*len(b)
    else:
        try:
            sys.path.insert(0,str(Path(__file__).parent))
            from basis import basis
            z,u=basis(C,b)
            verify(C,b,z,u)
        except (ImportError,AssertionError,StopIteration):
            z,u=simplex(C,b)
    gain=verify(C,b,z,u)
    return gain,dict(z={str(j):str(x)for j,x in z.items()},u=list(map(str,u)))

def audit(G,w,cert=None,cap=True):
    w=tuple(w);N=sum(w);count,best,mins=G.corners(w)
    out=dict(weights=w,edges=G.E,corners=count,beta=str(F(best,N*N)),premises=G.premises(w),minima=[])
    for j,s in enumerate(mins):
        t=tuple(y-x for x,y in zip(s,w));d=G.d(s);L=min(v for v,x in zip(d,t) if x)
        assert all(v<=L for v,x in zip(d,s)if x)
        C=G.columns(s,t);b=s+t
        need=F(sum(x*y for x,y in zip(w,d)),N**2)-F(2,25)
        row=dict(s=s,columns=len(C),threshold=str(need),price=str(F(L,N)))
        for k in (['unrestricted','cap4'] if cap else ['unrestricted']):
            if k=='cap4':
                C=[(c+((len(b),1),),g)for c,g in C];b=b+(4,)
            g,proof=solve(C,b,None if cert is None else cert['minima'][j][k]['proof'])
            gain=g/N**2
            assert gain<=need+F(2,25)-4*F(best,N**2)
            row[k]=dict(gain=str(gain),margin=str(gain-need),proof=proof)
        out['minima'].append(row)
    if cert is not None:assert json.loads(json.dumps(out))==cert
    return out

def controls():
    from runpy import run_path
    d=run_path(str(Path(__file__).parent.parent/'erdos128_replay.py'))
    data=list(d['controls']())
    d['obstruction'].__globals__['run']=lambda *x:data.append(x)
    d['obstruction']()
    for name,A,w,s,swaps,beta,gain in data:
        G=Host(len(w),[(i,j) for i,j in combinations(range(len(w)),2) if A(i,j)])
        yield name,G,w,s,beta,gain
def summary(name,r):
    rows=r['minima']
    print(name,r['premises'],r['corners'],r['beta'],len(rows),flush=True)
    from collections import Counter
    print(Counter((v['threshold'],v['unrestricted']['gain'],v.get('cap4',{}).get('gain'))for v in rows),flush=True)
if __name__=='__main__':
    if 'verify' in sys.argv:
        records=json.load(open(sys.argv[2]))
        for name,r in records.items():
            audit(Host(len(r['weights']),r['edges']),r['weights'],r,'cap4'in r['minima'][0])
            summary(name,r)
        print('All exact certificates verified.')
    else:
        records={}
        for name,G,w,s,beta,gain in controls():
            r=records[name]=audit(G,w)
            assert F(r['beta'])==beta
            row=next(x for x in r['minima'] if x['s']==s)
            assert F(row['unrestricted']['gain'])>=gain
            summary(name,r)
        json.dump(records,open('controls.json','w'),separators=(',',':'))
