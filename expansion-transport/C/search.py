from gate import *
from random import Random
from math import gcd
from scipy.optimize import linprog
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options detected')
def hosts(lo,hi,twins=False):
    for n in range(lo,hi+1):
        for j,A in enumerate(json.load(open(f'mtf{n}.json'))):
            if not twins and len(set(A))!=n:continue
            G=Host(n,[(u,v)for u in range(n)for v in bits(A[u])if v>u])
            assert G.saturated and G.A==A
            yield f'{n}.{j}',G

def normalize(w):
    g=gcd(*w);w=tuple(x//g for x in w)
    return w if not sum(w)%2 else tuple(x*2 for x in w)
def base(G):
    # center by maximizing min(2/5-alpha,smallest weight)
    n=G.n
    A=[[m>>i&1 for i in range(n)]+[1] for m in G.ind]
    A+=[[-int(i==j)for i in range(n)]+[1]for j in range(n)]
    r=linprog([0]*n+[-1],A,[.4]*len(G.ind)+[0]*n,[[1]*n+[0]],[1],options={'threads':1})
    if not r.success or r.x[-1]<1e-8:return
    v=[F(float(x)).limit_denominator(10000)for x in r.x[:-1]]
    D=lcm(*(x.denominator for x in v))
    return normalize([int(x*D) for x in v])
def restrictions(G,w):
    N=sum(w)
    cand=[]
    for m in G.ind[1:]:
        a=sum(w[i]for i in bits(m))
        if a*5>=2*N:return 'alpha'
        nb=0
        for i in bits(m):nb|=G.A[i]
        cand.append((a,sum(w[i]for i in bits(nb))))
    alpha=max(x for x,y in cand)
    if not all(5*alpha*b>3*N*a for a,b in cand):return 'expansion'
    return 'eligible'
def trial(G,w):
    N=sum(w);count,best,mins=G.corners(w);sd=G.d(w)
    out=[]
    for s in mins:
        t=tuple(y-x for x,y in zip(s,w))
        need=F(sum(x*y for x,y in zip(s,sd)),N*N)-F(2,25)
        g,proof=solve(G.columns(s,t),s+t)
        out.append((g/N**2-need,s))
        if out[-1][0]>=0:break
    return max(out)[0],F(best,N*N),len(mins),len(out)
def propose(G,rng,k):
    yield tuple([1]*G.n)
    b=base(G)
    if b is None:return
    yield b
    for _ in range(k):
        D=rng.choice((1,2,3,5,8,13,21))
        u=list(b if rng.randrange(2) else [1]*G.n)
        if rng.randrange(2):
            for j in rng.sample(list(G.V),rng.randint(1,G.n)):u[j]=max(1,u[j]*D+rng.randrange(-2,3))
        else:
            u=[max(1,x*D+rng.randrange(-2,3))for x in u]
        yield u

if __name__=='__main__':
    lo,hi,k,seed=map(int,sys.argv[1:])
    rng=Random(seed)
    from collections import Counter
    c=Counter();small=1;out={}
    for tag,G in hosts(lo,hi):
        seen=set()
        for v in propose(G,rng,k):
            w=normalize(v)
            if w in seen:continue
            seen.add(w);status=restrictions(G,w);c[status]+=1
            if status!='eligible':continue
            margin,beta,n,m=trial(G,w)
            print(tag,w,margin,beta,n,m,flush=True)
            if margin<small or margin<0:
                small=min(small,margin)
                if 399*min(w)<8*sum(w) and G.n>10:continue
                r=audit(G,w)
                summary(tag,r)
                out[tag+':'+str(w)]=r
                json.dump(out,open(f'records{seed}.json','w'))
                if margin<0 and r['premises']['transport']:raise SystemExit('potential separator')
    print(c)
