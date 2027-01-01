from search import *
import numpy as np
class Fast:
    def __init__(self,G):
        n=G.n
        self.X=(np.arange(1<<n)[:,None]>>np.arange(n))&1
        self.A=((np.array(G.A)[:,None]>>np.arange(n))&1)
        self.Ind=self.X[G.ind[1:]]
        self.Nbr=(self.Ind@self.A)>0
    def eligible(self,w):
        m=self.Ind@w
        return 5*m.max()<2*sum(w) and np.all(5*m.max()*(self.Nbr@w)>3*sum(w)*m)
    def mins(self,w):
        N=sum(w);S=self.X*w
        assert N<1000000
        r=N//2-S.sum(1)
        valid=(r>=0)&(r<max(w))
        S=S[valid];r=r[valid];d=S@self.A
        q=(S*d).sum(1)//2
        i,j=np.where((w-S>r[:,None])&(r[:,None]>0))
        z=np.where(r==0)[0];i=np.r_[i,z];j=np.r_[j,np.zeros_like(z)]
        V=q[i]+r[i]*d[i,j]
        k=V==V.min()
        s=S[i[k]];s[np.arange(sum(k)),j[k]]+=r[i[k]]
        return int(V.min()),sorted(tuple(map(int,x))for x in s)
if __name__=='__main__':
    G=Host(16,[(i,j)for i,j in combinations(range(16),2)if i^j in(1,2,4,8,15)])
    P=(0,10,6,3,7,11,14,1,4,8)
    core=tuple(int(i in P)for i in G.V)
    assert sum(core)==10 and G.Q(core)==15
    fast=Fast(G)
    from collections import Counter
    rng=Random(17);c=Counter()
    for k in range(1000):
        D=rng.choice([10,30,100,300,1000])
        v=[1]*16 if k==0 else [rng.randint(1,10)for i in G.V]
        w=normalize([D*core[i]+v[i]for i in G.V])
        if not fast.eligible(w):
            c['screened out']+=1;continue
        best,mins=fast.mins(w)
        if c['tested']<2:assert G.corners(w)[1:]==(best,mins)
        c['tested']+=1
        for s in mins:
            N=sum(w);t=tuple(y-x for x,y in zip(s,w));d=G.d(w)
            need=F(sum(x*y for x,y in zip(s,d)),N*N)-F(2,25)
            g,proof=solve(G.columns(s,t),s+t)
            margin=g/N**2-need
            print(w,margin,F(best,N*N),len(mins),flush=True)
            if margin>=0:break
            c['negative corner']+=1
        else:
            print('Potential separator',w);break
    print(c)
