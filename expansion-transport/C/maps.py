"""Verify graph maps to the 4-bit Clebsch host. No external theorem is invoked in code."""
from gate import *
def hom(G,deleted=None):
    C=[sum(1<<(i^d) for d in (1,2,4,8,15))for i in range(16)]
    def recurse(sol,d):
        if not d:return sol
        i=min(d,key=lambda k:(d[k].bit_count(),-G.A[k].bit_count()))
        for v in bits(d[i] if sol else 1):
            b={k:(x&C[v] if G.A[i]>>k&1 else x) for k,x in d.items() if i!=k}
            if all(b.values()):
                x=recurse(dict(sol)|{i:v},b)
                if x:return x
    r=recurse({},{i:65535 for i in G.V if i!=deleted})
    if r:
        assert all((r[i]^r[j])in (1,2,4,8,15)for i,j in G.E if deleted not in (i,j))
        return [r.get(i)for i in G.V]
if __name__=='__main__':
    for name,r in json.load(open('controls.json')).items():
        G=Host(len(r['weights']),r['edges'])
        a=hom(G)
        print(name,a)
        if not a:
            for j in G.V:print(j,hom(G,j))
