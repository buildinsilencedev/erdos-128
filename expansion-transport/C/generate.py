"""Generate saturated triangle-free graphs by one-vertex extension, with canonical labels."""
import sys,json
sys.path.insert(0,'deps')
import pynauty
from gate import bits

def extend(A):
    n=len(A);H=(1<<n)-1
    for S in range(1,H+1):
        R=H^S
        if not all(A[i]&S for i in bits(R)):continue
        B=[(A[i]&R)|(1<<n) if S>>i&1 else A[i] for i in range(n)]+[S]
        if all(B[i]&B[j] for i in bits(S) for j in bits(R&~A[i])):
            yield B

if __name__=='__main__':
    graphs=[[0]]
    for n in range(2,int(sys.argv[1])+1):
        pool={}
        for A in graphs:
            for B in extend(A):
                k=pynauty.certificate(pynauty.Graph(n,adjacency_dict={i:list(bits(b))for i,b in enumerate(B)}))
                pool.setdefault(k,B)
        graphs=list(pool.values())
        print(n,len(graphs),sum(len(set(g))==n for g in graphs),flush=True)
        if n>=8:json.dump(graphs,open(f'mtf{n}.json','w'))
