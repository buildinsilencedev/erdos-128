from search import *
from itertools import combinations
from collections import Counter
def sweep():
    records={}
    for tag,G in hosts(8,13):
        w=normalize([1]*G.n)
        for label,x in [('uniform',w),('center',base(G))]:
            if not x or label=='center' and x==w:continue
            name=tag+'-'+label
            if 399*min(x)<8*sum(x)and G.n>10:
                print('small cap',name,x);continue
            r=records[name]=audit(G,x)
            summary(name,r)
            json.dump(records,open('sweep.json','w'),separators=(',',':'))

def near():
    c=Counter();low=1;records={}
    for tag,G in hosts(8,13):
        u=base(G)
        if not u:continue
        for I in combinations(G.V,5):
            M=sum(1<<i for i in I)
            if not all((G.A[i]&M).bit_count()==2 for i in I):continue
            w=normalize([u[i]+sum(u)*(M>>i&1)for i in G.V])
            status=restrictions(G,w);c[status]+=1
            if status!='eligible':continue
            margin,beta,n,m=trial(G,w)
            print(tag,w,margin,beta,n,m,flush=True)
            if margin<low or margin<0:
                low=min(low,margin)
                if margin<0:
                    print('Potential separator',tag,I,w);break
    print(c)
if __name__=='__main__':(sweep if sys.argv[1]=='sweep' else near)()
