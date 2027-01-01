from gate import *
G=Host(16,[(i,j)for i,j in combinations(range(16),2)if i^j in(1,2,4,8,15)])
for a in (1001,41,39):
    w=tuple(a if i in (0,10,6,3,7,11,14,1,4,8) else 1 for i in G.V)
    print(w,G.d(w),flush=True)
    if a>39:
        i=G.d(w).index(5)
        assert (100 if a==1001 else 80)*G.d(w)[i]<sum(w)
        print('failed upper cap row',i)
        continue
    r=audit(G,w);summary('nearP',r)
    json.dump({'nearP':r},open('stress.json','w'))
