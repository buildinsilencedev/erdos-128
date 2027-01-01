import sys
sys.path.insert(0,'deps')
import highspy as hs
from fractions import Fraction as F

def basis(C,b):
    m=len(b);n=len(C)
    if not n:return {},[F(0)]*m
    lp=hs.Highs()
    lp.setOptionValue('output_flag',False)
    lp.setOptionValue('threads',1)
    lp.setOptionValue('solver','simplex')
    lp.addRows(m,[-hs.kHighsInf]*m,list(b),0,[],[],[])
    starts=[];inds=[];vals=[]
    for c,g in C:
        starts.append(len(inds))
        for i,x in c:inds.append(i);vals.append(x)
    lp.addCols(n,[-g for c,g in C],[0]*n,[hs.kHighsInf]*n,len(inds),starts,inds,vals)
    lp.run()
    B=lp.getBasis()
    assert B.valid
    J=[j for j,x in enumerate(B.col_status)if x==hs.HighsBasisStatus.kBasic]
    I=[i for i,x in enumerate(B.row_status)if x!=hs.HighsBasisStatus.kBasic]
    r=len(I)
    assert len(J)==r
    T=[[F(dict(C[j][0]).get(i,0))for j in J]+[F(i==k)for k in I]for i in I]
    for j in range(r):
        k=next(k for k in range(j,r)if T[k][j])
        T[j],T[k]=T[k],T[j]
        T[j]=p=[x/T[j][j]for x in T[j]]
        for i,row in enumerate(T):
            if i!=j and row[j]:T[i]=[x-row[j]*y for x,y in zip(row,p)]
    z={j:sum(T[k][r+h]*b[i]for h,i in enumerate(I))for k,j in enumerate(J)}
    u=[F(0)]*m
    for h,i in enumerate(I):u[i]=sum(C[j][1]*T[k][r+h]for k,j in enumerate(J))
    return {j:x for j,x in z.items()if x},u
