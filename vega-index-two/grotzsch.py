from fractions import Fraction as F
from itertools import combinations
import capacity as old

def mycielski():
    edges={(min(i,(i+1)%5),max(i,(i+1)%5)) for i in range(5)}
    edges.update((i,5+(i+j)%5) for i in range(5) for j in (1,-1))
    edges.update((i,10) for i in range(5,10))
    a=tuple(tuple(int(tuple(sorted((i,j))) in edges) for j in range(11)) for i in range(11))
    assert all(not (a[i][j] and a[i][k] and a[j][k]) for i,j,k in combinations(range(11),3))
    a2,_,_=old.template(2,1,1)
    perm=[10,0,2,1,8,9,6,5,4,3,7]
    assert all(a2[i][j]==a[perm[i]][perm[j]] for i in range(11) for j in range(11))
    return a,sorted(edges)


def choices(w,i):
    p=w[:5]; q=w[5:10]
    a,b=p[(i-1)%5],p[(i+1)%5]
    s=a+b; h=F(1,2)-s
    balance=h-q[(i-1)%5]-q[(i+1)%5]
    x,y=q[(i-2)%5],q[(i+2)%5]
    return s, (a*balance-max(0,a-b)*y, b*balance-max(0,b-a)*x,
               s*balance-b*x-a*y)


def exact(w,i):
    s,options=choices(w,i)
    left=F(1,2)-s
    a=w[(i-1)%5]; b=w[(i+1)%5]
    cost=F(0)
    prices=[(s,w[5+i]),(a,w[5+(i-2)%5]),(b,w[5+(i+2)%5]),
            (0,w[5+(i-1)%5]),(0,w[5+(i+1)%5])]
    for price,cap in sorted(prices):
        z=min(left,cap)
        cost+=price*z
        left-=z
    assert left==0 and cost==max(options)
    return s,cost


def rank(rows):
    rows=[list(map(F,r)) for r in rows]
    h=0
    for j in range(len(rows[0])):
        pivot=next((k for k in range(h,len(rows)) if rows[k][j]),None)
        if pivot is not None:
            rows[h],rows[pivot]=rows[pivot],rows[h]
            for k in range(h+1,len(rows)):
                coef=rows[k][j]/rows[h][j]
                rows[k]=[x-coef*y for x,y in zip(rows[k],rows[h])]
            h+=1
    return h


def bases():
    a,e=mycielski()
    q=[3]*5+[2]*5+[4]
    assert sum(q)==29 and all(old.dot(row,q)==10 for row in a)
    _,vs=old.simplex_image(a,q)
    assert min(min(w) for w in vs)>=0
    assert all(w[:5]==(F(1,9),)*5 for w in vs[:5])
    assert vs[-1][:5]==(F(1,12),)*5
    for i,w in enumerate(vs[5:10]):
        assert w[:5]==tuple(F(int((j-i)%5 in (4,0,1)),6) for j in range(5))
    for j in range(5):
        assert sum(w[j] for w in vs[5:10])==2*vs[-1][j]+3*vs[0][j]
    assert min(w[(i-1)%5]+w[(i+1)%5] for i in range(5) for w in vs)==F(1,6)
    assert min(F(1,2)-sum(w[j]+w[j+5] for j in ((i-1)%5,(i+1)%5)) for w in vs for i in range(5))==F(1,18)
    assert min(sum(w[5:10])+sum(w[j] for j in ((i-1)%5,(i+1)%5))-F(1,2)
               for w in vs for i in range(5))==0
    bs=set(b for b in combinations(range(11),6) if rank([(1,)+vs[j][:5] for j in b])==6)
    assert len(bs)==31

    def change(j,r,sign):
        if j==10:return j
        return 5*(j//5)+(r+sign*(j%5))%5
    reps=[tuple(range(5,11)),(0,*range(5,10)),*[
           (0,*[j for j in range(5,10) if j!=k],10) for k in (5,6,7)]]
    covered=set()
    for b in reps:
        orb={tuple(sorted(change(j,r,sgn) for j in b))
             for r in range(5) for sgn in (-1,1)}
        assert not orb.intersection(covered)
        covered.update(orb)
    assert covered==bs
    print("Fiber bases:",len(bs),"orbits",len(reps),"feasibility slacks 1/18 and 0",flush=True)
    return a,e,vs,reps




# Homogeneous polynomial arrays by multisets of barycentric variables.
from itertools import combinations_with_replacement
from math import lcm

DEG=[list(combinations_with_replacement(range(6), d)) for d in range(7)]
IDX=[{t:j for j,t in enumerate(x)} for x in DEG]
MUL=[[tuple(IDX[d+1][tuple(sorted(t+(j,)))] for j in range(6))
      for t in DEG[d]] for d in range(6)]
MUL2=[tuple(IDX[6][tuple(sorted(t+u))] for u in DEG[2]) for t in DEG[4]]


def poly_margin(v):
    D=lcm(2,*(t.denominator for w in v for t in w))
    w=list(zip(*[[int(t*D) for t in u] for u in v]))
    s=[tuple(w[(i-1)%5][j]+w[(i+1)%5][j] for j in range(6)) for i in range(5)]
    total=[0]*len(DEG[6])
    for i in range(5):
        a=w[(i-1)%5]; b=w[(i+1)%5]
        x=w[5+(i-2)%5]; y=w[5+(i+2)%5]
        gap=[a[j]-b[j] for j in range(6)]
        assert min(gap)>=0 or max(gap)<=0
        r=[D//2-s[i][j]-w[5+(i-1)%5][j]-w[5+(i+1)%5][j] for j in range(6)]
        prod=[1]
        for d,k in enumerate(k for k in range(5) if k!=i):
            new=[0]*len(DEG[d+1])
            for coeff,targets in zip(prod,MUL[d]):
                for val,p in zip(s[k],targets):
                    new[p]+=coeff*val
            prod=new
        choices=[]
        cheap, dear, qty = (0,1,x) if max(gap)<=0 else (1,0,y)
        need = [r[j]-qty[j] for j in range(6)]
        deep = [r[j]-x[j]-y[j] for j in range(6)]
        if max(need)<=0:
            prices=(cheap,)
        elif min(deep)>=0:
            prices=(2,)
        elif min(need)>=0 and max(deep)<=0:
            prices=(dear,)
        else:
            prices=[]
            if min(need)<0:
                prices.append(cheap)
            if max(need)>0 and min(deep)<0:
                prices.append(dear)
            if max(deep)>0:
                prices.append(2)
        for price in prices:
            quadratic=[]
            for j,k in DEG[2]:
                def raw(j,k):
                    if price==0:
                        return a[j]*r[k]-(gap[j]*y[k] if min(gap)>=0 else 0)
                    if price==1:
                        return b[j]*r[k]+(gap[j]*x[k] if max(gap)<=0 else 0)
                    return s[i][j]*r[k]-b[j]*x[k]-a[j]*y[k]
                z=D*D-50*raw(j,k)
                if j!=k:z+=D*D-50*raw(k,j)
                quadratic.append(z)
            result=[0]*len(DEG[6])
            for t,row in zip(prod,MUL2):
                for z,loc in zip(quadratic,row):
                    result[loc]+=t*z
            choices.append(result)
        total=[v+min(t) for v,t in zip(total,zip(*choices))]
    return min(total), next((DEG[6][j] for j,c in enumerate(total) if c<0),None)


def split(v,j,k,t):
    h=tuple((1-t)*a+t*b for a,b in zip(v[j],v[k]))
    a=list(v);b=list(v)
    a[j]=h;b[k]=h
    return tuple(a),tuple(b)


def sign_cells(v):
    todo=[(v,0)]
    while todo:
        v,i=todo.pop()
        if i==5:
            yield v
            continue
        line=[p[(i-1)%5]-p[(i+1)%5] for p in v]
        j=min(range(6),key=line.__getitem__); k=max(range(6),key=line.__getitem__)
        if line[j]<0<line[k]:
            todo.extend((s,i) for s in split(v,j,k,-line[j]/(line[k]-line[j])))
        else:
            todo.append((v,i+1))


def branch(v):
    for i in range(5):
        a=[w[(i-1)%5] for w in v]; b=[w[(i+1)%5] for w in v]
        x=[w[5+(i-2)%5] for w in v]; y=[w[5+(i+2)%5] for w in v]
        qty=x if all(i<=j for i,j in zip(a,b)) else y
        r=[F(1,2)-a[j]-b[j]-v[j][5+(i-1)%5]-v[j][5+(i+1)%5] for j in range(6)]
        for line in ([r[j]-qty[j] for j in range(6)],[r[j]-x[j]-y[j] for j in range(6)]):
            j=min(range(6),key=line.__getitem__); k=max(range(6),key=line.__getitem__)
            if line[j]<0<line[k]:
                return split(v,j,k,-line[j]/(line[k]-line[j]))
    return None


def local(v):
    assert F(5,3)**2<5<F(47,21)**2 and 5<F(9,4)**2
    assert F(1,6)-F(5,162)>F(1,9)
    choices=((F(1,16),F(101,500),F(49,50)),
             (F(1,15),F(201,1000),F(99,100)))
    for eta,ss,k in choices:
        AA=(5+k)*(1-eta)
        BB=k*(1-eta)-F(6,7)*(1+eta)
        CC=F(9,4)*eta
        assert AA>0 and BB>0 and CC**2<=4*AA*BB
        assert k<=F(1,25)/ss**2
        for w in v:
            p,q=w[:5],w[5:10]
            mean=2*sum(p)/5
            if min(p)<F(9,100) or max(p)>F(11,100) or mean>ss:
                break
            if any(abs(mean-(p[(i-1)%5]+p[(i+1)%5]))
                   >eta*(p[(i-1)%5]+p[(i+1)%5]) for i in range(5)):
                break
            if any(F(1,2)-p[(i-1)%5]-p[(i+1)%5]-sum(q[j] for j in range(5) if j!=i)<0
                   for i in range(5)):
                break
        else:
            return True
    return False


def certificate(vs,reps,bound=15000,depth_lim=28):
    expected=[(357,3691,1974,50),(357,6631,3413,81),(34,890,462,0),
              (75,587,331,0),(31,657,344,0)]
    for basis,counts in zip(reps,expected):
        v=tuple(vs[i] for i in basis)
        cells=list(sign_cells(v))
        todo=[(c,0) for c in cells]
        done,checks,local_done=0,0,0
        diameter=lambda a,b: sum((x-y)**2 for x,y in zip(a,b))
        bad=[]
        while todo and checks<bound:
            v,depth=todo.pop()
            checks+=1
            if basis in reps[:2] and local(v):
                local_done+=1
                continue
            margin,basis_idx=poly_margin(v)
            if margin>=0:
                done+=1
                continue
            if depth==depth_lim:
                bad.append((v,basis_idx))
                continue
            sub=branch(v)
            if sub is None:
                j,k=max(combinations(range(6),2),key=lambda ij:diameter(v[ij[0]],v[ij[1]]))
                sub=split(v,j,k,F(1,2))
            todo.extend((z,depth+1) for z in sub)
        assert not bad and not todo, ("Uncovered cells",basis,len(bad),len(todo))
        assert (len(cells),checks,done,local_done)==counts
        print("Orbit",basis,"sign cells",len(cells),"tested",checks,
              "Bernstein leaves",done,"local leaves",local_done,"remaining 0",flush=True)

if __name__=="__main__":
    a,e,v,reps=bases()
    certificate(v,reps)
