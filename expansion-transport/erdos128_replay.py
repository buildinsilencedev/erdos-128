"""Exact elementary packing controls. Only the Python standard library is needed.
The variable s gives selected amounts at each label. In the first four controls
each exchange draws all selected/unselected mass on its listed labels.
A coupling with total swap coefficient 2 need not itself be a probability.
"""
from fractions import Fraction as F
from itertools import combinations

def controls():
    K=list(combinations(range(5),2))
    cleb=lambda i,j: i^j in (1,2,4,8,15)
    yield 'C5', lambda i,j:(i-j)%5 in (1,4), [2]*5, (2,0,2,1,0), [
        ((0,2),(1,4))], F(1,50), F(3,25)
    yield 'Petersen',lambda i,j: not set(K[i])&set(K[j]), [1]*10, (1,)*5+(0,)*5, [
        ((2,3),(7,8)),((0,1,4),(5,6,9))], F(1,50), F(7,100)
    yield 'Clebsch',cleb,[1]*16,(1,1,0,0,0,0,1,1,0,0,1,1,1,1,0,0), [
        ((0,7,11,12),(3,4,8,15)),((1,6,10,13),(2,5,9,14))], F(1,64), F(3,32)
    yield 'Irregular 200',cleb,[12,12,12,29,29,12,12,12,7,7,7,14,14,7,7,7],(0,0,0,29,29,0,0,0,7,7,7,0,0,7,7,7), [
        ((3,9,10,15),(1,2,7,11)),((4,8,13,14),(0,5,6,12))], F(147,20000), F(499,5000)

def run(name,A,w,s,swaps,beta,certificate):
    V=range(len(w)); E=[(i,j)for i,j in combinations(V,2)if A(i,j)]
    assert all(not(A(i,j)and A(i,k)and A(j,k))for i,j,k in combinations(V,3))
    N=sum(w); half=N//2; assert N==2*half
    assert sum(s)==half and all(0<=s[i]<=w[i]for i in V)
    def Q(x):return sum(x[i]*x[j]for i,j in E)
    assert F(Q(s),N*N)==beta
    # Enumerate every fractional-half corner exactly via a subset recurrence.
    # For even integer N, the single residual coordinate is integral.
    m=1<<len(w); mass=[0]*m; cost=[0]*m
    adj=[sum(1<<j for j in V if A(i,j))for i in V]; count=0; best=N*N
    for mask in range(m):
        if mask:
            b=mask&-mask; i=b.bit_length()-1; pre=mask^b
            mass[mask]=mass[pre]+w[i]
            cost[mask]=cost[pre]+w[i]*mass[pre&adj[i]]
        r=half-mass[mask]
        if r==0:
            best=min(best,cost[mask]);count+=1
        elif r>0:
            for i in V:
                if not(mask>>i&1) and r<w[i]:
                    best=min(best,cost[mask]+r*mass[mask&adj[i]]);count+=1
    assert Q(s)==best
    usedS=[0]*len(w);usedT=[0]*len(w);gain=0
    t=[w[i]-s[i]for i in V]
    for I,J in swaps:
        a=[s[i] if i in I else 0 for i in V]
        b=[t[i] if i in J else 0 for i in V]
        if name=='Irregular 18': b[4]=1  # two exchanges share the available mass at 4
        for i in V:
            usedS[i]+=a[i];usedT[i]+=b[i]
            assert 0<=usedS[i]<=s[i] and 0<=usedT[i]<=t[i]
        assert Q(a)==Q(b)==0 and sum(a)==sum(b)
        g=sum(a[i]*b[j]for i in V for j in V if A(i,j));gain+=g
        u=[s[i]-a[i]+b[i] for i in V]
        assert Q(u)-Q(s)==sum((b[i]-a[i])*s[j] for i in V for j in V if A(i,j))-g
        assert sum(u)==half and Q(u)>=best
    assert F(gain,N*N)==certificate
    sd=sum(s[i]*w[j]for i in V for j in V if A(i,j))
    need=F(sd,N*N)-F(2,25)
    assert need<=certificate<=F(sd-4*best,N*N)
    print(name,'corners',count,'minimum',beta,'packing gain',certificate,'needed',need)

def flow_control(name,A,w):
    # Check every cut at both endpoints. On these fixtures a single arc's
    # residual cap covers its entire residual column. Hence the worst Y for
    # fixed X is the complement of N(X), even with a lower-bound flow.
    n=len(w);V=range(n);N=sum(w);full=(1<<n)-1
    mass=[0]*(1<<n);nbr=[0]*(1<<n)
    adj=[sum(1<<j for j in V if A(i,j))for i in V]
    assert (50-F(1,8))*min(w)>=N
    for s in range(1,1<<n):
        i=(s&-s).bit_length()-1;pre=s&(s-1)
        mass[s]=mass[pre]+w[i];nbr[s]=nbr[pre]|adj[i]
    alpha=max(mass[s] for s in range(1<<n) if not (s&nbr[s]))
    ratio=min(F(mass[nbr[s]],mass[s]) for s in range(1,1<<n) if not(s&nbr[s]))
    radius=F(1,2);lower=True
    for X in range(1<<n):
        Y=full^nbr[X]
        p=mass[X&Y];c=mass[full^(X|Y)]
        x,y=sorted((mass[X]-p,mass[Y]-p))
        m=min(x+y,2*x+p+c)
        if m:radius=min(radius,F(c-p,2*m))
        if p>c:radius=min(radius,F(-1))
        ec=sum(w[i]*mass[adj[i]&nbr[X]]for i in V if not X>>i&1)
        lower &= 4*(c-p)*N>=ec
    print(name,'alpha',F(alpha,N),'expansion',ratio,'max radius',radius,
          'passes two endpoint flow tests',lower and radius>=F(1,8))
    return F(alpha,N),ratio,radius,lower

def obstruction():
    E={(0,1),(0,2),(0,6),(0,8),(1,3),(1,4),(1,11),(2,3),(2,5),(2,11),
       (3,7),(3,8),(4,5),(4,6),(4,8),(5,9),(5,10),(6,7),(6,11),
       (7,9),(7,10),(8,9),(8,10),(9,11),(10,11)}
    w=[h for h in (1,2,2,2,1,1)for _ in (0,1)]
    V=range(12);N=sum(w)
    A=lambda i,j:(min(i,j),max(i,j)) in E
    assert all(A(i,i^1)for i in V)
    assert all(A(i,j)==(not any(A(i,k)and A(j,k)for k in V))for i,j in combinations(V,2))
    Q=lambda s:sum(s[i]*s[j]for i,j in E)
    assert Q(w)==55
    costs=[]
    for m in range(64):
        s=[w[i] if (i&1)==((m>>(i//2))&1) else 0 for i in V]
        t=[w[i]-s[i]for i in V]
        assert sum(s)==sum(t)==9
        costs.append((Q(s),Q(t)))
        assert 2*(Q(s)-Q(t))==sum((2*s[i]-w[i])*sum(w[j]for j in V if A(i,j))for i in V)
    assert min(sum(row)for row in costs)==13 and (6,7)in costs
    chosen=[w[i] if i in {0,2,4,7,9,10} else 0 for i in V]
    assert Q(chosen)==6 and Q([w[i]-chosen[i] for i in V])==7
    assert 6<F(N*N,50)<F(13,2)
    s=(0,1,1,0,0,2,2,2,1,0,0,0)
    assert Q(s)==Q([w[i]-s[i] for i in V])==6
    print('Fixed six pairs: best averaged cost 13/2, one orientation 6 vs 7')
    run('Irregular 18',A,w,s,[((5,7),(2,4,9,10)),((1,2,6,8),(0,3,4,11))],
        F(1,54),F(31,324))
    alpha,ratio,r,lo=flow_control('Irregular 18',A,w)
    assert alpha==F(7,18) and ratio==F(11,7) and r>=F(1,8) and lo

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O so assertions are enabled')
    for c in controls():
        run(*c);flow_control(*c[:3])
    obstruction()

def scalar_identities():
    # Each expression has degree <=2 separately in each variable.
    # Equality on a product of three distinct points proves the identity.
    from itertools import product
    D=[F(-1),F(0),F(2)]
    for a,k,l in product(D,repeat=3):
        assert a*(F(3,5)-a)-F(12,125)==-(a-F(3,10))**2-F(3,500)
        assert 2*k*k/25-(k-1)/2==2*(k-F(5,4))*(k-5)/25
        b=F(11,40); h=F(3,5)-a; m=1-b-a
        assert a*h*(F(3,5)-b)-(F(6,5)-a-b)/20==-(260*a*a-196*a+37)/800
        assert a*h/2+m*(h-m/2)/2-F(1,20)==F(231,6400)-a*a/4
        assert a*h/2+5*h*h/36-F(1,20)==-a*(65*a-24)/180
        assert (1-l)**2/20+F(2,5)*(3*l*(1-l)/5+l*l/2)==(5+14*l+l*l)/100
    for x,y,p in product(D,repeat=3):
        z=x+y;T=z+2*p+2; t=z+2
        S=lambda b:(z+2*b+2)**2/50-x*x/4-(z-2)**2/50-(2*z/5-b/5+F(4,5))*(1-x/2)
        assert S(3-x)==1+11*x/50-7*x*x/100+3*x*(z-8)/25
        assert S(p)-S(3-x)==(p+x-3)*((T+z+2*(3-x)+2)/25+(1-x/2)/5)
        U=lambda b:(x+b+2)**2-25*x-b*b
        G=lambda b:8*U(b)-(x+b+2)*(x+b-8)
        assert G(6)==7*x*x-78*x+240 and G(7)==7*x*x-64*x+265
        assert 4*U(y)-t*(x-3)==3*x*x-34*x+155+(7*x+19)*(y-7)
        assert 4*(t*t-(x-2)**2-25*x-y*y)-t*(x-3)==(7*x+19)*(y-x)+6*x*x-48*x+6
        assert T*T-t*t==2*p*(T+t)
        assert 5*x**2+10*x+5-36*x==(x-5)*(5*x-1)
        u=z-10
        assert t*t-50*(z/4+(z-9)/4)-t*(z-8)/8==(7*u*u-22*u+28)/8
    for u,p,d,H in product(D,repeat=4):
        z=8+u;T=z+2+2*p;x=z/2-H;y=z/2+H
        E=lambda h:z/4+h*(u/20-F(1,10)+h/10)
        assert x*(1-y/10)/2+y*y/20==E(H)
        assert T*T/50-E(2-u/2)==u*u/50+(u-1)/5+4*p/5+2*p*u/25+2*p*p/25
        assert T*T/50-E(1+p+u/2-4*d)-T*d/50==(
            d*(F(1,5)+29*u/50+19*p/25-8*d/5)+p*(F(7,10)-7*u/100-p/50)+u*(F(1,20)-3*u/100))
    print('Scalar polynomial identities passed. The inequalities require the written proof.')

if __name__=='__main__':scalar_identities()

def all_rectangles(name,A,w):
    # Test both endpoints directly, with no cap simplification.
    V=range(len(w));N=sum(w);R=range(1<<len(w));U=len(R)-1
    mass=[sum(w[i] for i in V if (X>>i)&1)for X in R]
    adj=[sum(1<<j for j in V if A(i,j))for i in V]
    assert all(not(A(i,j)and A(j,k)and A(k,i))for i,j,k in combinations(V,3))
    assert 50*min(w)*2<N
    e=[[0]*len(R) for _ in R]
    for X in range(1,len(R)):
        i=(X&-X).bit_length()-1
        for Y in R:e[X][Y]=e[X&(X-1)][Y]+w[i]*mass[Y&adj[i]]
    for X in R:
        for Y in R:
            p=mass[X&Y];c=mass[U^(X|Y)]
            x,y=sorted((mass[X]-p,mass[Y]-p))
            lhs=400*e[X][Y]+4*N*(c-p)
            assert lhs>=max(N*min(x+y,2*x+p+c),e[U^X][U^Y]),(name,X,Y,lhs)
    print(name,len(R)**2,'all rectangles passed, including small arc caps')
if __name__=='__main__':
    all_rectangles('C5 split',lambda i,j:(i-j)%5 in (1,4),[1,40,40,40,40,39])
    all_rectangles('Irregular Andrasfai 3',lambda i,j:(i-j)%8 in (1,4,7),[1,29,28,28,28,30,29,28])
