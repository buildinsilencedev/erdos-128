from fractions import Fraction as F
from itertools import combinations_with_replacement
from third_face import A, B, anchor, cap, chart, cross, delta, energy, hc, polytope, profile, rec

def total(w):
    return w[1]+w[4]

def difference(w):
    return w[6]-w[9]

def derivative_cut(w):
    return 9*w[5]+2*w[6]+8*w[7]+7*w[8]+2*w[10]+3*w[0]-4*w[1]-12

def affine_profile(w, mask, pivot):
    assert not mask & (1 << pivot)
    result = [w[i] if mask & (1<<i) else F(0) for i in range(12)]
    result[pivot] = 3-sum(result)
    return result

def mask_mass(w, mask):
    return sum(x for i,x in enumerate(w) if mask & (1<<i))

def check_identities(base):
    a = anchor('-+++')
    assert sum(a)==6 and sum(a[5:10])==2 and min(hc.dot(row,a) for row in A)>=2
    assert delta(rec(a))[0]<=0 and delta(rec(a))[1]<=0 and min(delta(rec(a))[2:])>=0
    assert energy(profile(a,2922,4))==energy(profile(a,489,9))==B
    assert derivative_cut(a)==0
    for w in [a, *map(cap,base), *(cap(hc.axis(i)) for i in range(7)), cap(hc.Z)]:
        t = total(w)
        assert mask_mass(w,1010)==t+2
        assert mask_mass(w,978)==t+2-w[5]
        derivs=[]
        for mask,pivot in ((2922,4),(489,9)):
            old=profile(a,mask,pivot)
            new=affine_profile(w,mask,pivot)
            derivs.append(2*cross(old,tuple(y-x for x,y in zip(old,new))))
        assert 5*(derivs[0]-derivs[1])==derivative_cut(w),(w,derivs,derivative_cut(w))
    print("Mask masses and signed derivative identity verified on the affine basis and region vertices.")

def main():
    full, rows=polytope()
    base, rows=chart(full,rows,'-+++',-1)
    check_identities(base)
    mid=[(4,978,5),(4,978,11),(4,1008,1),(10,421,9),(3,489,9)]
    specs=[
        ('T>=1+x',[lambda w:total(w)-1-w[5]],[(1,850,7),(1,421,9)],17,153,F(7,10)),
        ('1<=T<=1+x',[lambda w:total(w)-1,lambda w:1+w[5]-total(w)],mid,21,231,B),
        ('T<=1,Y>=0',[lambda w:1-total(w),difference],[(1,2890,4),(1,978,11),(3,489,9)],17,153,B),
        ('T<=1,Y<=0,D>=0',[lambda w:1-total(w),lambda w:-difference(w),derivative_cut],
         [(3,1010,11),(14,2922,4),(4,2922,7),(22,489,9)],44,990,B),
        ('T<=1,Y<=0,D<=0',[lambda w:1-total(w),lambda w:-difference(w),lambda w:-derivative_cut(w)],
         [(4,1010,11),(10,2922,4),(3,489,9)],41,861,B),
    ]
    all_values=[]
    for label,domain,law,nv,ncoeff,want in specs:
        points,_=hc.cuts(base,rows,[hc.affine(lambda p:f(cap(p))) for f in domain])
        assert len(points)==nv,(label,len(points),nv)
        vertices=sorted(points)
        h=[]
        for p in vertices:
            w=cap(p)
            d=delta(p)
            assert min(w)>=0 and sum(w)==6 and sum(w[5:10])==2
            assert min(hc.dot(row,w) for row in A)>=2
            assert all(hc.dot(A[i],w)==2 for i in (0,4,3))
            assert max(d[:2])<=0 and min(d[2:])>=0 and min(f(w) for f in domain)>=0
            h.append([profile(w,m,k) for _,m,k in law])
        den=sum(n for n,_,_ in law)
        values=[]
        for i,j in combinations_with_replacement(range(nv),2):
            value=sum(n*cross(x,y) for (n,_,_),x,y in zip(law,h[i],h[j]))/den
            assert value<=B,(label,vertices[i],vertices[j],value)
            values.append(value)
        assert len(values)==ncoeff and max(values)==want,(label,len(values),max(values))
        all_values+=values
        print(label, 'vertices', nv, 'coefficients', ncoeff, 'maximum', want,'ties',values.count(B))
    gap=min(B-x for x in all_values if x<B)
    assert len(all_values)==2388 and all_values.count(B)==5 and gap==F(1,25800)
    print("Total coefficients",len(all_values),"ties",all_values.count(B),"smallest positive slack",gap)

if __name__=='__main__':
    main()
