from fractions import Fraction as F
from itertools import combinations

D = F(1,3)

def template(i, mu, nu):
    # Core names use the three actual Cayley color intervals.
    core = [v for t in range(i) for v in (t, i+t, 2*i+t)
            if v <= 3*i-2 and not (nu and v == 2*i-1)]
    middle = 8-mu
    n = middle+len(core)
    edges = {(a, 3+b) for a in range(3) for b in range(3) if a != b}
    edges.update((a, 6) for a in range(3))
    if not mu:
        edges.update((a, 7) for a in range(3, 7))
    for a, v in enumerate(core, middle):
        color = v//i
        edges.update(((color, a),(color+3, a)))
    edges.update((a,b) for a,b in combinations(range(middle,n), 2)
                 if i <= abs(core[a-middle]-core[b-middle]) <= 2*i-1)
    adj = tuple(tuple(int(tuple(sorted((a,b))) in edges) for b in range(n))
                for a in range(n))

    q = [3*i-2,3*i-2-nu,3*i-3,3*i-2-mu,3*i-2-mu-nu,3*i-3-mu,1+mu]
    if not mu:
        q.append(1)
    q += [(1 if v in (0,2*i-1) else 3) + nu*(int(v == 0)-int(v == i-1))
          for v in core]
    k = 9*i-6-mu-nu
    assert min(q)>0 and sum(q) == 3*k-1
    assert all(dot(row,q) == k for row in adj)
    return adj, sorted(edges), q

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def matrix_inverse(a):
    n = len(a)
    work = [[F(x) for x in row] + [F(j==i) for j in range(n)]
            for i,row in enumerate(a)]
    det = F(1)
    for j in range(n):
        p = next(i for i in range(j,n) if work[i][j])
        if p != j:
            work[j],work[p] = work[p],work[j]
            det = -det
        pivot = work[j][j]
        det *= pivot
        work[j] = [x/pivot for x in work[j]]
        for i in range(n):
            if i != j and work[i][j]:
                t = work[i][j]
                work[i] = [x-t*y for x,y in zip(work[i],work[j])]
    return det, tuple(tuple(row[n:]) for row in work)

def simplex_image(adj,q):
    n = len(adj)
    det,inv = matrix_inverse(adj)
    base = tuple(D*sum(row) for row in inv)
    residue = dot(q,[1]*n)
    k = F(residue+1,3)
    excess_budget = k-D*residue
    assert excess_budget > 0
    points = tuple(tuple(base[i]+inv[i][j]*excess_budget/q[j] for i in range(n))
                   for j in range(n))
    assert all(sum(w)==1 and min(dot(row,w) for row in adj) >= D for w in points)
    return det, points

def square_solve(rows, rhs):
    n = len(rows)
    m = [list(a)+[b] for a,b in zip(rows,rhs)]
    for j in range(n):
        pivot = next((i for i in range(j,n) if m[i][j]), None)
        if pivot is None:
            return None
        m[j],m[pivot] = m[pivot],m[j]
        p = m[j][j]
        m[j] = [x/p for x in m[j]]
        for i in range(n):
            if i!=j and m[i][j]:
                c = m[i][j]
                m[i] = [x-c*y for x,y in zip(m[i],m[j])]
    return tuple(row[-1] for row in m)

def vertices(adj,q):
    n = len(adj)
    _,points = simplex_image(adj,q)
    cuts = [j for j in range(n) if min(pt[j] for pt in points)<0]
    result = set()
    bases = 0
    for r in range(1,len(cuts)+2):
        for support in combinations(range(n), r):
            for active in combinations(cuts,r-1):
                bases += 1
                eqs = [[F(1)]*r] + [[points[i][j] for i in support] for j in active]
                t = square_solve(eqs, [F(1)]+[F(0)]*(r-1))
                if t is None or min(t)<0:
                    continue
                w = tuple(sum(points[i][j]*v for i,v in zip(support,t)) for j in range(n))
                if min(w)>=0:
                    assert sum(w)==1 and all(dot(row,w)>=D for row in adj)
                    result.add(w)
    return sorted(result), cuts, bases
