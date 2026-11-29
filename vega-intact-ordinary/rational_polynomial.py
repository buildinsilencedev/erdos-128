"""Small exact polynomial helper for the replay's rational identities."""
from fractions import Fraction as Rational

Integer = int

class Polynomial:
    def __init__(self, terms):
        self.terms = {m: Rational(c) for m,c in terms.items() if c}

    @staticmethod
    def wrap(value):
        if isinstance(value, Polynomial):
            return value
        return Polynomial({():value})

    def __add__(self, other):
        out=self.terms.copy()
        for m,c in self.wrap(other).terms.items():
            out[m]=out.get(m,0)+c
        return Polynomial(out)

    __radd__=__add__

    def __neg__(self):
        return Polynomial({m:-c for m,c in self.terms.items()})

    def __sub__(self, other):
        return self+-self.wrap(other)

    def __rsub__(self, other):
        return self.wrap(other)+-self

    def __mul__(self, other):
        out={}
        for m,c in self.terms.items():
            for n,d in self.wrap(other).terms.items():
                key=tuple(sorted(m+n))
                out[key]=out.get(key,0)+c*d
        return Polynomial(out)

    __rmul__=__mul__

    def __truediv__(self, scalar):
        return self*Rational(1,scalar)

    def __pow__(self, exponent):
        assert isinstance(exponent,int) and exponent>=0
        value=self.wrap(1)
        for _ in range(exponent):
            value=value*self
        return value

    def __eq__(self, other):
        return self.terms==self.wrap(other).terms

    def expand(self):
        return self

    def name(self):
        (monomial,coefficient),=self.terms.items()
        name,=monomial
        assert coefficient==1
        return name

    def subs(self, variable, value):
        name=variable.name()
        replacement=self.wrap(value)
        out=self.wrap(0)
        for m,c in self.terms.items():
            remaining=tuple(x for x in m if x!=name)
            out+=Polynomial({remaining:c})*replacement**m.count(name)
        if all(not m for m in out.terms):
            return out.terms.get((),Rational(0))
        return out

    def coeff(self, variable, exponent):
        # Replay calls this only for univariate polynomials.
        name=variable.name()
        assert all(all(x==name for x in m) for m in self.terms)
        return self.terms.get((name,)*exponent,Rational(0))

def symbols(names):
    return tuple(Polynomial({(name,):1}) for name in names.split())

def expand(value):
    return Polynomial.wrap(value)

def diff(value, variable, count=1):
    name=variable.name()
    value=Polynomial.wrap(value)
    for _ in range(count):
        out={}
        for m,c in value.terms.items():
            if name in m:
                i=m.index(name)
                out[m[:i]+m[i+1:]]=c*m.count(name)
        value=Polynomial(out)
    return value
