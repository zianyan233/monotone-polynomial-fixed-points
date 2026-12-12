#!/usr/bin/env python3
"""Rational cubic chains and global Sturm certificates for TWO_CHAIN_ANALYSIS.md."""
import os

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from functools import lru_cache
from sympy import Poly, QQ, Rational as Q, Symbol, diff, expand, symbols

if not __debug__:
    raise RuntimeError("Run without -O so the certificate assertions execute")

x = Symbol("x")
X = Poly(x, x, domain=QQ)
A = 60
M = 9*A**2
base = A*(X**3 - 1) + X.mul_ground(Q(1, 100))


def variations(signs):
    return sum(a != b for a, b in zip(signs, signs[1:]))


def at_infinity(polys):
    plus = [1 if f.LC() > 0 else -1 for f in polys]
    minus = [s*(-1)**f.degree() for s, f in zip(plus, polys)]
    return variations(minus), variations(plus)


@lru_cache(None)
def sturm(p):
    """Signed pseudo-remainders, equivalent to Euclidean Sturm over QQ."""
    assert p.domain == QQ and p.degree() >= 1
    a = p.clear_denoms(convert=True)[1].primitive()[1]
    b = a.diff().primitive()[1]
    chain = [a]
    while b:
        chain.append(b)
        power = a.degree() - b.degree() + 1
        # prem(a,b) = LC(b)**power * rem_QQ(a,b). Remove positive content.
        r = a.prem(b).primitive()[1]
        if b.LC() > 0 or power % 2 == 0:
            r = -r
        a, b = b, r
    assert a.degree() == 0, "All polynomials in these certificates are squarefree"
    result = at_infinity(chain)
    if p.degree() <= 27:
        assert result == at_infinity(p.sturm())
    return result


def check_factors(ps):
    for p in ps:
        assert p.domain == QQ and p.degree() == 3
        assert sturm(p.diff()) == (1, 1) and p.diff().eval(0) > 0


def compose(ps):
    value = X
    for p in ps:
        value = p.compose(value)
    return value


def certify(label, p, count):
    vm, vp = sturm(p)
    assert vm - vp == count, (label, vm, vp, count)
    print(f"{label:<27} deg {p.degree():2d}  V(-inf) {vm:2d}  V(+inf) {vp:2d}"
          f"  distinct real roots {count:2d}  gcd degree 0", flush=True)


def certify_pair(label, fs, gs, count):
    check_factors(fs + gs)
    certify(label, compose(fs) - compose(gs), count)


def pair(k):
    """In order of application, and the directional derivative at the diagonal."""
    fs, gs = [], []
    h, tangent = X, X*0
    for i in range(1, k+1):
        direction = X + 3
        if i == 1:
            direction -= (X**3).mul_ground(Q(1, A))
        direction = direction.mul_ground(M**(i-1))
        fs.append(base + direction.mul_ground(Q(1, 100*M**(k-1))))
        gs.append(base)
        tangent = base.diff().compose(h)*tangent + direction.compose(h)
        h = base.compose(h)
    return fs, gs, tangent


def identities():
    a, b, c, e = symbols("a b c e")
    p = x**3 + 3*a*x + b
    numerator = 14*x**5 + 35*a*x**3 + 15*a**2*x
    denominator = 5*x**2 + 2*a
    assert expand(diff(p**3 + c*p + e, x, 4)
                  - 216*(numerator + b*denominator)) == 0
    assert expand(diff(numerator, x)*denominator - numerator*diff(denominator, x)
                  - (210*x**6 + 315*a*x**4 + 135*a**2*x**2 + 30*a**3)) == 0

    # Check the coefficient table of the reconstruction in the report.
    m, n, p, r, u, v, l, w, h = symbols("m n p r u v l w h")
    W = x*x + 1
    form = (W**3*(x**3+3*m*x**2+3*n*x+p) + W**2*(r*x**2+2*u*x+v)
            + W*(l*x+w) + h)
    assert Poly(form, x).all_coeffs() == [
        1, 3*m, 3*n+3, p+9*m+r, 9*n+3+2*u, 3*p+9*m+2*r+v,
        1+9*n+4*u+l, 3*m+3*p+r+2*v+w, 3*n+2*u+l, p+v+w+h]


def main():
    identities()
    print("Symbolic identities checked. Every cubic derivative must have V=(1,1) and p'(0)>0.")
    certify_pair("I(2,1)", [X**3 + X]*2, [10*X**3 + X.mul_ground(Q(1, 2))], 5)
    for k in (2, 3, 4):
        fs, gs, tangent = pair(k)
        certify(f"tangent k={k}", tangent, 4*k-1)
        if k >= 3:
            # A change of scale in one intermediate coordinate.
            left = fs[:-2]+[2*fs[-2]]
            right = gs[:-1]
            certify_pair(f"rescaled prefix k={k-1}", left, right, 1)
            outer = fs[-1].compose(X.mul_ground(Q(1, 2)))
            assert outer != gs[-1]
            check_factors([outer])
            assert compose(left+[outer]) == compose(fs)
        certify_pair(f"two chains k={k}", fs, gs, 4*k-1)
    print("All Sturm and monotonicity checks passed.")


if __name__ == "__main__":
    main()
