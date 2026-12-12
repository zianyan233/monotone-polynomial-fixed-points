"""Exact Sturm verification. All coefficient lists start with the constant."""
import os

for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import json
from pathlib import Path
import sys

from sympy import Poly, QQ, Rational, Symbol

x = Symbol("x")
X = Poly(x, x, domain=QQ)


def encode(p):
    return [str(a) for a in reversed(p.all_coeffs())]


def decode(coefficients):
    return Poly.from_list([Rational(c) for c in reversed(coefficients)], x, domain=QQ)


def sturm(p):
    """Return [V(-inf), V(+inf), #distinct real zeros, deg gcd(p,p')]."""
    if p.is_zero:
        raise ValueError("zero polynomial")
    a = p.set_domain(QQ)
    b = a.diff()
    signs = []
    while True:
        plus = 1 if a.LC() > 0 else -1
        minus = -plus if a.degree() % 2 else plus
        signs.append((minus, plus))
        if b.is_zero:
            break
        # Exact Euclidean division over QQ, followed only by positive scaling.
        r = -a.rem(b)
        if not r.is_zero:
            r = r.clear_denoms()[1].primitive()[1]
        a, b = b, r

    def changes(seq):
        return sum(s != t for s, t in zip(seq, seq[1:]))

    vm, vp = map(changes, zip(*signs))
    return [vm, vp, vm - vp, int(a.degree())]


def certificate(factors, weak=False):
    """Factors are in written order, e.g. [f, g] for f(g(x))."""
    if not factors:
        raise ValueError("empty composition")
    H = X
    derivatives = []
    for p in factors:
        if p.degree() < 1 or p.degree() % 2 == 0 or p.LC() <= 0:
            raise ValueError("expected positive leading coefficient and odd degree")
        q = p.diff()
        v = sturm(q)
        if v[2] or q.eval(0) <= 0:
            # The only non-strict derivatives in the data are exactly 3*x**2.
            if not (weak and q == 3 * X**2 and v[2] == 1):
                raise ValueError(f"positivity failed for {q.as_expr()}")
        derivatives.append(v)
        H = H.compose(p)
    return {"derivatives": derivatives, "fixed": sturm(H - X)}


def check(record):
    factors = [decode(a) for a in record["coefficients"]]
    degrees = [p.degree() for p in factors]
    if degrees != record["degrees"]:
        raise ValueError("incorrect degrees")
    weak = record.get("weak", False)
    if weak and (degrees != [3, 3] or all(p.diff().eval(0) for p in factors)):
        raise ValueError("incorrect boundary label")
    cert = certificate(factors, weak)
    if cert != record["sturm"]:
        raise ValueError(f"certificate mismatch for {record['name']}: {cert}")
    expected = 1 + sum(d - 1 for d in degrees)
    if cert["fixed"][2:] != [expected, 0]:
        raise ValueError(f"expected {expected} distinct simple real roots")
    print(record["name"], "degrees", degrees, "derivatives", cert["derivatives"],
          "fixed", cert["fixed"])


if __name__ == "__main__":
    paths = [Path(p) for p in sys.argv[1:]] or [
        Path(__file__).resolve().parent.parent / "data" / "witnesses.json"
    ]
    for path in paths:
        records = json.loads(path.read_text())["witnesses"]
        if not records:
            raise ValueError("no witnesses")
        for record in records:
            check(record)
