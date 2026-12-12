"""Construct rational extremizers. Usage: python3 construct.py 3 5 > sample.json

Factors are listed outermost first. SciPy proposes candidates only. The --grid
path is a terminating exact search, potentially very slow for large degrees.
"""
import os

for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

from argparse import ArgumentParser
from itertools import combinations, count
import json

from verify import Rational, X, certificate, decode, encode


def schedule(degrees):
    """Indices of marked points assigned to each factor, innermost first."""
    slots = [(d - 1) // 2 for d in reversed(degrees)]
    groups = [[] for _ in slots]
    j = 0
    for turn in range(max(slots)):
        for group, size in zip(groups, slots):
            if size > turn:
                group.append(j)
                j += 1
    return groups


def exact_candidates(groups, size):
    # The interval is [-1,1]. Each individual density is positive everywhere.
    for D in count(size - 1):
        for cuts in combinations(range(1, D), size - 2):
            nodes = [Rational(2 * i, D) - 1 for i in (0, *cuts, D)]
            factors = []
            for group in groups:
                q = X**0
                for i in group:
                    q *= (X - nodes[i])**2
                A = (q + Rational(1, D)).integrate()
                low = A.eval(-1)
                p = (A - low).mul_ground(2 / (A.eval(1) - low)) - 1
                nodes = [p.eval(t) for t in nodes]
                factors.append(p)
            ordered = factors[::-1]
            yield ordered
            # Also avoid any repeated nonreal roots. At most deg(H)-1
            # constant shifts are exceptional. Every trial shift tends to 0.
            degree = 1
            for p in ordered:
                degree *= p.degree()
            for j in range(1, degree):
                yield [ordered[0] + Rational(1, D * j), *ordered[1:]]


def fast_candidates(groups, size):
    import numpy as np
    from numpy.polynomial import Polynomial as P
    from numpy.polynomial.legendre import leggauss
    from scipy.optimize import least_squares

    # On each gap the quadrature integrates a polynomial of degree 2m
    # with m+1 nodes. All terms are nonnegative, even on very short gaps.
    rules = [leggauss(len(group) + 1) for group in groups]

    def simulate(log_ratios, save=False):
        v = np.r_[log_ratios, 0.0]
        w = np.exp(v - max(v))
        w *= 2 / w.sum()
        initial = w.copy()
        centers = []
        for group, (t, weights) in zip(groups, rules):
            nodes = np.r_[-1., -1. + np.cumsum(w)]
            nodes[-1] = 1.
            if save:
                centers.append(nodes[group])
            a = (w / 2)[:, None] * (1 + t)
            density = np.ones_like(a)
            for i in group:
                density *= ((nodes[:-1] - nodes[i])[:, None] + a)**2
            w = (density @ weights) * w
            w *= 2 / w.sum()
        if save:
            return centers
        change = np.log(w / initial)
        return change[:-1] - change[-1]

    for seed in (-np.cos(np.linspace(0, np.pi, size)), np.linspace(-1., 1., size)):
        gaps = np.diff(seed)
        z = np.log(gaps[:-1] / gaps[-1])
        if len(z):
            fit = least_squares(simulate, z, bounds=(-16., 16.), max_nfev=200,
                                ftol=1e-13, xtol=1e-13, gtol=1e-13)
            if np.max(np.abs(fit.fun)) > 1e-6:
                continue
            z = fit.x
        base = []
        for roots in simulate(z, save=True):
            if not len(roots):
                base.append(P([0, 1]))
                continue
            A = (P.fromroots(roots)**2).integ()
            base.append(2 * (A - A(-1)) / (A(1) - A(-1)) - 1)
        for power in range(2, 13):
            D = 10**power
            factors = []
            for p in base:
                coeffs = [round(float(a) * D) for a in p.coef]
                # A small linear perturbation compensates for rounding.
                coeffs[1] += p.degree()**2
                factors.append(decode([Rational(a, D) for a in coeffs]))
            yield factors[::-1]


def construct(degrees, grid=False):
    if not degrees or any(d < 1 or d % 2 == 0 for d in degrees):
        raise ValueError("expected positive odd degrees")
    size = sum((d - 1) // 2 for d in degrees)
    if not size:
        raise ValueError("all-affine compositions may equal the identity")
    groups = schedule(degrees)

    def candidates():
        if size == 1:
            yield [X if d == 1 else X**3 + X.mul_ground(Rational(1, 2))
                   for d in degrees]
            return
        if not grid:
            try:
                yield from fast_candidates(groups, size)
            except (ImportError, ArithmeticError, ValueError):
                pass  # The exact grid search needs only SymPy.
        yield from exact_candidates(groups, size)

    for factors in candidates():
        if [p.degree() for p in factors] != degrees:
            continue
        try:
            cert = certificate(factors)
        except ValueError:
            continue
        if cert["fixed"][2:] == [2 * size + 1, 0]:
            return {"name": "generated-" + "-".join(map(str, degrees)), "degrees": degrees,
                    "coefficients": [encode(p) for p in factors], "sturm": cert}
    raise ArithmeticError("no candidate")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("degrees", nargs="+", type=int)
    parser.add_argument("--grid", action="store_true", help="use only exact grid search")
    args = parser.parse_args()
    print(json.dumps({"witnesses": [construct(args.degrees, args.grid)]}, indent=2))
