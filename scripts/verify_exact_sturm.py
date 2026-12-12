#!/usr/bin/env python3
"""Zero-dependency exact primitive-integer Sturm verifier (Python stdlib only)."""
import json
import math
import sys
from fractions import Fraction
from functools import reduce
from pathlib import Path


def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def to_prim_int(p):
    p = trim(list(p))
    if len(p) == 1 and p[0] == 0:
        return [0]
    lcm_d = 1
    for c in p:
        lcm_d = math.lcm(lcm_d, c.denominator)
    ip = [int(c * lcm_d) for c in p]
    g = reduce(math.gcd, (abs(x) for x in ip if x != 0), 0)
    return [x // g for x in ip] if g > 1 else ip


def int_poly_deriv(p):
    if len(p) <= 1:
        return [0]
    return trim([p[i] * i for i in range(1, len(p))])


def int_poly_prem(a, b):
    a = list(a)
    b = trim(list(b))
    db = len(b) - 1
    lb = b[-1]
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - db
        la = a[-1]
        pos_lb = abs(lb)
        sgn_lb = 1 if lb > 0 else -1
        a = [x * pos_lb for x in a]
        for j in range(db + 1):
            a[shift + j] -= sgn_lb * la * b[j]
        trim(a)
    if len(a) == 1 and a[0] == 0:
        return [0]
    g = reduce(math.gcd, (abs(x) for x in a if x != 0), 0)
    return [x // g for x in a] if g > 1 else a


def int_poly_gcd(a, b):
    a, b = trim(list(a)), trim(list(b))
    while not (len(b) == 1 and b[0] == 0):
        r = int_poly_prem(a, b)
        a, b = b, r
    if a[-1] < 0:
        a = [-x for x in a]
    return a


def int_poly_exact_div(a, b):
    fa = [Fraction(x) for x in a]
    fb = [Fraction(x) for x in b]
    db = len(fb) - 1
    q = [Fraction(0)] * (len(fa) - db)
    for k in range(len(fa) - 1 - db, -1, -1):
        c = fa[k + db] / fb[-1]
        q[k] = c
        for j in range(db + 1):
            fa[k + j] -= c * fb[j]
    assert all(x == 0 for x in fa), "Non-exact division"
    return to_prim_int(q)


def sturm_count_int(p):
    p = to_prim_int(p)
    if len(p) <= 1:
        return 0
    dp = int_poly_deriv(p)
    g = int_poly_gcd(p, dp)
    sf = int_poly_exact_div(p, g) if len(g) > 1 else p
    seq = [sf, to_prim_int(int_poly_deriv(sf))]
    while len(seq[-1]) > 1:
        r = int_poly_prem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append([-x for x in r])

    def sc(signs):
        nz = [s for s in signs if s != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    s_pos = [1 if q[-1] > 0 else -1 for q in seq]
    s_neg = [(1 if q[-1] > 0 else -1) * ((-1) ** (len(q) - 1)) for q in seq]
    return sc(s_neg) - sc(s_pos), len(g) - 1


def poly_add_f(a, b):
    out = [Fraction(0)] * max(len(a), len(b))
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return trim(out)


def poly_mul_f(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                out[i + j] += ca * cb
    return trim(out)


def poly_comp_f(f, g):
    res = [Fraction(0)]
    for c in reversed(f):
        res = poly_add_f(poly_mul_f(res, g), [c])
    return trim(res)


def main():
    data_dir = Path(__file__).resolve().parent.parent / "data"
    files = [Path(p) for p in sys.argv[1:]] or [
        data_dir / "witnesses.json",
        data_dir / "additional_witnesses.json",
    ]
    total = 0
    for fpath in files:
        d = json.loads(fpath.read_text())
        for w in d["witnesses"]:
            polys = [trim([Fraction(str(c)) for c in c_list]) for c_list in w["coefficients"]]
            H = [Fraction(0), Fraction(1)]
            for p in reversed(polys):
                H = poly_comp_f(p, H)
            diff = poly_add_f(H, [Fraction(0), Fraction(-1)])
            weak = bool(w.get("weak", False))
            degs = []
            for p in polys:
                ip = to_prim_int(p)
                deg = len(ip) - 1
                degs.append(deg)
                assert deg % 2 == 1 and ip[-1] > 0, f"Invalid odd monotone poly in {w['name']}"
                cnt_dp, _ = sturm_count_int(int_poly_deriv(ip))
                if not weak:
                    assert cnt_dp == 0, f"Derivative has real root in {w['name']}"
            fp, gcd_deg = sturm_count_int(diff)
            expected = 1 + sum(deg - 1 for deg in degs)
            assert degs == w["degrees"], f"Degree mismatch for {w['name']}"
            assert fp == expected and gcd_deg == 0, f"Root check failed for {w['name']}: got {fp}, gcd={gcd_deg}"
            print(f"PASS {w['name']:20s} | degs={degs} | weak={weak} | exact_fp={fp} (bound={expected})")
            total += 1
    print(f"ALL {total} WITNESSES VERIFIED IN EXACT INTEGER ARITHMETIC.")


if __name__ == "__main__":
    main()
