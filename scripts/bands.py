#!/usr/bin/env python3
"""Finite rational interval proof for all lengths in Section 4.1."""
from verify import A, Box, ONE, UNIT


def check():
    # These cells cover every possible zero in the central coordinates.
    # Endpoints are multiples of 1/64. The sign is that of dE/dt.
    bands = [(-192, -176, 1), (-49, -33, -1), (-8, 7, 1),
             (29, 39, -1), (63, 64, 1)]
    e = Box(0, UNIT)/A
    for j in range(-256, 256):
        t = Box(UNIT*j, UNIT*(j+1))/64
        d = t+3+Box(-UNIT, UNIT)/10
        dd = Box(9*UNIT, 11*UNIT)/10
        y = A*(t*t*t-1)+e*t
        g = 3*A*t*t+e
        z = y+e*d
        E = 3+y+((y*y+y*z+z*z)/(9*A)+2*e)*d
        Et = (ONE+(y+z)*d/(3*A))*g+(z*z/(3*A)+2*e)*dd
        direction = next((s for lo, hi, s in bands if lo <= j < hi), 0)
        if not direction:
            assert E.lo > UNIT or E.hi < -UNIT, j
        else:
            assert Et.sign() == direction, j
            # Conditional lower bound for |y| when |y| >= 4.
            lower_y = max(4*UNIT, y.lo, -y.hi)
            lower_Et = min(abs(Et.lo), abs(Et.hi))
            assert lower_Et*lower_y > 2*g.hi*UNIT, j
    print('512 closed cells verified, five possible crossing bands')


if __name__ == '__main__':
    check()
