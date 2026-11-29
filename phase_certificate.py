"""Certify the two complex phase inequalities using only integer interval arithmetic."""

from typing import NamedTuple


SCALE = 1 << 384
Q = 24485761152891154231


class Box(NamedTuple):
    """Closed real interval [lo/SCALE, hi/SCALE]."""

    lo: int
    hi: int

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Box(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = [x * y for x in self for y in other]
        return Box(min(products) // SCALE, -(-max(products) // SCALE))

    def over(self, positive_integer):
        return Box(self.lo // positive_integer, -(-self.hi // positive_integer))


ONE = Box(SCALE, SCALE)


def chebyshev(n, x):
    a, b = ONE, x
    for bit in bin(n)[2:]:
        middle = a * b
        middle = middle + middle - x
        if bit == "0":
            square = a * a
            a, b = square + square - ONE, middle
        else:
            square = b * b
            a, b = middle, square + square - ONE
    return a


def certify():
    lo, hi = SCALE, 2 * SCALE
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 - mid * SCALE**2 - SCALE**3 < 0:
            lo = mid
        else:
            hi = mid
    rho = Box(lo, hi)
    cr = (Box(7*SCALE, 7*SCALE) * rho * rho + rho + Box(3*SCALE, 3*SCALE)).over(23)
    re_z = (rho - ONE).over(2)
    re_eta = ONE - (Box(23*SCALE, 23*SCALE) * cr * (ONE-cr) * (ONE-cr)).over(2)
    zq, etaq = chebyshev(Q, re_z), chebyshev(Q, re_eta)
    # |z^Q-1|^2 = 2*(1-Re(z^Q)). The strict comparisons include rounding error.
    if not (0 < cr.lo <= cr.hi < SCALE and
            (SCALE - zq.lo) * (1 << 131) < SCALE and etaq.hi < 0 and 20*Q < 2**69):
        raise ArithmeticError("phase separation not certified")


if __name__ == "__main__":
    certify()
    print(f"Q={Q}: |z^Q-1| < 2^-65 and Re(eta^Q) < 0 (outward-rounded dyadic intervals).")
