"""Simultaneous isometry of the p-1 index branches of an integer cubic recurrence.

Coefficients are oldest first: u[n+3] = c[0]*u[n] + c[1]*u[n+1] + c[2]*u[n+2].
Run this file for independent finite-level comparisons. No external dependencies.
"""

from fractions import Fraction
from itertools import product
from math import isqrt


def _trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def _divide(f, g):
    r = _trim(list(f))
    quotient = [0] * max(0, len(r) - len(g) + 1)
    while len(r) >= len(g):
        degree = len(r) - len(g)
        scale = Fraction(r[-1], g[-1])
        quotient[degree] = scale
        for i, value in enumerate(g):
            r[i + degree] -= scale * value
        _trim(r)
    return quotient, r


def minimal_rule(c, u):
    """Denominator in lowest terms of sum u[n] X^(-n-1), including transients."""
    c0, c1, c2 = c
    u0, u1, u2 = u
    f = [-c0, -c1, -c2, 1]
    a, b = f, _trim([u2 - c2 * u1 - c1 * u0, u1 - c2 * u0, u0])
    while b:
        a, b = b, _divide(a, b)[1]
    denominator, _ = _divide(f, [Fraction(x, a[-1]) for x in a])
    return tuple(int(-x) for x in denominator[:-1])  # Monic factor of a monic integral cubic.


def _step(state, rule, modulus):
    return state[1:] + (sum(x * y for x, y in zip(state, rule)) % modulus,)


def _terms(c, u, length, q):
    state = tuple(x % q for x in u[:len(c)])
    for _ in range(length):
        yield state[0]
        state = _step(state, c, q)


def _jump(rule, state, steps, p):
    # Power the companion matrix by squaring; columns are images of basis vectors.
    d = len(rule)
    basis = [tuple(int(i == j) for i in range(d)) for j in range(d)]
    power = [_step(col, rule, p) for col in basis]

    def apply(cols, vec):
        return tuple(sum(x * a for x, a in zip(row, vec)) % p for row in zip(*cols))

    while steps:
        if steps & 1:
            state = apply(power, state)
        power = [apply(power, col) for col in power]
        steps >>= 1
    return state


def all_branches_isometric(coefficients, initial, p):
    """Decide whether every t -> u[j+(p-1)t] extends isometrically onto Z_p."""
    if p < 2 or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
        raise ValueError("p must be prime")
    c0, c1, c2 = coefficients
    a, b, c = -c2, -c1, -c0
    disc = a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c
    if disc % p:
        return False
    rule = minimal_rule(coefficients, initial)
    if not rule or rule[0] % p == 0:
        return False
    state = tuple(x % p for x in initial[:len(rule)])
    stride = p - 1
    if p >= 5:
        nxt = _jump(rule, state, stride, p)
        ev = tuple((a - b) % p for a, b in zip(nxt, state))
        return ev[0] != 0 and _jump(rule, ev, stride, p) == ev

    if p == 3:
        values = list(_terms(rule, initial, 12, 9))
        for j in (0, 1):
            branch = values[j::2]
            if len({x % 3 for x in branch[:3]}) != 3:
                return False
            if any((branch[r + 3] - branch[r]) % 9 not in (3, 6) for r in range(3)):
                return False
        return True

    values = list(_terms(rule, initial, 4 + len(rule), 8))
    return ((values[1] - values[0]) % 2 == 1 and
            (values[2] - values[0]) % 4 == (values[3] - values[1]) % 4 == 2 and
            all((values[i + 4] - values[i]) % 8 == 4 for i in range(len(rule))))


def _direct_levels(c, u, p, depth):
    for k in range(1, depth + 1):
        q = p**k
        length = (p - 1) * q
        seq = list(_terms(c, u, length + 3, q))
        if seq[:3] != seq[length:length + 3]:
            return False
        if any(len(set(seq[j:length:p-1])) != q for j in range(p - 1)):
            return False
    return True


def verify():
    examples = [
        ((1, 1, 0), (1, 1, 1), 23, True),       # Padovan
        ((1, 1, 0), (3, 0, 2), 23, False),      # Perrin
        ((34, -27, 9), (0, 3, 36), 7, False),   # KW type III
        ((6, -3, 3), (0, 1, 2), 5, True),       # Triple root: E^2 != 0, E^2 v = 0
        ((-1, -2, -2), (1, 0, 0), 3, False),    # Period six despite mod-3 permutations
        ((5, -11, 7), (0, 1, 2), 5, True),      # Transient mode absent: u[n]=n
        ((5, -11, 7), (1, 6, 27), 5, False),    # Same rule, u[n]=n+5^n
        ((45, -59, 15), (1, 10, 87), 2, True),  # (5^n-1)/4 + 9^n
        ((15, -23, 9), (1, 6, 29), 2, False),   # (3^n-1)/2 + 5^n
        ((1, 1, 3), (0, 1, 2), 2, False),       # Indistinguishable mod 4
        ((1, 1, 7), (0, 1, 2), 2, True),
        ((-2, 0, 0), (0, 1, 2), 3, False),      # Indistinguishable mod 3
        ((-2, 0, 3), (0, 1, 2), 3, True),
    ]
    for c, u, p, want in examples:
        if all_branches_isometric(c, u, p) != want:
            raise AssertionError((c, u, p, want))
    count = 0
    for p, rules, depth in (
        (2, [(1, -3, 3), (15, -23, 9), (45, -59, 15), (3, -3, 3)], 6),
        (3, [(-1, -2, -2), (-1, 1, 1), (1, -3, 3), (4, -3, 3)], 3),
        (5, [(1, -3, 3), (-1, 1, 1), (6, -3, 3)], 2),
    ):
        for c in rules:
            for u in product(range(p), repeat=3):
                if all_branches_isometric(c, u, p) != _direct_levels(c, u, p, depth):
                    raise AssertionError((c, u, p))
                count += 1
    print(f"Branch criterion: {len(examples)} named cases; {count} direct orbit comparisons.")


if __name__ == "__main__":
    verify()
