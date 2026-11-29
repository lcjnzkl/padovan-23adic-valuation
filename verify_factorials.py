"""Reproduce the finite certificates in DEEP_RESEARCH_extensions.md. Standard library only."""

from collections import defaultdict
from math import factorial

from padovan import INTEGER_ZEROS, padovan_mod, solve_branch
from phase_certificate import certify


LIMIT = 10_000  # Proved for both signs of n, not a search heuristic.
EXPECTED = {
    1: ((-26, -13, -12, -7, -5, -2, 0, 1, 2), ()),
    2: ((-10, 3, 4), (2,)),
    4: ((-18, -15, 6), (2, 2)),
    12: ((10,), (2, 3)),
    16: ((-31, 11), (2, 2, 2, 2)),
}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def exact_terms(limit):
    p = {0: 1, 1: 1, 2: 1}
    for n in range(3, limit + 1):
        p[n] = p[n - 2] + p[n - 3]
    for n in range(-1, -limit - 1, -1):
        p[n] = p[n + 3] - p[n + 1]
    return p


def check_two_adic(p):
    require(all(p[z] == 0 for z in INTEGER_ZEROS), "exact zeros")
    require([r for r in range(28) if p[r] % 8 == 0] == [11, 20, 24, 25, 27], "zeros mod 8")
    require([p[z + 28] for z in INTEGER_ZEROS] == [16, 200, 616, 816, 1432], "first differences")
    columns = []
    for i in range(3):
        a, b, c = (int(j == i) for j in range(3))
        for _ in range(28):
            a, b, c = (b + c) % 32, a, b
        columns.append((a, b, c))
    require(list(zip(*columns)) == [(25, 24, 16), (16, 25, 8), (8, 16, 17)], "M^28 mod 32")


def products(budget):
    """Enumerate nondecreasing tuples; 0! and 1! are restored symbolically."""
    out = defaultdict(list)
    factors = [(factorial(i), i - i.bit_count()) for i in range(18)]
    require(18 - (18).bit_count() > budget, "factor cutoff too small")

    def extend(value, indices, smallest, left):
        out[value].append(indices)
        for m in range(smallest, len(factors)):
            f, cost = factors[m]
            if cost > left:
                break
            extend(value * f, indices + (m,), m, left - cost)

    extend(1, (), 2, budget)
    return out


def verify():
    certify()
    p = exact_terms(LIMIT)
    check_two_adic(p)
    targets = products(15)
    require((sum(map(len, targets.values())), len(targets)) == (2071, 664), "factorial target counts")
    exact = {(n, a) for n, a in p.items() if a in targets}
    depth, modulus = 5, 23**5
    period = 22 * modulus
    require(period > 2*LIMIT, "search interval exceeds a full modular period")
    congruent = set()
    for a in targets:
        for j in range(22):
            r = j + 22 * solve_branch(j, a, depth)
            for n in (r, r - period):
                if -LIMIT <= n <= LIMIT:
                    require(padovan_mod(n, modulus) == a % modulus, "bad modular representative")
                    congruent.add((n, a))
    lifted = {(n, a) for n, a in congruent if p[n] == a}
    expected = {(n, a) for a, (indices, _) in EXPECTED.items() for n in indices}
    require(lifted == exact == expected, "23-adic sieve, exact signed recurrence or solution table disagree")
    require(congruent - exact == {(-6220, 7962624), (126, 101583175680), (7075, 27648000)},
            "list of rejected congruences")
    for a, (indices, rep) in EXPECTED.items():
        require(targets[a] == [rep], f"unexpected representations of {a}")
        print(f"{a:2d}: n={list(indices)}, factorial arguments={list(rep)}")
    print(f"Multisets={sum(map(len, targets.values()))}; targets={len(targets)}; "
          f"modular hits={len(congruent)}; exact hits={len(exact)}.")


if __name__ == "__main__":
    verify()
