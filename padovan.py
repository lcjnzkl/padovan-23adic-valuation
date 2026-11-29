"""Exact arithmetic for P_0 = P_1 = P_2 = 1, P_(n+3) = P_(n+1) + P_n."""

import argparse
import csv
import math
import sys
from typing import NamedTuple


PRIME = 23
STRIDE = 22
INTEGER_ZEROS = (-17, -8, -4, -3, -1)  # Exhaustive by the mod-59 certificate.


def padovan_mod(n: int, modulus: int) -> int:
    """Return P_n modulo a positive modulus, for any signed index n."""
    if modulus < 1:
        raise ValueError("modulus must be positive")

    def mul(a, b):
        # In the recurrence ring X^3 = X + 1, hence X^4 = X^2 + X.
        a0, a1, a2 = a
        b0, b1, b2 = b
        c3, c4 = a1 * b2 + a2 * b1, a2 * b2
        return ((a0 * b0 + c3) % modulus,
                (a1 * b0 + a0 * b1 + c3 + c4) % modulus,
                (a2 * b0 + a1 * b1 + a0 * b2 + c4) % modulus)

    power = (0, 1, 0) if n >= 0 else (-1, 0, 1)  # X^{-1} = X^2 - 1.
    result = (1, 0, 0)
    e = abs(n)
    while e:
        if e & 1:
            result = mul(result, power)
        power = mul(power, power)
        e >>= 1
    return sum(result) % modulus  # Apply coefficients to (P_0, P_1, P_2).


def valuation23(n: int) -> int | float:
    """Return the exact valuation of P_n (math.inf only for an integer zero)."""
    if n in INTEGER_ZEROS:
        return math.inf
    modulus = PRIME
    while (value := padovan_mod(n, modulus)) == 0:
        modulus *= modulus
    exponent = 0
    while value % PRIME == 0:
        value //= PRIME
        exponent += 1
    return exponent


def branch_slope(j: int) -> int:
    return 5 * pow(10, j, PRIME) % PRIME


def solve_branch(j: int, target: int, digits: int) -> int:
    """Find the unique 0 <= t < 23^digits with P_(j+22t) = target mod 23^digits."""
    if not 0 <= j < STRIDE:
        raise ValueError("branch must be in 0..21")
    if digits < 1:
        raise ValueError("digits must be positive")
    inverse_slope = pow(branch_slope(j), -1, PRIME)
    t, place = 0, 1
    for _ in range(digits):
        modulus = PRIME * place
        error = (target - padovan_mod(j + STRIDE * t, modulus)) % modulus
        digit = (error // place) * inverse_slope % PRIME
        t += place * digit
        place = modulus
    return t


class RootRow(NamedTuple):
    r: int
    z: int | None
    w: int
    u: int
    m1: int
    m2: int
    m3: int


def root_table() -> list[RootRow]:
    """Recompute the published rows without reading the CSV."""
    period = STRIDE * PRIME
    zeros = {z % period: z for z in INTEGER_ZEROS}
    rows = []
    for j in range(STRIDE):
        t = solve_branch(j, 0, 4)
        m, first_digit = divmod(t, PRIME)
        r = j + STRIDE * first_digit
        rows.append(RootRow(r, zeros.get(r), branch_slope(j),
                            padovan_mod(r, PRIME**2) // PRIME,
                            m % PRIME, m % PRIME**2, m))
    return sorted(rows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    val = commands.add_parser("valuation", help="exact 23-adic valuation of P_n")
    val.add_argument("n", type=int)
    solve = commands.add_parser("solve", help="invert a branch modulo 23^k")
    solve.add_argument("j", type=int, help="index class modulo 22 (0..21)")
    solve.add_argument("target", type=int)
    solve.add_argument("k", type=int, help="positive precision in base-23 digits")
    commands.add_parser("table", help="write the recomputed root table to stdout as CSV")
    args = parser.parse_args()
    if args.command == "valuation":
        value = valuation23(args.n)
        print(f"v23(P[{args.n}]) = {'infinity' if value == math.inf else value}")
    elif args.command == "solve":
        try:
            t = solve_branch(args.j, args.target, args.k)
        except ValueError as exc:
            parser.error(str(exc))
        q = PRIME**args.k
        print(f"t = {t} (mod {q}); n = {args.j + STRIDE * t} (mod {STRIDE * q})")
    else:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(RootRow._fields)
        writer.writerows(root_table())


if __name__ == "__main__":
    main()
