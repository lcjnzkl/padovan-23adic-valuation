"""Check the finite certificates and the actual CSV used to typeset the note.

The independent oracle is the scalar, one-step recurrence, not fast powering
or the digit-lifting formula. Run with: python verify.py
"""

import csv
import math
from pathlib import Path
import unittest

from padovan import INTEGER_ZEROS, RootRow, padovan_mod, root_table, solve_branch, valuation23


def terms(count, modulus):
    a = b = c = 1
    for _ in range(count):
        yield a
        a, b, c = b, c, (a + b) % modulus


def exact_terms(low, high):
    values = {0: 1, 1: 1, 2: 1}
    for n in range(3, high + 1):
        values[n] = values[n - 2] + values[n - 3]
    for n in range(-1, low - 1, -1):
        values[n] = values[n + 3] - values[n + 1]
    return values


def matrix_by_steps(exponent, modulus):
    columns = []
    for j in range(3):
        a, b, c = (int(i == j) for i in range(3))
        for _ in range(exponent):
            a, b, c = (b + c) % modulus, a, b
        columns.append((a, b, c))
    return list(zip(*columns))


def published_rows():
    with Path(__file__).with_name("roots.csv").open(encoding="ascii", newline="") as f:
        reader = csv.reader(f)
        if next(reader) != list(RootRow._fields):
            raise ValueError("unexpected roots.csv header")
        return [RootRow(int(r), int(z) if z else None, *map(int, data))
                for r, z, *data in reader]


class Verification(unittest.TestCase):
    def test_mod_23_formula_and_lifting_matrix(self):
        for n, value in enumerate(terms(506, 23)):
            model = 4 * pow(3, n, 23) + (18 * n - 3) * pow(10, n, 23)
            self.assertEqual(model % 23, value, n)
        # D = M^22 - I mod 23 = (M^506 - I)/23 mod 23.
        d = [(15, 12, 13), (13, 15, 22), (22, 13, 16)]
        for exp, scale in ((22, 1), (506, 23)):
            expected = [tuple((int(i == j) + scale * v) % (23 * scale)
                              for j, v in enumerate(row)) for i, row in enumerate(d)]
            self.assertEqual(matrix_by_steps(exp, 23 * scale), expected)

    def test_uniform_branches_and_least_periods(self):
        for q in (23, 529, 12167):
            seen = [bytearray(q) for _ in range(22)]
            a = b = c = 1
            for n in range(22 * q):
                if n and (a, b, c) == (1, 1, 1):
                    self.fail(f"premature return at {n} modulo {q}")
                branch = seen[n % 22]
                if branch[a]:
                    self.fail(f"repeated value {a} in branch {n % 22} modulo {q}")
                branch[a] = 1
                a, b, c = b, c, (a + b) % q
            self.assertEqual((a, b, c), (1, 1, 1))
            self.assertTrue(all(all(branch) for branch in seen))

    def test_all_table_entries_against_full_period_scans(self):
        rows = published_rows()
        small = list(terms(1012, 529))
        self.assertEqual([row.r for row in rows], [r for r in range(506) if small[r] % 23 == 0])
        for row in rows:
            self.assertEqual(row.u, small[row.r] // 23)
            self.assertEqual(row.w, ((small[row.r + 506] - small[row.r]) // 23) % 23)
            self.assertNotEqual(row.w, 0)
            self.assertEqual(row.z, row.r - 506 if row.r - 506 in INTEGER_ZEROS else None)
        for digits, column in enumerate(("m1", "m2", "m3"), 1):
            q = 23 ** (digits + 1)
            hits = [n for n, value in enumerate(terms(22 * q, q)) if value == 0]
            self.assertEqual(sorted(row.r + 506 * getattr(row, column) for row in rows), hits, column)
        self.assertEqual(root_table(), rows)

    def test_mod_59_integer_zero_certificate(self):
        exact = exact_terms(-17, 57)
        self.assertEqual(sorted(n for n, value in exact.items() if value == 0), list(INTEGER_ZEROS))
        self.assertEqual([n for n in range(58) if exact[n] % 59 == 0], [41, 50, 54, 55, 57])
        d = [(35, 27, 40), (40, 35, 46), (46, 40, 48)]
        self.assertEqual(matrix_by_steps(58, 59**2),
                         [tuple(int(i == j) + 59 * v for j, v in enumerate(row))
                          for i, row in enumerate(d)])
        self.assertEqual([exact[z + 58] % (59**2) for z in INTEGER_ZEROS],
                         [59 * w for w in (5, 53, 46, 40, 27)])

    def test_signed_indices_and_exact_valuations(self):
        for n, value in exact_terms(-120, 506).items():
            for q in (1, 2, 23, 529, 59**2):
                self.assertEqual(padovan_mod(n, q), value % q, (n, q))
            v = 0
            while value and value % 23 == 0:
                v += 1
                value //= 23
            self.assertEqual(valuation23(n), v if value else math.inf, n)
        for sign in (1, -1):
            self.assertEqual(valuation23(-17 + sign * 506 * 23**125), 126)

    def test_inverse_for_nonzero_and_negative_targets(self):
        for digits in (1, 2):
            q = 23**digits
            for n, value in enumerate(terms(22 * q, q)):
                self.assertEqual(solve_branch(n % 22, value - q, digits), n // 22)
        for j in range(22):
            t, q = solve_branch(j, -2026, 8), 23**8
            self.assertTrue(0 <= t < q)
            self.assertEqual(padovan_mod(j + 22 * (t - q), q), -2026 % q)

    def test_domain_errors(self):
        for q in (0, -23):
            with self.assertRaises(ValueError):
                padovan_mod(-1, q)
        for j, digits in ((-1, 1), (22, 1), (0, 0), (0, -1)):
            with self.assertRaises(ValueError):
                solve_branch(j, 0, digits)


if __name__ == "__main__":
    unittest.main(verbosity=2)
