# Padovan 23-adic Branch Isometry & Factorial Products

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24654001.svg)](https://doi.org/10.5281/zenodo.24654001)

Complete 23-adic branch isometry for the Padovan sequence ($P_0 = P_1 = P_2 = 1$, $P_{n+3} = P_{n+1} + P_n$ for all $n \in \mathbb{Z}$), full classification of Padovan numbers equal to products of factorials over $\mathbb{Z}$, a finite branch-isometry note for cubic recurrences, and a **Lean 4 / Mathlib (`v4.36.0`)** formalization.

Archive DOI (v0.1.0): [10.5281/zenodo.24654001](https://doi.org/10.5281/zenodo.24654001). For the detailed Chinese guide and revision notes, see [README.txt](README.txt).

## Main Results

1. **23-adic Branch Isometry & Zero Structure** ([padovan_23adic_revised.pdf](padovan_23adic_revised.pdf))
   - For each $0 \le j < 22$, $F_j(t) = P_{j+22t}$ extends to an isometric bijection $\mathbb{Z}_{23} \to \mathbb{Z}_{23}$: $v_{23}(P_{j+22t} - P_{j+22u}) = v_{23}(t - u)$.
   - Exact zero-branch decomposition over $n \equiv r \pmod{506}$ and a mod-$59$ proof that $\{-17, -8, -4, -3, -1\}$ are all integer zeros of $(P_n)_{n \in \mathbb{Z}}$.

2. **All Padovan Numbers That Are Products of Factorials** ([DEEP_RESEARCH_extensions.pdf](DEEP_RESEARCH_extensions.pdf), §1)
   - Over all $n \in \mathbb{Z}$ and arbitrary finite products $\prod_{i=1}^k m_i!$ ($m_i \ge 0$), the only solutions are:
     - $1$: $n \in \{-26, -13, -12, -7, -5, -2, 0, 1, 2\}$ (empty / $0!, 1!$ factors)
     - $2$: $n \in \{-10, 3, 4\}$ ($2!$)
     - $4$: $n \in \{-18, -15, 6\}$ ($2!\,2!$)
     - $12$: $n = 10$ ($2!\,3!$)
     - $16$: $n \in \{-31, 11\}$ ($(2!)^4$)
   - Combines a bidirectional $2$-adic local height bound ($M^{28} = I + 8C$), E. F. Bravo (2023) Eq. (3.6) for $n < 0$, an outward-rounded $2^{-384}$ dyadic Chebyshev phase certificate ($Q = 24485761152891154231$), and dual finite verification ($23$-adic inverse sieve + exact recurrence scan).

3. **Lean 4 / Mathlib Formalization** ([lean/README.md](lean/README.md))
   - **Unconditional in Lean (`propext`, `Classical.choice`, `Quot.sound`)**: `Padovan.Prime23` (22-branch $\mathbb{Z}_{23}$ isometry via inverse limit `Tower`) and `Padovan.positive_table` (full classification for all $x \in \mathbb{N}$).
   - **Explicitly parameterized**: `Padovan.full_table` and `Padovan.two_nonunit_factorials` take `(input : Padovan.Bravo36)` explicitly as a hypothesis parameter (E. F. Bravo 2023, *Mediterr. J. Math.* 20, Eq. (3.6)), proving all Binet phase bounds, $2^{-384}$ interval arithmetic, and $[-10000, 10000]$ kernel scans inside Lean with zero `sorry`, zero custom `axiom`, and zero `native_decide`.

4. **Supplementary Note on Cubic Branch Isometries** ([DEEP_RESEARCH_extensions.pdf](DEEP_RESEARCH_extensions.pdf), §3)
   - Finite criteria ($\bmod p$ for $p \ge 5$, $\bmod 9$ for $p=3$, $\bmod 8$ for $p=2$ after minimal recurrence reduction and $p \nmid g(0)$) for natural branches of integer cubic recurrences, contrasted with Knight–Webb (1980) and Tichy–Turnwald (1985).

## Verification

### Python (standard library only, Python 3.10+)

```sh
python verify.py
python phase_certificate.py
python verify_factorials.py
python branch_criterion.py
```

### Lean 4 (`v4.36.0`)

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```
