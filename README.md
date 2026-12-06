# Lean 4 formalisation for MathOverflow 518465

This repository holds the machine-checked part of the treatise *On the exponential Diophantine equation
n^(n+1) + (n+1)^(n+2) = y^k* by Farzan Ahmed Hossain. The equation was asked about in
[MathOverflow question 518465](https://mathoverflow.net/questions/518465).

## What is proved

The main result is `MO518465.summary` in `MO518465/Summary.lean`. Let n ≥ 1, k ≥ 2 and
n^(n+1) + (n+1)^(n+2) = y^k. Then one of the following holds:

* (n, y, k) = (1, 3, 2), or
* k is odd and every prime p dividing k satisfies 3p ≤ n.

| File | Contents |
|------|----------|
| `MO518465/Defs.lean` | Defines `S n = n^(n+1) + (n+1)^(n+2)` and the auxiliary equation. |
| `MO518465/Reduction.lean` | Factorisation step: if S(n) is a square, a coprime splitting exists. |
| `MO518465/Analytic.lean` | Size step: the auxiliary equation has no solution with N ≥ 200. |
| `MO518465/SmallCases.lean` | n < 200, checked by kernel `decide`. |
| `MO518465/Main.lean` | `square_iff` (S(n) is a square iff n = 1) and `even_exponent` (even k). |
| `MO518465/OddLarge.lean` | No solution for an odd prime k with n < 3k (`no_solution_odd_prime`, `odd_prime_factor_bound`). |
| `MO518465/Summary.lean` | The combined theorem `summary`. |
| `MO518465/Extra/CaseA.lean` | k \| n+2: S(n) ≠ ((n+1)^m + 1)^k. |
| `MO518465/Extra/DM.lean` | Reductions to Darmon–Merel, which enters as an explicit hypothesis (`DM2`, `DM3`). It is **not** an axiom. |
| `MO518465/Extra/NoCovering.lean` | S(n) ≡ 1 mod every divisor of n, so no finite congruence covering exists for any k. |

There is no `sorry`, no `native_decide` and no added axiom. `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`.

The case of odd k whose prime factors are all ≤ n/3 is **open**.

## Building

You need [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain`.

```bash
lake exe cache get
```

```bash
lake build
```

The build prints the axiom check for each main theorem.
