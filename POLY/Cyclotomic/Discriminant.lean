/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Discriminants and resultants of cyclotomic polynomials

For the integer cyclotomic polynomials `Φₙ = Polynomial.cyclotomic n ℤ` this file states the
discriminant formula and the resultant of two cyclotomic polynomials (synopsis item 8.5).

The conventions are Mathlib's: `Polynomial.discr f` is the discriminant normalized so that for
monic `f` with roots `α₁, …, αₙ` it equals `∏_{i<j} (αᵢ - αⱼ)²`, and
`Polynomial.resultant f g` is the Sylvester determinant, which for monic `f` equals
`∏ᵢ g(αᵢ)` over the roots of `f`. These are the conventions of Prasolov.

## Main results

* `POLY.Polynomial.discr_cyclotomic_mul_prod_primeFactors`:
  `Disc(Φₙ) · ∏_{p ∣ n} p ^ (φ(n)/(p-1)) = (-1) ^ (φ(n)/2) · n ^ φ(n)`.
* `POLY.Polynomial.discr_cyclotomic`: the same as a quotient, in the form of Mathlib's field
  discriminant `IsCyclotomicExtension.Rat.discr`.
* `POLY.Polynomial.resultant_cyclotomic_mul_prime_pow`: `Res(Φₙ, Φ_{n pᵏ}) = p ^ φ(n)` for a
  prime `p` and `k ≥ 1`.
* `POLY.Polynomial.resultant_cyclotomic_eq_one`: `Res(Φₙ, Φₘ) = 1` for `n < m` when `m / n` is
  not a prime power.

## References

* V. V. Prasolov, *Polynomials*, §3.3.5, p. 94 (discriminant), and §3.3.6, pp. 95–96
  (resultants).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- **Discriminant of the cyclotomic polynomial**, in multiplicative form: for every `n`,
`Disc(Φₙ) · ∏_{p ∣ n} p ^ (φ(n)/(p-1)) = (-1) ^ (φ(n)/2) · n ^ φ(n)`, the product over the
prime divisors of `n`. The source states the formula for `n ≥ 3`; it also holds for `n = 1, 2`
(both sides equal `1` and `2`) and for the degenerate value `Φ₀ = 1`.
See Prasolov, *Polynomials*, §3.3.5, p. 94. -/
theorem discr_cyclotomic_mul_prod_primeFactors (n : ℕ) :
    (cyclotomic n ℤ).discr * ∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.totient / (p - 1)) =
      (-1) ^ (n.totient / 2) * (n : ℤ) ^ n.totient := by
  sorry

/-- **Discriminant of the cyclotomic polynomial**: for every `n`,
`Disc(Φₙ) = (-1) ^ (φ(n)/2) · n ^ φ(n) / ∏_{p ∣ n} p ^ (φ(n)/(p-1))`, the division being exact.
See Prasolov, *Polynomials*, §3.3.5, p. 94. -/
theorem discr_cyclotomic (n : ℕ) :
    (cyclotomic n ℤ).discr = (-1) ^ (n.totient / 2) *
      ((n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) : ℕ) : ℤ) := by
  sorry

/-- **Resultant of cyclotomic polynomials, prime-power quotient**: if `p` is prime, `k ≥ 1` and
`n ≥ 1`, then `Res(Φₙ, Φ_{n pᵏ}) = p ^ φ(n)`. See Prasolov, *Polynomials*, §3.3.6,
pp. 95–96. -/
theorem resultant_cyclotomic_mul_prime_pow {n p k : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hk : 0 < k) :
    resultant (cyclotomic n ℤ) (cyclotomic (n * p ^ k) ℤ) = (p : ℤ) ^ n.totient := by
  sorry

/-- **Resultant of cyclotomic polynomials, other quotients**: if `1 ≤ n < m` and `m` is not of
the form `n pᵏ` with `p` prime, then `Res(Φₙ, Φₘ) = 1`. (This includes the case `n ∤ m`.)
See Prasolov, *Polynomials*, §3.3.6, pp. 95–96. -/
theorem resultant_cyclotomic_eq_one {n m : ℕ} (hn : 0 < n) (hnm : n < m)
    (h : ∀ p k : ℕ, p.Prime → m ≠ n * p ^ k) :
    resultant (cyclotomic n ℤ) (cyclotomic m ℤ) = 1 := by
  sorry

end Polynomial

end POLY
