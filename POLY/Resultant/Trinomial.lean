/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The discriminant of a trinomial

For `0 < k < n`, `d = gcd(n, k)`, `n = n₁ d` and `k = k₁ d`, Swan's formula
`Disc(Xⁿ + a Xᵏ + b) = (-1)^(n(n-1)/2) b^(k-1)
  [n^n₁ b^(n₁-k₁) + (-1)^(n₁+1) (n-k)^(n₁-k₁) k^k₁ a^n₁]^d`
holds as an identity of integer polynomials in `a, b`, hence for `a, b` in every commutative
ring (synopsis item 4.8). Its special case `k = 1` is
`Disc(Xⁿ + a X + b) = (-1)^(n(n-1)/2) [nⁿ b^(n-1) + (-1)^(n+1) (n-1)^(n-1) aⁿ]`.
The discriminant is Mathlib's `Polynomial.discr`.

## Main results

* `POLY.Polynomial.discr_X_pow_add_C_mul_X_pow_add_C`: Swan's formula.
* `POLY.Polynomial.discr_X_pow_add_C_mul_X_add_C`: the case `k = 1`.

## References

* V. V. Prasolov, *Polynomials*, Exercises 1.3.10–1.3.11, p. 26.
* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Ch. 12, (1.33)–(1.37), pp. 405–406 (with their sign
  convention).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **Swan's formula for the discriminant of a trinomial.** For `0 < k < n`, with
`d = gcd(n, k)`, `n₁ = n / d` and `k₁ = k / d`, and for `a, b` in any commutative ring,
`Disc(Xⁿ + a Xᵏ + b) = (-1)^(n(n-1)/2) b^(k-1)
  [n^n₁ b^(n₁-k₁) + (-1)^(n₁+1) (n-k)^(n₁-k₁) k^k₁ a^n₁]^d`.
(Prasolov, Exercise 1.3.11, p. 26; Gelfand–Kapranov–Zelevinsky, (1.33)–(1.37), pp. 405–406.) -/
theorem discr_X_pow_add_C_mul_X_pow_add_C {n k : ℕ} (hk : 0 < k) (hkn : k < n) (a b : R) :
    discr (X ^ n + C a * X ^ k + C b) =
      (-1) ^ (n * (n - 1) / 2) * b ^ (k - 1) *
        ((n : R) ^ (n / n.gcd k) * b ^ (n / n.gcd k - k / n.gcd k) +
          (-1) ^ (n / n.gcd k + 1) * ((n - k : ℕ) : R) ^ (n / n.gcd k - k / n.gcd k) *
            (k : R) ^ (k / n.gcd k) * a ^ (n / n.gcd k)) ^ n.gcd k := by
  sorry

/-- **Discriminant of `Xⁿ + aX + b`.** For `n ≥ 2` and `a, b` in any commutative ring,
`Disc(Xⁿ + a X + b) = (-1)^(n(n-1)/2) [nⁿ b^(n-1) + (-1)^(n+1) (n-1)^(n-1) aⁿ]`.
(Prasolov, Exercise 1.3.10, p. 26.) -/
theorem discr_X_pow_add_C_mul_X_add_C {n : ℕ} (hn : 2 ≤ n) (a b : R) :
    discr (X ^ n + C a * X + C b) =
      (-1) ^ (n * (n - 1) / 2) *
        ((n : R) ^ n * b ^ (n - 1) + (-1) ^ (n + 1) * ((n - 1 : ℕ) : R) ^ (n - 1) * a ^ n) := by
  have h := discr_X_pow_add_C_mul_X_pow_add_C (n := n) (k := 1) one_pos (by omega) a b
  simpa using h

end Polynomial

end POLY
