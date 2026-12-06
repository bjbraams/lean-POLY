/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Dickson

/-!
# Permutation polynomials of finite fields

A polynomial `f` over a finite field `𝔽_q` is a permutation polynomial if `c ↦ f(c)` is a
bijection of `𝔽_q`. This file defines permutation polynomials and states Hermite's criterion,
the classification of linear and monomial permutation polynomials, and the criterion for
Dickson polynomials (synopsis item 9.7).

The Dickson polynomial `D_k(x, a)` of the source, characterized by
`D_k(y + a/y, a) = y^k + (a/y)^k`, is Mathlib's `Polynomial.dickson 1 a k`.

## Main definitions

* `POLY.Polynomial.IsPermutationPolynomial f`: `c ↦ f(c)` is a bijection of the ring.

## Main results

* `POLY.Polynomial.IsPermutationPolynomial.comp`: compositions of permutation polynomials are
  permutation polynomials.
* `POLY.Polynomial.isPermutationPolynomial_iff_hermite` (Hermite's criterion).
* `POLY.Polynomial.not_isPermutationPolynomial_of_natDegree_dvd_card_sub_one`: no permutation
  polynomial has a degree `d > 1` dividing `q - 1`.
* `POLY.Polynomial.isPermutationPolynomial_of_natDegree_eq_one` and
  `POLY.Polynomial.isPermutationPolynomial_X_pow_iff`: polynomials of degree `1` are
  permutation polynomials, and `x^k` is one if and only if `gcd(k, q - 1) = 1`.
* `POLY.Polynomial.isPermutationPolynomial_dickson_iff`: for `a ≠ 0`, `D_k(x, a)` is a
  permutation polynomial if and only if `gcd(k, q² - 1) = 1`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 7.4 and Corollary 7.5, p. 349,
  Theorem 7.8, p. 351, and Theorem 7.16, p. 356.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Ring

variable {R : Type*} [CommRing R]

/-- A polynomial `f` over `R` is a **permutation polynomial** of `R` if the polynomial function
`c ↦ f(c)` is a bijection of `R`. See Lidl–Niederreiter, *Finite Fields*, p. 347. -/
def IsPermutationPolynomial (f : R[X]) : Prop :=
  Function.Bijective fun c : R ↦ f.eval c

/-- Unfolding `POLY.Polynomial.IsPermutationPolynomial`. -/
theorem isPermutationPolynomial_iff {f : R[X]} :
    IsPermutationPolynomial f ↔ Function.Bijective fun c : R ↦ f.eval c := by
  rw [IsPermutationPolynomial]

/-- The composition `f ∘ g` of permutation polynomials is a permutation polynomial.
See Lidl–Niederreiter, *Finite Fields*, p. 351. -/
theorem IsPermutationPolynomial.comp {f g : R[X]} (hf : IsPermutationPolynomial f)
    (hg : IsPermutationPolynomial g) : IsPermutationPolynomial (f.comp g) := by
  rw [isPermutationPolynomial_iff] at *
  simp only [eval_comp]
  exact hf.comp hg

/-- The polynomial `x` is a permutation polynomial. -/
theorem isPermutationPolynomial_X : IsPermutationPolynomial (X : R[X]) := by
  simp only [isPermutationPolynomial_iff, eval_X]
  exact Function.bijective_id

/-- Over a finite ring a polynomial is a permutation polynomial if and only if its polynomial
function is injective. -/
theorem isPermutationPolynomial_iff_injective [Finite R] {f : R[X]} :
    IsPermutationPolynomial f ↔ Function.Injective fun c : R ↦ f.eval c := by
  rw [isPermutationPolynomial_iff]
  exact ⟨fun h ↦ h.1, Finite.injective_iff_bijective.mp⟩

/-- Over a finite ring a polynomial is a permutation polynomial if and only if its polynomial
function is surjective. -/
theorem isPermutationPolynomial_iff_surjective [Finite R] {f : R[X]} :
    IsPermutationPolynomial f ↔ Function.Surjective fun c : R ↦ f.eval c := by
  rw [isPermutationPolynomial_iff]
  exact ⟨fun h ↦ h.2, Finite.surjective_iff_bijective.mp⟩

end Ring

variable {K : Type*} [Field K] [Fintype K]

/-- **Hermite's criterion**: let `K = 𝔽_q` have characteristic `p`. A polynomial `f ∈ 𝔽_q[x]`
is a permutation polynomial if and only if `f` has exactly one root in `𝔽_q` and, for each
integer `t` with `1 ≤ t ≤ q - 2` and `p ∤ t`, the remainder of `f^t` on division by `x^q - x`
has degree at most `q - 2`. See Lidl–Niederreiter, *Finite Fields*, Theorem 7.4, p. 349. -/
theorem isPermutationPolynomial_iff_hermite {f : K[X]} :
    IsPermutationPolynomial f ↔
      (∃! c : K, f.eval c = 0) ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ Fintype.card K - 2 → ¬ ringChar K ∣ t →
          ((f ^ t) %ₘ (X ^ Fintype.card K - X)).degree ≤ (Fintype.card K - 2 : ℕ) := by
  sorry

/-- If `d > 1` divides `q - 1`, there is no permutation polynomial of `𝔽_q` of degree `d`.
See Lidl–Niederreiter, *Finite Fields*, Corollary 7.5, p. 349. -/
theorem not_isPermutationPolynomial_of_natDegree_dvd_card_sub_one {f : K[X]}
    (hd : 1 < f.natDegree) (hdvd : f.natDegree ∣ Fintype.card K - 1) :
    ¬ IsPermutationPolynomial f := by
  sorry

/-- Every polynomial of degree `1` over a field is a permutation polynomial.
See Lidl–Niederreiter, *Finite Fields*, Theorem 7.8, p. 351. -/
theorem isPermutationPolynomial_of_natDegree_eq_one {f : K[X]} (hf : f.natDegree = 1) :
    IsPermutationPolynomial f := by
  have ha : f.coeff 1 ≠ 0 := by
    rw [← hf]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by lia))
  rw [isPermutationPolynomial_iff_injective, eq_X_add_C_of_natDegree_le_one hf.le]
  intro x y hxy
  simpa [ha] using hxy

/-- For `k ≥ 1`, the monomial `x^k` is a permutation polynomial of `𝔽_q` if and only if
`gcd(k, q - 1) = 1`. See Lidl–Niederreiter, *Finite Fields*, Theorem 7.8, p. 351. -/
theorem isPermutationPolynomial_X_pow_iff {k : ℕ} (hk : 1 ≤ k) :
    IsPermutationPolynomial (X ^ k : K[X]) ↔ Nat.Coprime k (Fintype.card K - 1) := by
  sorry

/-- **Dickson permutation polynomials**: for `k ≥ 1` and `a ∈ 𝔽_q^×`, the Dickson polynomial
`D_k(x, a)` (Mathlib's `Polynomial.dickson 1 a k`) is a permutation polynomial of `𝔽_q` if and
only if `gcd(k, q² - 1) = 1`. See Lidl–Niederreiter, *Finite Fields*, Theorem 7.16, p. 356. -/
theorem isPermutationPolynomial_dickson_iff {k : ℕ} (hk : 1 ≤ k) {a : K} (ha : a ≠ 0) :
    IsPermutationPolynomial (dickson 1 a k) ↔ Nat.Coprime k (Fintype.card K ^ 2 - 1) := by
  sorry

end Polynomial

end POLY
