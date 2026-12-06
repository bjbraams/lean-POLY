/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.NumberTheory.Height.MahlerMeasure

/-!
# Lehmer's problem and Dobrowolski's bound

This file states the results of synopsis item 16.6 on small Mahler measures:

* for each `d ≥ 1` there is `μ_d > 1` with `M(f) ≥ μ_d` for every irreducible monic
  `f ∈ ℤ[X]` of degree `d` that is neither cyclotomic nor `X`;
* Lehmer's polynomial `X¹⁰ + X⁹ - X⁷ - X⁶ - X⁵ - X⁴ - X³ + X + 1` is irreducible and
  reciprocal, with Mahler measure `1.17628081…`;
* **Dobrowolski's theorem**: there is an absolute constant `c₀ > 0` such that every algebraic
  number `α` of degree `d ≥ 3` that is not a root of unity satisfies
  `log M(α) ≥ c₀ (log log d / log d)³`.

Lehmer's question, whether `M(f) ≥ c` for an absolute constant `c > 1` and all `f ∈ ℤ[X]` with
`M(f) > 1`, is open and is not stated. The Mahler measure of a polynomial is Mathlib's
`Polynomial.mahlerMeasure` of its image in `ℂ[X]`, and that of an algebraic number is TauCeti's
`TauCeti.mahlerMeasure`, the measure of its primitive integral minimal polynomial.

## Main definitions

* `POLY.Polynomial.lehmerPolynomial`: Lehmer's polynomial.

## Main results

* `POLY.Polynomial.exists_one_lt_le_mahlerMeasure`: the constants `μ_d`.
* `POLY.Polynomial.irreducible_lehmerPolynomial`, `POLY.Polynomial.reverse_lehmerPolynomial`,
  `POLY.Polynomial.mahlerMeasure_lehmerPolynomial_mem`: Lehmer's polynomial.
* `POLY.Polynomial.dobrowolski`: Dobrowolski's lower bound.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Lemma 1.3 and Lehmer's
  polynomial, p. 5, and Theorem 2.5, p. 19.
* P. Borwein, *Computational Excursions in Analysis and Number Theory*, pp. 16–17.
* M. Mignotte, D. Ştefănescu, *Polynomials: An Algorithmic Approach*, Exercise 106, p. 90.
-/

public section

universe u

open Polynomial

namespace POLY

namespace Polynomial

/-- For each `d ≥ 1` there is `μ_d > 1` such that `M(f) ≥ μ_d` for every irreducible monic
`f ∈ ℤ[X]` of degree `d` that is not a cyclotomic polynomial and is not `X`.
(Brunault–Zudilin, Lemma 1.3, p. 5.) -/
theorem exists_one_lt_le_mahlerMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f.natDegree = d → f ≠ X →
      (∀ n : ℕ, f ≠ cyclotomic n ℤ) → μ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  sorry

/-- **Lehmer's polynomial** `X¹⁰ + X⁹ - X⁷ - X⁶ - X⁵ - X⁴ - X³ + X + 1`. -/
noncomputable def lehmerPolynomial : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- Unfolding `lehmerPolynomial`. -/
theorem lehmerPolynomial_def :
    lehmerPolynomial = X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  rw [lehmerPolynomial]

/-- Lehmer's polynomial is irreducible in `ℤ[X]`. (Brunault–Zudilin, p. 5.) -/
theorem irreducible_lehmerPolynomial : Irreducible lehmerPolynomial := by
  sorry

/-- Lehmer's polynomial is reciprocal: `X¹⁰ L(1/X) = L(X)`. (Brunault–Zudilin, p. 5.) -/
theorem reverse_lehmerPolynomial : lehmerPolynomial.reverse = lehmerPolynomial := by
  sorry

/-- The Mahler measure of Lehmer's polynomial is `1.17628081…`.
(Brunault–Zudilin, p. 5; Mignotte–Ştefănescu, Exercise 106, p. 90, for `1.17 < M < 1.18`.) -/
theorem mahlerMeasure_lehmerPolynomial_mem :
    (lehmerPolynomial.map (Int.castRingHom ℂ)).mahlerMeasure ∈
      Set.Ico (1.17628081 : ℝ) 1.17628082 := by
  sorry

/-- **Dobrowolski's theorem.** There is an absolute constant `c₀ > 0` such that every algebraic
number `α` (in a field of characteristic `0`) of degree `d ≥ 3` over `ℚ` that is not a root of
unity satisfies `log M(α) ≥ c₀ (log log d / log d)³`. (Brunault–Zudilin, Theorem 2.5,
p. 19.) -/
theorem dobrowolski :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (F : Type u) [Field F] [CharZero F] (α : F), IsAlgebraic ℚ α →
      3 ≤ (minpoly ℚ α).natDegree → (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
        c₀ * (Real.log (Real.log (minpoly ℚ α).natDegree) /
            Real.log (minpoly ℚ α).natDegree) ^ 3 ≤
          Real.log (TauCeti.mahlerMeasure α) := by
  sorry

end Polynomial

end POLY
