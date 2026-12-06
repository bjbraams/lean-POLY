/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Kronecker's theorem: polynomials of Mahler measure one

This file states the polynomial forms of Kronecker's theorem (synopsis item 16.5):

* a monic `f ∈ ℤ[X]` with `f(0) ≠ 0` all of whose complex roots have absolute value at most `1`
  is a product of cyclotomic polynomials;
* a nonzero `f ∈ ℤ[X]` has Mahler measure `M(f) = 1` if and only if `f = ± Xᵏ g` with `k ∈ ℕ`
  and `g` a product of cyclotomic polynomials;
* an algebraic integer `β` whose conjugates are all real and lie in `[-2, 2]` is `2 cos(rπ)` for
  some `r ∈ ℚ`.

The Mahler measure is Mathlib's `Polynomial.mahlerMeasure` of the image in `ℂ[X]`; the
conjugates of `β ∈ ℂ` are the complex roots of its minimal polynomial over `ℤ`. Mathlib proves
the first statement of the synopsis for algebraic integers of number fields
(`NumberField.Embeddings.pow_eq_one_of_norm_le_one`), and that an integer polynomial with
`M = 1` is divisible by a cyclotomic polynomial
(`Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one`).

## Main results

* `POLY.Polynomial.exists_eq_prod_cyclotomic_of_norm_le_one`: the cyclotomic factorization.
* `POLY.Polynomial.mahlerMeasure_eq_one_iff`: the polynomials of Mahler measure `1`.
* `POLY.Polynomial.exists_eq_two_mul_cos_of_minpoly`: totally real algebraic integers in
  `[-2, 2]`.

## References

* V. V. Prasolov, *Polynomials*, Theorem 4.5.4, p. 175.
* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Proposition 1.1, p. 2, and
  p. 8.
* P. Borwein, *Computational Excursions in Analysis and Number Theory*, p. 15 and p. 43.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- **Kronecker's theorem, polynomial form.** A monic `f ∈ ℤ[X]` with `f(0) ≠ 0` all of whose
complex roots have absolute value at most `1` is a product of cyclotomic polynomials `Φₙ`,
`n ≥ 1`. (Prasolov, Theorem 4.5.4, p. 175; Borwein, p. 43.) -/
theorem exists_eq_prod_cyclotomic_of_norm_le_one {f : ℤ[X]} (hf : f.Monic) (h0 : f.coeff 0 ≠ 0)
    (hroots : ∀ z ∈ f.aroots ℂ, ‖z‖ ≤ 1) :
    ∃ s : Multiset ℕ, (∀ n ∈ s, 0 < n) ∧ f = (s.map fun n ↦ cyclotomic n ℤ).prod := by
  sorry

/-- **Integer polynomials of Mahler measure one.** An `f ∈ ℤ[X]` has Mahler measure `1` if and
only if `f = ± Xᵏ ∏ Φₙ` for some `k ∈ ℕ` and some finite family of cyclotomic polynomials
`Φₙ`, `n ≥ 1`. (Brunault–Zudilin, p. 8; Borwein, p. 43.) -/
theorem mahlerMeasure_eq_one_iff {f : ℤ[X]} :
    (f.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ↔
      ∃ (ε : ℤ) (k : ℕ) (s : Multiset ℕ), (ε = 1 ∨ ε = -1) ∧ (∀ n ∈ s, 0 < n) ∧
        f = C ε * X ^ k * (s.map fun n ↦ cyclotomic n ℤ).prod := by
  sorry

/-- **Totally real algebraic integers in `[-2, 2]`.** If `β ∈ ℂ` is an algebraic integer whose
conjugates (the complex roots of its minimal polynomial over `ℤ`) are all real and lie in
`[-2, 2]`, then `β = 2 cos(rπ)` for some `r ∈ ℚ`. -/
theorem exists_eq_two_mul_cos_of_minpoly {β : ℂ} (hβ : IsIntegral ℤ β)
    (h : ∀ z ∈ (minpoly ℤ β).aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2) :
    ∃ r : ℚ, β = ((2 * Real.cos (r * Real.pi) : ℝ) : ℂ) := by
  sorry

end Polynomial

end POLY
