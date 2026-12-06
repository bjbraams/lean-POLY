/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Alternating polynomials

A polynomial `f ∈ R[x_σ]` is **alternating** if `π f = sgn(π) f` for every permutation `π` of
the variables. Let `Δ = ∏_{i<j} (xᵢ - xⱼ) = det (xᵢ^{n-1-j})` be the Vandermonde polynomial in
the variables `x₀, …, x_{n-1}`. This file states the structure theorem for alternating
polynomials (synopsis item 6.7):

* over an integral domain `D` of characteristic `≠ 2`, every alternating `f ∈ D[x₀, …, x_{n-1}]`
  is `Δ g` for a unique symmetric `g`;
* if moreover `2` is invertible in `D`, every polynomial invariant under the alternating group
  `Aₙ` is `g + h Δ` with `g, h` symmetric, and for `n ≥ 2` the pair `(g, h)` is unique.

In characteristic `2` every alternating polynomial is symmetric
(`POLY.MvPolynomial.IsAlternating.isSymmetric_of_two_eq_zero`) and the first statement fails
(for `n = 2`, `x₀ + x₁` is alternating but not divisible by `Δ = x₀ - x₁`). For `n ≤ 1` the
decomposition `g + h Δ` is not unique, since `Δ = 1`.

The Vandermonde polynomial is TauCeti's alternant `TauCeti.alternant` for the exponents
`n - 1, n - 2, …, 0`; it is alternating by `TauCeti.rename_alternant`. The proof of the
structure theorem divides an alternating polynomial successively by the factors `xᵢ - xⱼ`, each
monic in `xᵢ`, using that the quotient still vanishes on the remaining diagonals because
`D[x]` is a domain, and decomposes an `Aₙ`-invariant `f` as `½ (f + τf) + ½ (f - τf)` for a
transposition `τ`.

## Main definitions

* `POLY.MvPolynomial.IsAlternating`: alternating polynomials.
* `POLY.MvPolynomial.vandermonde n R`: the Vandermonde polynomial `Δ`.

## Main results

* `POLY.MvPolynomial.isAlternating_vandermonde`, `POLY.MvPolynomial.isSymmetric_vandermonde_sq`
  and the closure properties of alternating polynomials (proved).
* `POLY.MvPolynomial.IsAlternating.exists_unique_eq_vandermonde_mul`: alternating polynomials
  are `Δ` times a unique symmetric polynomial.
* `POLY.MvPolynomial.exists_eq_add_mul_vandermonde`,
  `POLY.MvPolynomial.eq_and_eq_of_add_mul_vandermonde_eq`: the decomposition of
  `Aₙ`-invariant polynomials and its uniqueness.
* `POLY.MvPolynomial.vandermonde_two_sq`, `POLY.MvPolynomial.vandermonde_three_sq`: `Δ²` in
  terms of `e₁, e₂, e₃` for `n = 2, 3` (proved).

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 3.1.2, p. 81.
* B. Sturmfels, *Algorithms in Invariant Theory*, 2nd ed., Springer (2008), Proposition 1.1.3,
  p. 5.
* S. Lang, *Algebra*, revised 3rd ed., Springer (2002), p. 193, and Exercise IV.12, p. 215.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial Equiv

section Alternating

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- A polynomial `f` is **alternating** if permuting the variables by `π` multiplies it by the
sign of `π`, for every permutation `π`. -/
def IsAlternating (f : MvPolynomial σ R) : Prop :=
  ∀ π : Perm σ, rename π f = Perm.sign π • f

/-- The defining property of alternating polynomials. -/
theorem isAlternating_iff {f : MvPolynomial σ R} :
    IsAlternating f ↔ ∀ π : Perm σ, rename π f = Perm.sign π • f :=
  Iff.rfl

/-- The zero polynomial is alternating. -/
@[simp]
theorem isAlternating_zero : IsAlternating (0 : MvPolynomial σ R) := by
  simp [IsAlternating]

/-- A sum of alternating polynomials is alternating. -/
theorem IsAlternating.add {f g : MvPolynomial σ R} (hf : IsAlternating f)
    (hg : IsAlternating g) : IsAlternating (f + g) := fun π ↦ by
  rw [map_add, hf π, hg π, smul_add]

/-- The negative of an alternating polynomial is alternating. -/
theorem IsAlternating.neg {f : MvPolynomial σ R} (hf : IsAlternating f) :
    IsAlternating (-f) := fun π ↦ by
  rw [map_neg, hf π, smul_neg]

/-- The product of an alternating and a symmetric polynomial is alternating. -/
theorem IsAlternating.mul_isSymmetric {f g : MvPolynomial σ R} (hf : IsAlternating f)
    (hg : g.IsSymmetric) : IsAlternating (f * g) := fun π ↦ by
  rw [map_mul, hf π, hg π, smul_mul_assoc]

/-- The product of two alternating polynomials is symmetric. -/
theorem IsAlternating.isSymmetric_mul {f g : MvPolynomial σ R} (hf : IsAlternating f)
    (hg : IsAlternating g) : (f * g).IsSymmetric := fun π ↦ by
  rw [map_mul, hf π, hg π, smul_mul_smul_comm, Int.units_mul_self, one_smul]

/-- In characteristic `2` every alternating polynomial is symmetric, because the sign
`-1` acts trivially. -/
theorem IsAlternating.isSymmetric_of_two_eq_zero (h2 : (2 : R) = 0) {f : MvPolynomial σ R}
    (hf : IsAlternating f) : f.IsSymmetric := fun π ↦ by
  rw [hf π]
  rcases Int.units_eq_one_or (Perm.sign π) with h | h
  · rw [h, one_smul]
  · have h2' : (2 : MvPolynomial σ R) = 0 := by
      rw [← map_ofNat C 2, h2, C_0]
    rw [h, Units.neg_smul, one_smul, neg_eq_iff_add_eq_zero, ← two_mul, h2', zero_mul]

end Alternating

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The **Vandermonde polynomial** `Δ = det (xᵢ^{n-1-j}) = ∏_{i<j} (xᵢ - xⱼ)` in the variables
`x₀, …, x_{n-1}`, defined as TauCeti's alternant for the exponents `n - 1, n - 2, …, 0`. -/
noncomputable def vandermonde : MvPolynomial (Fin n) R :=
  TauCeti.alternant (Fin n) R fun j ↦ n - 1 - j

variable {n R}

/-- The Vandermonde polynomial is the alternant `det (xᵢ^{n-1-j})`. -/
theorem vandermonde_def :
    vandermonde n R = TauCeti.alternant (Fin n) R fun j ↦ n - 1 - j :=
  (rfl)

/-- The Vandermonde polynomial is the product `∏_{i<j} (xᵢ - xⱼ)`. -/
theorem vandermonde_eq_prod :
    vandermonde n R = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j) := by
  have hα : (fun j : Fin n ↦ n - 1 - (j : ℕ)) = (fun j : Fin n ↦ (j : ℕ)) ∘ Fin.revPerm := by
    ext j
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hsum : ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i), Finset.sum_range_reflect (fun i ↦ i) n,
      Finset.sum_range_id, Nat.choose_two_right]
  have hprod : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) R) - X j) =
      (-1) ^ n.choose 2 * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X j - X i) := by
    simp_rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, neg_one_mul, neg_sub]
  rw [vandermonde, hα, TauCeti.alternant_comp_perm, TauCeti.alternant_fin_val_eq_vandermonde,
    hprod, Fin.sign_revPerm, Units.smul_def, zsmul_eq_mul]
  simp

/-- The Vandermonde polynomial is alternating. -/
theorem isAlternating_vandermonde : IsAlternating (vandermonde n R) := fun π ↦
  TauCeti.rename_alternant π _

/-- The square of the Vandermonde polynomial is symmetric. -/
theorem isSymmetric_vandermonde_sq : (vandermonde n R ^ 2).IsSymmetric := by
  rw [sq]
  exact isAlternating_vandermonde.isSymmetric_mul isAlternating_vandermonde

/-- **Alternating polynomials are divisible by the Vandermonde polynomial**: over an integral
domain `D` with `2 ≠ 0`, every alternating polynomial `f` in `x₀, …, x_{n-1}` is `Δ g` for a
unique symmetric polynomial `g`. Prasolov, Theorem 3.1.2, p. 81. -/
theorem IsAlternating.exists_unique_eq_vandermonde_mul {D : Type*} [CommRing D] [IsDomain D]
    (h2 : (2 : D) ≠ 0) {f : MvPolynomial (Fin n) D} (hf : IsAlternating f) :
    ∃! g : MvPolynomial (Fin n) D, g.IsSymmetric ∧ f = vandermonde n D * g := by
  sorry

/-- **Invariants of the alternating group**: over an integral domain `D` in which `2` is
invertible, every polynomial in `x₀, …, x_{n-1}` invariant under the alternating group `Aₙ` is
`g + h Δ` with `g, h` symmetric. Sturmfels, Proposition 1.1.3, p. 5. -/
theorem exists_eq_add_mul_vandermonde {D : Type*} [CommRing D] [IsDomain D]
    (h2 : IsUnit (2 : D)) {f : MvPolynomial (Fin n) D}
    (hf : ∀ π ∈ alternatingGroup (Fin n), rename π f = f) :
    ∃ g h : MvPolynomial (Fin n) D, g.IsSymmetric ∧ h.IsSymmetric ∧
      f = g + h * vandermonde n D := by
  sorry

/-- **Uniqueness of the decomposition of `Aₙ`-invariants**: over an integral domain `D` with
`2 ≠ 0` and for `n ≥ 2`, if `g + h Δ = g' + h' Δ` with `g, h, g', h'` symmetric, then `g = g'`
and `h = h'`. For `n ≤ 1` this fails, since `Δ = 1`. Sturmfels, Proposition 1.1.3, p. 5. -/
theorem eq_and_eq_of_add_mul_vandermonde_eq {D : Type*} [CommRing D] [IsDomain D]
    (h2 : (2 : D) ≠ 0) (hn : 2 ≤ n) {g h g' h' : MvPolynomial (Fin n) D} (hg : g.IsSymmetric)
    (hh : h.IsSymmetric) (hg' : g'.IsSymmetric) (hh' : h'.IsSymmetric)
    (heq : g + h * vandermonde n D = g' + h' * vandermonde n D) : g = g' ∧ h = h' := by
  sorry

/-- For two variables, `Δ² = e₁² - 4 e₂`. Lang, Exercise IV.12, p. 215. -/
theorem vandermonde_two_sq :
    vandermonde 2 R ^ 2 = esymm (Fin 2) R 1 ^ 2 - 4 * esymm (Fin 2) R 2 := by
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  rw [vandermonde, TauCeti.alternant_def, Matrix.det_fin_two]
  simp [esymm, Finset.powersetCard_one, h2]
  ring

/-- For three variables, `Δ² = e₁² e₂² - 4 e₂³ - 4 e₁³ e₃ + 18 e₁ e₂ e₃ - 27 e₃²`.
Lang, p. 193, and Exercise IV.12, p. 215. -/
theorem vandermonde_three_sq :
    vandermonde 3 R ^ 2 =
      esymm (Fin 3) R 1 ^ 2 * esymm (Fin 3) R 2 ^ 2 - 4 * esymm (Fin 3) R 2 ^ 3 -
        4 * esymm (Fin 3) R 1 ^ 3 * esymm (Fin 3) R 3 +
        18 * esymm (Fin 3) R 1 * esymm (Fin 3) R 2 * esymm (Fin 3) R 3 -
        27 * esymm (Fin 3) R 3 ^ 2 := by
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have h3 : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {Finset.univ} := by decide
  have hs : ∑ t ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
      ∏ i ∈ t, (X i : MvPolynomial (Fin 3) R) = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    ring
  rw [vandermonde, TauCeti.alternant_def, Matrix.det_fin_three]
  simp [esymm, Finset.powersetCard_one, h2, h3, hs, Fin.sum_univ_three, Fin.prod_univ_three]
  ring

end MvPolynomial

end POLY
