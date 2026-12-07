/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.FieldTheory.GaloisGroups.Label
public import TauCeti.FieldTheory.GaloisGroups.Resolvent.Quartic.Basic

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.GaloisGroups.Quartic.Basic
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Ferrari's reduction of the quartic

Let `f = x⁴ + bx² + cx + d` be a reduced quartic over a commutative ring, with roots
`α₁, …, α₄`, so that `f = ∏ᵢ (x - αᵢ)`. **Ferrari's reduction**: for a fixed root `αᵢ`, the
three sums `βⱼ = αᵢ + αⱼ`, `j ≠ i`, satisfy

* the squares `βⱼ²` are the roots of the cubic `x³ + 2bx² + (b² - 4d)x - c²`;
* `∏ⱼ βⱼ = -c`;
* `∑ⱼ βⱼ = 2αᵢ`, so `αᵢ = (β₁ + β₂ + β₃)/2` when `2` is invertible.

Thus the roots of a quartic are obtained from those of a cubic by extracting square roots. The
cubic is the resolvent cubic `R = ∏ (x - θⱼ)` of the quartic shifted by `x ↦ x + b`, since
`βⱼ² = θⱼ - b` for the sums `θⱼ` of products of pairs of roots. The classification of quartic
Galois groups by the resolvent cubic is TauCeti's (`TauCeti.hasGaloisLabel_four_one_iff` and its
companions); this file adds the example `x⁴ - 10x² + 1` over `ℚ`, the minimal polynomial of
`√2 + √3`, with Galois group `V₄` (label `4T2`, 0-based index `1`), following TauCeti's treatment
of `x⁴ + 1` in `TauCeti.FieldTheory.GaloisGroups.Quartic.Examples`: irreducibility by TauCeti's
`Polynomial.Monic.irreducible_map_of_natDegree_eq_four` and
`Polynomial.X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff`, and the label by
`TauCeti.hasGaloisLabel_four_one_iff_splits_resolvent`.

## Main results

* `POLY.Polynomial.vieta_of_X_pow_four_add`: Vieta's formulas for a reduced quartic.
* `POLY.Polynomial.ferrari_prod_X_sub_C_sq`: the squares `βⱼ²` are the roots of
  `x³ + 2bx² + (b² - 4d)x - c²`.
* `POLY.Polynomial.ferrari_prod`: `∏ⱼ βⱼ = -c`.
* `POLY.Polynomial.ferrari_sum`: `∑ⱼ βⱼ = 2αᵢ`.
* `POLY.Polynomial.ferrari_root_eq`: `αᵢ = (∑ⱼ βⱼ)/2`.
* `POLY.Polynomial.hasGaloisLabel_X_pow_four_sub_ten_mul_X_sq_add_one`: `Gal(x⁴ - 10x² + 1) = V₄`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), §1.4, pp. 28–29, and §18.5,
  pp. 214–217.
* J.-P. Escofier, *Galois Theory*, Springer GTM 204 (2001), §10.8, pp. 186–187.
* S. Roman, *Field Theory*, 2nd ed., Springer GTM 158 (2006), Theorem 7.5.4, p. 190.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R] {b c d : R} {α : Fin 4 → R}

/-- **Vieta's formulas for a reduced quartic.** If `x⁴ + bx² + cx + d = ∏ᵢ (x - αᵢ)`, then
`∑ αᵢ = 0`, `b = e₂(α)`, `c = -e₃(α)` and `d = e₄(α)`. -/
theorem vieta_of_X_pow_four_add (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) :
    α 0 + α 1 + α 2 + α 3 = 0 ∧
      b = α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 ∧
      c = -(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) ∧
      d = α 0 * α 1 * α 2 * α 3 := by
  have h : (∏ j, (X - C (α j))) = X ^ 4 - C (α 0 + α 1 + α 2 + α 3) * X ^ 3 +
      C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * X ^ 2 -
      C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) * X +
      C (α 0 * α 1 * α 2 * α 3) := by
    simp only [Fin.prod_univ_four, map_add, map_mul]
    ring
  rw [h] at hf
  have h3 := congrArg (fun p : R[X] ↦ p.coeff 3) hf
  have h2 := congrArg (fun p : R[X] ↦ p.coeff 2) hf
  have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) hf
  have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) hf
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  exact ⟨by linear_combination h3, by linear_combination h2, by linear_combination h1,
    by linear_combination h0⟩

/-- The complements of the points of `Fin 4`. -/
private theorem univ_erase_fin_four :
    Finset.univ.erase (0 : Fin 4) = {1, 2, 3} ∧ Finset.univ.erase (1 : Fin 4) = {0, 2, 3} ∧
      Finset.univ.erase (2 : Fin 4) = {0, 1, 3} ∧ Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by
  decide

/-- **Ferrari's resolvent.** If `x⁴ + bx² + cx + d = ∏ᵢ (x - αᵢ)`, then for each root `αᵢ` the
squares of the three sums `αᵢ + αⱼ`, `j ≠ i`, are the roots of `x³ + 2bx² + (b² - 4d)x - c²`
(Stewart, §1.4, pp. 28–29; Escofier, §10.8, pp. 186–187). -/
theorem ferrari_prod_X_sub_C_sq
    (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) (i : Fin 4) :
    ∏ j ∈ Finset.univ.erase i, (X - C ((α i + α j) ^ 2)) =
      X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * d) * X - C (c ^ 2) := by
  obtain ⟨h1, rfl, rfl, rfl⟩ := vieta_of_X_pow_four_add hf
  obtain ⟨e0, e1, e2, e3⟩ := univ_erase_fin_four
  have h0 : α 0 = -(α 1 + α 2 + α 3) := by linear_combination h1
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, e0, e1, e2, e3,
      Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, h0] <;>
    simp only [map_add, map_mul, map_neg, map_sub, map_pow, map_ofNat] <;>
    ring

/-- In Ferrari's reduction, the product of the three sums `αᵢ + αⱼ`, `j ≠ i`, is `-c`
(Stewart, §1.4, pp. 28–29). -/
theorem ferrari_prod (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) :
    ∏ j ∈ Finset.univ.erase i, (α i + α j) = -c := by
  obtain ⟨h1, -, rfl, -⟩ := vieta_of_X_pow_four_add hf
  obtain ⟨e0, e1, e2, e3⟩ := univ_erase_fin_four
  fin_cases i <;> simp [e0, e1, e2, e3]
  · linear_combination α 0 ^ 2 * h1
  · linear_combination α 1 ^ 2 * h1
  · linear_combination α 2 ^ 2 * h1
  · linear_combination α 3 ^ 2 * h1

/-- In Ferrari's reduction, the sum of the three sums `αᵢ + αⱼ`, `j ≠ i`, is `2αᵢ`, because the
roots of a reduced quartic add up to `0`. -/
theorem ferrari_sum (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) :
    ∑ j ∈ Finset.univ.erase i, (α i + α j) = 2 * α i := by
  obtain ⟨h1, -⟩ := vieta_of_X_pow_four_add hf
  obtain ⟨e0, e1, e2, e3⟩ := univ_erase_fin_four
  fin_cases i <;> simp [e0, e1, e2, e3] <;> linear_combination h1

end CommRing

/-- **Ferrari's formula for the roots.** Over a field of characteristic different from `2`, if
`x⁴ + bx² + cx + d = ∏ᵢ (x - αᵢ)`, then each root is `αᵢ = (β₁ + β₂ + β₃)/2` with
`βⱼ = αᵢ + αⱼ`, `j ≠ i`; the `βⱼ` are square roots of the roots of the cubic of
`POLY.Polynomial.ferrari_prod_X_sub_C_sq` with product `-c` (Stewart, §1.4, pp. 28–29). -/
theorem ferrari_root_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {b c d : K} {α : Fin 4 → K}
    (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) (i : Fin 4) :
    α i = (∑ j ∈ Finset.univ.erase i, (α i + α j)) / 2 := by
  rw [ferrari_sum hf i, mul_div_cancel_left₀ _ h2]

/-- `x⁴ - 10x² + 1` is irreducible over `ℚ`: it has no integral root, and a monic integral
quadratic factor `x² + ax + b` would force `a = 0` and `b² + 10b + 1 = 0`, or `b = ±1` and
`a² ∈ {8, 12}`. -/
theorem irreducible_X_pow_four_sub_ten_mul_X_sq_add_one :
    Irreducible (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) := by
  have := Monic.irreducible_map_of_natDegree_eq_four (K := ℚ)
    (g := (X ^ 4 - 10 * X ^ 2 + 1 : ℤ[X])) (by monicity!) (by compute_degree!)
    (fun m hm => by
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat, eval_one] at hm
      have h1 : m ^ 2 * (m ^ 2 - 10) = -1 := by linear_combination hm
      have : m ^ 2 ∣ 1 := ⟨-(m ^ 2 - 10), by linear_combination h1⟩
      have hm1 : m ^ 2 = 1 := by
        have := Int.eq_one_of_dvd_one (sq_nonneg m) this
        exact this
      rw [hm1] at h1
      norm_num at h1)
    (fun a b hab => by
      have hform : (X ^ 4 - 10 * X ^ 2 + 1 : ℤ[X]) = X ^ 4 + C (-10) * X ^ 2 + C 0 * X + C 1 := by
        simp only [map_neg, map_ofNat, C_0, zero_mul, add_zero, map_one]
        ring
      rw [hform, X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff] at hab
      obtain ⟨h1, h0⟩ := hab
      have h1' : a * (a ^ 2 - 2 * b - 10) = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h1' with rfl | ha
      · have hb1 : -10 < b := by nlinarith
        have hb2 : b < 0 := by nlinarith
        interval_cases b <;> norm_num at h0
      · have hb : b ^ 2 = 1 := by linear_combination -h0 - b * ha
        have hb' : (b - 1) * (b + 1) = 0 := by linear_combination hb
        rcases mul_eq_zero.1 hb' with hb1 | hb1 <;>
        · obtain ⟨ha1, ha2⟩ : -4 ≤ a ∧ a ≤ 4 := ⟨by nlinarith, by nlinarith⟩
          interval_cases a <;> omega)
  simpa using this

/-- The resolvent cubic of `x⁴ - 10x² + 1` is `(x + 10)(x - 2)(x + 2)`. -/
theorem quarticD4Spec_specialize_X_pow_four_sub_ten_mul_X_sq_add_one :
    TauCeti.quarticD4Spec.specialize ℚ (X ^ 4 - 10 * X ^ 2 + 1) =
      (X + C 10) * (X - C 2) * (X + C 2) := by
  rw [TauCeti.quarticD4Spec_specialize]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_one]
  norm_num [map_ofNat]
  ring

/-- **`x⁴ - 10x² + 1` has Galois group `V₄` over `ℚ`** (label `4T2`): it is irreducible, and its
resolvent cubic splits over `ℚ` (Roman, Theorem 7.5.4, p. 190). Its roots are `±√2 ± √3`. -/
theorem hasGaloisLabel_X_pow_four_sub_ten_mul_X_sq_add_one :
    TauCeti.HasGaloisLabel (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X])
      (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 4) := by
  refine (TauCeti.hasGaloisLabel_four_one_iff_splits_resolvent (by simp) (by monicity!)).mpr
    ⟨irreducible_X_pow_four_sub_ten_mul_X_sq_add_one, by compute_degree!, ?_⟩
  rw [quarticD4Spec_specialize_X_pow_four_sub_ten_mul_X_sq_add_one]
  exact ((Splits.X_add_C _).mul (Splits.X_sub_C _)).mul (Splits.X_add_C _)

end Polynomial

end POLY
