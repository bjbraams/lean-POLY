/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Power series solutions of `H(v) = 1`

Let `H` be a polynomial with coefficients in the power series ring `L⟦X⟧` over a field `L`
whose reduction modulo `X` is the monomial `b V ^ e`, with `b ≠ 0` and `e` invertible in `L`. For
every `β ∈ L` with `b β ^ e = 1` there is a unique power series `v` with constant term `β` and
`H(v) = 1`. This is the form of Hensel's lemma used to expand the roots of `f(x) = c + X ^ m`
near a root of `f - c`, and the roots of `f(x) = X ^ (-m)` near infinity, as power series.

The polynomial `H` need not be monic. The proof applies Hensel's lemma for monic polynomials
(`Polynomial.Monic.existsUnique_isRoot_constantCoeff_eq`, from TauCeti) to the reversed
polynomial `V ^ N H(1 / V) - V ^ N`, `N = deg H`, whose leading coefficient `H(0) - 1` is a unit,
and whose reduction `b V ^ (N - e) - V ^ N` has the simple root `1 / β`.

## Main results

* `POLY.PowerSeries.existsUnique_eval_eq_one`: the unique power series solution of `H(v) = 1`
  with prescribed constant term.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.5, proofs of Lemmas 6 and 7, pp. 55–56.
-/

public section

open Polynomial
open scoped PowerSeries

namespace POLY

namespace PowerSeries

variable {L : Type*} [Field L]

/-- A power series with nonzero constant term is a unit. -/
theorem isUnit_of_constantCoeff_ne_zero {v : L⟦X⟧} (hv : PowerSeries.constantCoeff v ≠ 0) :
    IsUnit v :=
  _root_.PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hv)

/-- Evaluation of a reflected polynomial at an inverse: `V ^ N H(1 / V) = (reflect N H)(V)`
for units `V`. -/
theorem eval_reflect_mul_pow {R : Type*} [CommRing R] {H : R[X]} {N : ℕ} (hN : H.natDegree ≤ N)
    (u : Rˣ) : (reflect N H).eval (u : R) * (↑u⁻¹ : R) ^ N = H.eval (↑u⁻¹ : R) := by
  let _ : Invertible (↑u⁻¹ : R) := ⟨u, u.mul_inv, u.inv_mul⟩
  have h := eval₂_reflect_mul_pow (RingHom.id R) (↑u⁻¹ : R) N H hN
  rwa [eval₂_id, eval₂_id] at h

/-- **Power series solutions of `H(v) = 1`.** If `H ∈ L⟦X⟧[V]` reduces modulo `X` to `b V ^ e`
with `e` invertible in `L`, then for each `β` with `b β ^ e = 1` there is exactly one power
series `v` with `H(v) = 1` and constant term `β`. -/
theorem existsUnique_eval_eq_one {H : L⟦X⟧[X]} {e : ℕ} (he : (e : L) ≠ 0) {b β : L}
    (hH : H.map PowerSeries.constantCoeff = C b * X ^ e) (hβ : b * β ^ e = 1) :
    ∃! v : L⟦X⟧, H.eval v = 1 ∧ PowerSeries.constantCoeff v = β := by
  have he0 : e ≠ 0 := by rintro rfl; exact he Nat.cast_zero
  have hb : b ≠ 0 := by rintro rfl; rw [zero_mul] at hβ; exact zero_ne_one hβ
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow he0, mul_zero] at hβ; exact zero_ne_one hβ
  have hcoeff : ∀ k, PowerSeries.constantCoeff (H.coeff k) = if k = e then b else 0 := fun k ↦ by
    rw [← coeff_map, hH, coeff_C_mul_X_pow]
  set N := H.natDegree
  have heN : e ≤ N := by
    refine le_natDegree_of_ne_zero fun h ↦ hb ?_
    simpa [h] using (hcoeff e).symm
  -- the reversed polynomial and its leading coefficient
  set R := reflect N H - X ^ N with hR
  have hc0 : PowerSeries.constantCoeff (H.coeff 0 - 1) = -1 := by
    rw [map_sub, hcoeff, ite_eq_right_iff.2 (fun h ↦ absurd h.symm he0), map_one, zero_sub]
  obtain ⟨w, hw⟩ := isUnit_of_constantCoeff_ne_zero (v := H.coeff 0 - 1)
    (by rw [hc0]; exact neg_ne_zero.2 one_ne_zero)
  have hRdeg : R.natDegree ≤ N := by
    refine (max_self N).le.trans' (natDegree_sub_le_of_le (m := N) (n := N) ?_
      (natDegree_X_pow_le (R := L⟦X⟧) N))
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
    rw [coeff_reflect, ← revAtFun_eq, revAtFun, ite_eq_right_iff.2 (fun h ↦ absurd h (by omega))]
    exact coeff_eq_zero_of_natDegree_lt hi
  have hRN : R.coeff N = H.coeff 0 - 1 := by
    rw [hR, coeff_sub, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_X_pow_self]
  set R' := C (↑w⁻¹ : L⟦X⟧) * R
  have hR' : R'.Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one N ((natDegree_C_mul_le _ _).trans hRdeg) ?_
    rw [coeff_C_mul, hRN, ← hw, Units.inv_mul]
  have hR'map : R'.map PowerSeries.constantCoeff = X ^ N - C b * X ^ (N - e) := by
    have hw' : PowerSeries.constantCoeff (↑w⁻¹ : L⟦X⟧) = -1 := by
      have h1 : PowerSeries.constantCoeff (↑w⁻¹ : L⟦X⟧) * PowerSeries.constantCoeff (w : L⟦X⟧) =
          1 := by rw [← map_mul, Units.inv_mul, map_one]
      rwa [hw, hc0, mul_neg_one, neg_eq_iff_eq_neg] at h1
    rw [Polynomial.map_mul, map_C, hw', hR, Polynomial.map_sub, ← reflect_map, hH,
      reflect_C_mul_X_pow, revAt_le heN, Polynomial.map_pow, map_X, map_neg, map_one]
    ring
  have hg : R'.map PowerSeries.constantCoeff = X ^ (N - e) * (X ^ e - C b) := by
    rw [hR'map, mul_sub, ← pow_add, Nat.sub_add_cancel heN, mul_comm (X ^ (N - e)) (C b)]
  set a := β⁻¹
  have ha0 : a ≠ 0 := inv_ne_zero hβ0
  have hae : a ^ e = b := by
    rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_left hβ).symm
  have hroot : (R'.map PowerSeries.constantCoeff).IsRoot a := by
    simp only [hg, IsRoot, eval_mul, eval_sub, eval_pow, eval_X, eval_C, hae, sub_self, mul_zero]
  have hunit : IsUnit ((R'.map PowerSeries.constantCoeff).derivative.eval a) := by
    simp only [hg, derivative_mul, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
      eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, hae, sub_self, mul_zero, zero_add]
    exact isUnit_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ ha0) (mul_ne_zero he (pow_ne_zero _ ha0)))
  have key : ∀ U : L⟦X⟧ˣ, R'.IsRoot (U : L⟦X⟧) ↔ H.eval (↑U⁻¹ : L⟦X⟧) = 1 := by
    intro U
    rw [← eval_reflect_mul_pow le_rfl U, IsRoot, eval_mul, eval_C, Units.mul_right_eq_zero, hR,
      eval_sub, eval_pow, eval_X, sub_eq_zero]
    constructor
    · intro h
      rw [h, ← mul_pow, Units.mul_inv, one_pow]
    · intro h
      calc _ = (reflect N H).eval (U : L⟦X⟧) * ((↑U⁻¹ : L⟦X⟧) ^ N * (U : L⟦X⟧) ^ N) := by
            rw [← mul_pow, Units.inv_mul, one_pow, mul_one]
        _ = (U : L⟦X⟧) ^ N := by rw [← mul_assoc, h, one_mul]
  have hinv : ∀ U : L⟦X⟧ˣ, PowerSeries.constantCoeff (↑U⁻¹ : L⟦X⟧) =
      (PowerSeries.constantCoeff (U : L⟦X⟧))⁻¹ := fun U ↦ map_units_inv _ U
  obtain ⟨u, ⟨hu1, hu2⟩, huniq⟩ := hR'.existsUnique_isRoot_constantCoeff_eq hroot hunit
  obtain ⟨U, rfl⟩ := isUnit_of_constantCoeff_ne_zero (hu2 ▸ ha0)
  refine ⟨↑U⁻¹, ⟨(key U).1 hu1, by rw [hinv, hu2, inv_inv]⟩, fun v ⟨hv1, hv2⟩ ↦ ?_⟩
  obtain ⟨V, rfl⟩ := isUnit_of_constantCoeff_ne_zero (v := v) (hv2 ▸ hβ0)
  have hV : (↑V⁻¹ : L⟦X⟧) = U := huniq _ ⟨(key V⁻¹).2 (by rwa [inv_inv]), by rw [hinv, hv2]⟩
  rw [← Units.ext hV, inv_inv]

end PowerSeries

end POLY
