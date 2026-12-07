/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Polynomial.Dickson
public import POLY.Composition.Basic

import Mathlib.Algebra.Polynomial.Derivative
import POLY.Composition.Dickson

/-!
# Descent of composition identities along field homomorphisms

Let `φ : F → L` be a homomorphism of fields. This file collects tools for descending
composition identities over `L` to `F`, used in Schinzel's reduction of Ritt's second theorem
to algebraically closed fields:

* a linear left factor `Λ` with `Q^φ = Λ ∘ R^φ` comes from a linear polynomial over `F`;
* a polynomial whose image is `xʳ P(xⁿ)` is itself of that form over `F`;
* the scaling law `Dₙ(c x, c² a) = cⁿ Dₙ(x, a)` and the vanishing of `Dₙ(x, a)'` when `n = 0`
  in the coefficient ring.

## Main results

* `POLY.Polynomial.exists_linear_of_map_eq_comp`: descent of a linear left factor.
* `POLY.Polynomial.exists_X_pow_mul_expand_of_map_eq`: descent of the form `xʳ P(xⁿ)`.
* `POLY.Polynomial.dickson_one_comp_C_mul_X`: `Dₙ(c x, c² a) = cⁿ Dₙ(x, a)`.
* `POLY.Polynomial.derivative_dickson_one_eq_zero`: `Dₙ(x, a)' = 0` when `n = 0` in `R`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Lemma 2, pp. 25–27.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Field

variable {F L : Type*} [Field F] [Field L]

/-- A linear polynomial is `βx + γ` with `β ≠ 0`. -/
theorem eq_C_mul_X_add_C_of_natDegree_eq_one {l : L[X]} (hl : l.natDegree = 1) :
    l.coeff 1 ≠ 0 ∧ l = C (l.coeff 1) * X + C (l.coeff 0) := by
  refine ⟨?_, eq_X_add_C_of_natDegree_le_one hl.le⟩
  rw [← hl, coeff_natDegree, Ne, leadingCoeff_eq_zero]
  rintro rfl
  simp at hl

/-- **Descent of a linear left factor.** If `Q, R ∈ F[x]` with `R` nonconstant and
`Q^φ = Λ ∘ R^φ` for a linear `Λ ∈ L[x]`, then `Λ = ℓ^φ` for a linear `ℓ ∈ F[x]` with
`Q = ℓ ∘ R`. -/
theorem exists_linear_of_map_eq_comp (φ : F →+* L) {Q R : F[X]} (hR : 0 < R.natDegree)
    {Λ : L[X]} (hΛ : Λ.natDegree = 1) (h : Q.map φ = Λ.comp (R.map φ)) :
    ∃ ℓ : F[X], ℓ.natDegree = 1 ∧ ℓ.map φ = Λ ∧ Q = ℓ.comp R := by
  obtain ⟨hu, hΛ'⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hΛ
  set u := Λ.coeff 1
  set w := Λ.coeff 0
  have hQ : ∀ k, φ (Q.coeff k) = u * φ (R.coeff k) + if k = 0 then w else 0 := by
    intro k
    rw [← coeff_map, h, hΛ', add_comp, mul_comp, C_comp, X_comp, C_comp, coeff_add,
      coeff_C_mul, coeff_map, coeff_C]
  set d := R.natDegree
  have hRd : R.coeff d ≠ 0 := by
    rw [coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp [d] at hR
  set u' := Q.coeff d / R.coeff d
  have hu' : φ u' = u := by
    rw [map_div₀, hQ, ite_eq_right hR.ne', add_zero,
      mul_div_cancel_right₀ _ ((map_ne_zero φ).2 hRd)]
  set w' := Q.coeff 0 - u' * R.coeff 0
  have hw' : φ w' = w := by
    rw [map_sub, map_mul, hQ, ite_eq_left rfl, hu', add_sub_cancel_left]
  have hℓ : (C u' * X + C w').map φ = Λ := by
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_C, hu', hw', ← hΛ']
  have hu0 : u' ≠ 0 := fun h0 ↦ hu (by rw [← hu', h0, map_zero])
  refine ⟨C u' * X + C w', natDegree_linear hu0, hℓ, map_injective φ φ.injective ?_⟩
  rw [h, Polynomial.map_comp, hℓ]

/-- A linear polynomial `l = βx + γ` is the scaling `βx` composed with the translation
`x + γ/β`. -/
theorem eq_C_mul_X_comp_X_add_C {l : L[X]} (hl : l.natDegree = 1) :
    l = (C (l.coeff 1) * X).comp (X + C (l.coeff 0 / l.coeff 1)) := by
  obtain ⟨hβ, hl'⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl
  conv_lhs => rw [hl']
  rw [mul_comp, C_comp, X_comp, mul_add, ← C_mul, mul_div_cancel₀ _ hβ]

/-- **Descent of a translation.** If `A ∈ F[x]` and `A^φ = Λ ∘ (x + β)ⁿ` with `Λ` linear,
`n ≥ 2` and `n ≠ 0` in `F`, then `β` lies in the image of `φ`: it is the ratio of the
coefficients of `xⁿ⁻¹` and `n xⁿ` in `A`. -/
theorem exists_eq_of_map_eq_comp_X_add_C_pow (φ : F →+* L) {A : F[X]} {n : ℕ} (hn : 2 ≤ n)
    (hnF : (n : F) ≠ 0) {Λ : L[X]} (hΛ : Λ.natDegree = 1) {β : L}
    (h : A.map φ = Λ.comp ((X + C β) ^ n)) : ∃ β' : F, φ β' = β := by
  obtain ⟨hu, hΛ'⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hΛ
  set u := Λ.coeff 1
  have hA : ∀ k, k ≠ 0 → φ (A.coeff k) = u * (β ^ (n - k) * n.choose k) := by
    intro k hk
    rw [← coeff_map, h, hΛ', add_comp, mul_comp, C_comp, X_comp, C_comp, coeff_add,
      coeff_C_mul, coeff_C_of_ne_zero hk, add_zero, coeff_X_add_C_pow]
  have h1 := hA n (by omega)
  have h2 := hA (n - 1) (by omega)
  rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_one] at h1
  rw [show n - (n - 1) = 1 by omega, pow_one,
    Nat.choose_symm_of_eq_add (show n = n - 1 + 1 by omega), Nat.choose_one_right] at h2
  have hnL : (n : L) ≠ 0 := by
    rwa [← map_natCast φ, _root_.map_ne_zero φ]
  refine ⟨A.coeff (n - 1) / (A.coeff n * n), ?_⟩
  rw [map_div₀, map_mul, map_natCast, h1, h2, mul_div_mul_left _ _ hu,
    mul_div_cancel_right₀ _ hnL]

/-- **Descent of the form `xʳ P(xⁿ)`.** If `T ∈ F[x]` and `T^φ = xʳ P(xⁿ)` with `P ∈ L[x]` and
`n ≥ 1`, then `T = xʳ S(xⁿ)` for some `S ∈ F[x]` with `S^φ = P`. -/
theorem exists_X_pow_mul_expand_of_map_eq (φ : F →+* L) {T : F[X]} {r n : ℕ} (hn : n ≠ 0)
    {P : L[X]} (h : T.map φ = X ^ r * expand L n P) :
    ∃ S : F[X], S.map φ = P ∧ T = X ^ r * expand F n S := by
  have hdvd : X ^ r ∣ T := by
    rw [X_pow_dvd_iff]
    intro d hd
    apply φ.injective
    rw [← coeff_map, h, coeff_X_pow_mul', ite_eq_right (by omega), map_zero]
  obtain ⟨U, rfl⟩ := hdvd
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X] at h
  have hU : U.map φ = expand L n P := mul_left_cancel₀ (pow_ne_zero r X_ne_zero) h
  have hS : (contract n U).map φ = P := by
    ext k
    rw [coeff_map, coeff_contract hn, ← coeff_map, hU, ← coeff_contract hn,
      contract_expand (p := n) hn]
  refine ⟨contract n U, hS, congrArg _ (map_injective φ φ.injective ?_)⟩
  rw [hU, map_expand, hS]

end Field

section Ring

variable {R : Type*} [CommRing R]

/-- **Scaling law of Dickson polynomials**: `Dₙ(c x, c² a) = cⁿ Dₙ(x, a)`. -/
theorem dickson_one_comp_C_mul_X (c a : R) (n : ℕ) :
    (dickson 1 (c ^ 2 * a) n).comp (C c * X) = C (c ^ n) * dickson 1 a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [dickson_zero]
    | 1 => simp
    | n + 2 =>
      rw [dickson_add_two, sub_comp, mul_comp, X_comp, mul_comp, C_comp, ih (n + 1) (by omega),
        ih n (by omega), dickson_add_two]
      simp only [map_pow, map_mul]
      ring

/-- In a ring in which `n = 0`, the derivative of `Dₙ(x, a)` vanishes: the coefficient
`(n - 2i) · n/(n-i) · C(n-i, i)` of the derivative is `n · C(n-i-1, i)`. -/
theorem derivative_dickson_one_eq_zero (a : R) {n : ℕ} (hn : (n : R) = 0) :
    derivative (dickson 1 a n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [dickson_zero]
  rw [dickson_one_eq_sum_range a hn0.ne', derivative_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [derivative_C_mul_X_pow]
  rcases le_or_gt (2 * i) n with hi | hi
  · have hi' : i < n := by omega
    have key : (n - 2 * i) * dicksonCoeff n i = n * (n - i - 1).choose i := by
      have h1 := sub_mul_dicksonCoeff (n := n) (i := i) hi
      have h2 := Nat.choose_mul_succ_eq (n - i - 1) i
      rw [show n - i - 1 + 1 = n - i by omega, show n - i - i = n - 2 * i by omega] at h2
      refine Nat.eq_of_mul_eq_mul_left (show 0 < n - i by omega) ?_
      calc (n - i) * ((n - 2 * i) * dicksonCoeff n i)
          = (n - 2 * i) * ((n - i) * dicksonCoeff n i) := by ring
        _ = (n - 2 * i) * (n * (n - i).choose i) := by rw [h1]
        _ = n * ((n - i).choose i * (n - 2 * i)) := by ring
        _ = (n - i) * (n * (n - i - 1).choose i) := by rw [← h2]; ring
    have : ((dicksonCoeff n i : R) * (-a) ^ i * ((n - 2 * i : ℕ) : R)) = 0 := by
      rw [mul_comm, ← mul_assoc, ← Nat.cast_mul, key, Nat.cast_mul, hn, zero_mul, zero_mul]
    rw [this, C_0, zero_mul]
  · rw [dicksonCoeff_eq_zero hi, Nat.cast_zero, zero_mul, zero_mul, C_0, zero_mul]

end Ring

end Polynomial

end POLY
