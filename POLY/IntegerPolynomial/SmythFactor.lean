/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.IntegerPolynomial.SmythCore
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Blaschke factorisation of `P(0) P / P*`

Let `P ∈ ℤ[X]` be monic with `P(0) = ±1` and without roots on the unit circle, and let
`P* = Xⁿ P(1/X)` be its reciprocal. The power series `R = P(0) P / P*` has integer coefficients,
and over `ℂ` it factors as `R = f / g` with

`f = κ_f ∏_{|α| < 1} (X - α) / (1 - ᾱ X)`,  `g = κ_g ∏_{|α| > 1} (1 - ᾱ X) / (X - α)`,

where `α` runs over the roots of `P` and the unimodular constants `κ_f`, `κ_g` are chosen so that
`f(0) = g(0) = M(P)⁻¹`. Both `f` and `g` are Schur contractions. This is the analytic input of
Smyth's theorem.

## Main definitions

* `POLY.Polynomial.smythRatio`: the integer power series `P(0) P / P*`.
* `POLY.Polynomial.blaschkeIn`, `POLY.Polynomial.blaschkeOut`: the two Blaschke products.

## Main results

* `POLY.Polynomial.exists_isSchur_factors`: the factorisation `f = R g`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, §6.1, Lemma 4, p. 393.
* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, proof of Theorem 2.2,
  pp. 16–17.
-/

public section

open Polynomial

open scoped PowerSeries

namespace POLY

namespace Polynomial

/-- The power series `P(0) P / P*` with integer coefficients (meaningful when the constant term
of `P* = reverse P`, the leading coefficient of `P`, is `1`). -/
noncomputable def smythRatio (P : ℤ[X]) : ℤ⟦X⟧ :=
  PowerSeries.C (P.coeff 0) * (P : ℤ⟦X⟧) * PowerSeries.invOfUnit (P.reverse : ℤ⟦X⟧) 1

/-- `R P* = P(0) P` for monic `P`. -/
theorem smythRatio_mul_reverse {P : ℤ[X]} (hm : P.Monic) :
    smythRatio P * (P.reverse : ℤ⟦X⟧) = PowerSeries.C (P.coeff 0) * (P : ℤ⟦X⟧) := by
  have h : (P.reverse : ℤ⟦X⟧) * PowerSeries.invOfUnit (P.reverse : ℤ⟦X⟧) 1 = 1 := by
    refine PowerSeries.mul_invOfUnit _ _ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_reverse, hm.leadingCoeff, Units.val_one]
  rw [smythRatio, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), h, mul_one]

/-- The constant term of `P(0) P / P*` is `1` when `P` is monic with `P(0) = ±1`. -/
theorem coeff_zero_smythRatio {P : ℤ[X]} (hm : P.Monic) (h0 : P.coeff 0 ^ 2 = 1) :
    PowerSeries.coeff 0 (smythRatio P) = 1 := by
  have := congrArg PowerSeries.constantCoeff (smythRatio_mul_reverse hm)
  have h1 : PowerSeries.constantCoeff (P.reverse : ℤ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_reverse, hm.leadingCoeff]
  have h2 : PowerSeries.constantCoeff (P : ℤ⟦X⟧) = P.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  rw [map_mul, map_mul, h1, h2, PowerSeries.constantCoeff_C, mul_one] at this
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, this, ← sq, h0]

/-- `X - a` reverses to `1 - a X`. -/
theorem reverse_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (X - C a : R[X]).reverse = 1 - C a * X := by
  have hX : (X : R[X]).reverse = 1 := by
    rw [← one_mul X, reverse_mul_X, ← C_1, reverse_C]
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg, neg_mul,
    ← sub_eq_add_neg]

/-- The reverse of a product of linear factors. -/
theorem reverse_multiset_prod_X_sub_C {R : Type*} [CommRing R] [IsDomain R] (s : Multiset R) :
    (s.map fun a ↦ X - C a).prod.reverse = (s.map fun a ↦ 1 - C a * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : R)
  | cons a s ih => simp [reverse_mul_of_domain, ih, reverse_X_sub_C]

/-- Reversal commutes with an injective coefficient map. -/
theorem reverse_map_of_injective {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hf, reflect_map]

/-- The coercion of polynomials to power series commutes with coefficient maps. -/
theorem map_coe {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : R[X]) :
    PowerSeries.map f (p : R⟦X⟧) = ((p.map f : S[X]) : S⟦X⟧) := by
  ext n
  simp [PowerSeries.coeff_map, Polynomial.coeff_coe]

/-- The inner Blaschke product `∏_{α ∈ s} (X - α) / (1 - ᾱ X)`. -/
noncomputable def blaschkeIn (s : Multiset ℂ) : ℂ⟦X⟧ :=
  (s.map fun α ↦ (PowerSeries.X - PowerSeries.C α) *
    (1 - PowerSeries.C ((starRingEnd ℂ) α) * PowerSeries.X)⁻¹).prod

/-- The outer Blaschke product `∏_{α ∈ s} (1 - ᾱ X) / (X - α)`. -/
noncomputable def blaschkeOut (s : Multiset ℂ) : ℂ⟦X⟧ :=
  (s.map fun α ↦ (1 - PowerSeries.C ((starRingEnd ℂ) α) * PowerSeries.X) *
    (PowerSeries.X - PowerSeries.C α)⁻¹).prod

/-- An inner Blaschke product with all zeros in the open unit disc is a Schur contraction. -/
theorem isSchur_blaschkeIn {s : Multiset ℂ} (hs : ∀ α ∈ s, ‖α‖ < 1) :
    POLY.PowerSeries.IsSchur (blaschkeIn s) :=
  POLY.PowerSeries.isSchur_multiset_prod <| Multiset.forall_mem_map_iff.mpr fun α hα ↦
    POLY.PowerSeries.isSchur_blaschke (hs α hα)

/-- An outer Blaschke product with all poles outside the closed unit disc is a Schur
contraction. -/
theorem isSchur_blaschkeOut {s : Multiset ℂ} (hs : ∀ α ∈ s, 1 < ‖α‖) :
    POLY.PowerSeries.IsSchur (blaschkeOut s) :=
  POLY.PowerSeries.isSchur_multiset_prod <| Multiset.forall_mem_map_iff.mpr fun α hα ↦
    POLY.PowerSeries.isSchur_blaschke_inv (hs α hα)

/-- `B_in(s) ∏ (1 - ᾱ X) = ∏ (X - α)`. -/
theorem blaschkeIn_mul (s : Multiset ℂ) :
    blaschkeIn s * (s.map fun α ↦ 1 - PowerSeries.C ((starRingEnd ℂ) α) * PowerSeries.X).prod =
      (s.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod := by
  rw [blaschkeIn, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun α _ ↦ ?_)
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

/-- `B_out(s) ∏ (X - α) = ∏ (1 - ᾱ X)` when `0 ∉ s`. -/
theorem blaschkeOut_mul {s : Multiset ℂ} (hs : ∀ α ∈ s, α ≠ 0) :
    blaschkeOut s * (s.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod =
      (s.map fun α ↦ 1 - PowerSeries.C ((starRingEnd ℂ) α) * PowerSeries.X).prod := by
  rw [blaschkeOut, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun α hα ↦ ?_)
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simpa using hs α hα), mul_one]

/-- The constant term of an inner Blaschke product. -/
theorem constantCoeff_blaschkeIn (s : Multiset ℂ) :
    PowerSeries.constantCoeff (blaschkeIn s) = (s.map fun α ↦ -α).prod := by
  simp [blaschkeIn, map_multiset_prod, PowerSeries.constantCoeff_inv]

/-- The constant term of an outer Blaschke product. -/
theorem constantCoeff_blaschkeOut (s : Multiset ℂ) :
    PowerSeries.constantCoeff (blaschkeOut s) = (s.map fun α ↦ (-α)⁻¹).prod := by
  simp [blaschkeOut, map_multiset_prod, PowerSeries.constantCoeff_inv]

/-- The complex roots of an integer polynomial are closed under conjugation. -/
theorem map_conj_roots (P : ℤ[X]) :
    (P.map (Int.castRingHom ℂ)).roots.map (starRingEnd ℂ) = (P.map (Int.castRingHom ℂ)).roots := by
  rw [roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
    IsAlgClosed.card_roots_eq_natDegree, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

/-- A conjugation-invariant multiset stays so after filtering by a condition on the norm. -/
theorem map_conj_filter_norm {s : Multiset ℂ} (hs : s.map (starRingEnd ℂ) = s) (p : ℝ → Prop)
    [DecidablePred p] :
    (s.filter fun α ↦ p ‖α‖).map (starRingEnd ℂ) = s.filter fun α ↦ p ‖α‖ := by
  conv_rhs => rw [← hs]
  rw [Multiset.filter_map]
  congr 2
  ext α
  simp

/-- Products over a conjugation-invariant multiset are unchanged by conjugating the variable. -/
theorem prod_map_conj {M : Type*} [CommMonoid M] {s : Multiset ℂ}
    (hs : s.map (starRingEnd ℂ) = s) (g : ℂ → M) :
    (s.map fun α ↦ g ((starRingEnd ℂ) α)).prod = (s.map g).prod := by
  conv_rhs => rw [← hs, Multiset.map_map]
  rfl

/-- The coercion of a product of linear factors to power series. -/
theorem coe_multiset_prod_X_sub_C (s : Multiset ℂ) :
    (((s.map fun a ↦ X - C a).prod : ℂ[X]) : ℂ⟦X⟧) =
      (s.map fun a ↦ PowerSeries.X - PowerSeries.C a).prod := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ ↦ ?_)
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- The coercion of a product of reversed linear factors to power series. -/
theorem coe_multiset_prod_one_sub_C_mul_X (s : Multiset ℂ) :
    (((s.map fun a ↦ 1 - C a * X).prod : ℂ[X]) : ℂ⟦X⟧) =
      (s.map fun a ↦ 1 - PowerSeries.C a * PowerSeries.X).prod := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ ↦ ?_)
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- For monic `P ∈ ℤ[X]`, the product of the negated complex roots is `P(0)`. -/
theorem prod_neg_roots_eq_coeff_zero {P : ℤ[X]} (hm : P.Monic) :
    ((P.map (Int.castRingHom ℂ)).roots.map fun α ↦ -α).prod = (P.coeff 0 : ℂ) := by
  have := congrArg (eval 0) (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hm.map
    (Int.castRingHom ℂ)) IsAlgClosed.card_roots_eq_natDegree)
  rw [eval_multiset_prod, Multiset.map_map, ← coeff_zero_eq_eval_zero, coeff_map] at this
  simpa [Function.comp_def] using this

/-- The complex roots of an integer polynomial with nonzero constant term are nonzero. -/
theorem ne_zero_of_mem_roots_map {P : ℤ[X]} (h0 : P.coeff 0 ≠ 0) {α : ℂ}
    (hα : α ∈ (P.map (Int.castRingHom ℂ)).roots) : α ≠ 0 := by
  rintro rfl
  have h := (mem_roots (_root_.Polynomial.ne_zero_of_mem_roots hα)).mp hα
  rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, eq_intCast, Int.cast_eq_zero] at h
  exact h0 h

/-- For monic `P ∈ ℤ[X]` without roots on the unit circle, `M(P)` is the product of the absolute
values of the roots outside the unit disc. -/
theorem mahlerMeasure_eq_prod_norm_filter {P : ℤ[X]} (hm : P.Monic)
    (hU : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ≠ 1) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure =
      (((P.map (Int.castRingHom ℂ)).roots.filter fun α ↦ ¬ ‖α‖ < 1).map fun α ↦ ‖α‖).prod := by
  classical
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hm.map _).leadingCoeff, norm_one, one_mul]
  conv_lhs => rw [← Multiset.filter_add_not (fun α ↦ ‖α‖ < 1) (P.map _).roots]
  rw [Multiset.map_add, Multiset.prod_add,
    Multiset.map_congr rfl fun α hα ↦ max_eq_left (Multiset.mem_filter.mp hα).2.le,
    Multiset.map_congr rfl fun α hα ↦ max_eq_right (lt_of_le_of_ne
      (not_lt.mp (Multiset.mem_filter.mp hα).2) (hU α (Multiset.mem_filter.mp hα).1).symm).le]
  simp

/-- The identity `f = R g` behind `exists_isSchur_factors`: if the roots of monic `P` split into
conjugation-invariant parts `SA` and `SB` (the latter without `0`) and `κ_f = κ_g P(0)`, then
`κ_f B_in(SA) = R κ_g B_out(SB)` for `R = P(0) P / P*`. -/
theorem C_mul_blaschkeIn_eq {P : ℤ[X]} (hm : P.Monic) {SA SB : Multiset ℂ}
    (hsplit : SA + SB = (P.map (Int.castRingHom ℂ)).roots)
    (hSAc : SA.map (starRingEnd ℂ) = SA) (hSBc : SB.map (starRingEnd ℂ) = SB)
    (hSB0 : ∀ α ∈ SB, α ≠ 0) {κf κg : ℂ} (hκ : κf = κg * P.coeff 0) :
    PowerSeries.C κf * blaschkeIn SA =
      PowerSeries.map (Int.castRingHom ℂ) (smythRatio P) * (PowerSeries.C κg * blaschkeOut SB) := by
  set Pc := P.map (Int.castRingHom ℂ)
  have hPc : (Pc.roots.map fun a ↦ X - C a).prod = Pc :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hm.map _)
      IsAlgClosed.card_roots_eq_natDegree
  set NA := (SA.map fun a ↦ PowerSeries.X - PowerSeries.C a).prod
  set NB := (SB.map fun a ↦ PowerSeries.X - PowerSeries.C a).prod with hNB
  set DA := (SA.map fun a ↦ 1 - PowerSeries.C ((starRingEnd ℂ) a) * PowerSeries.X).prod with hDA
  set DB := (SB.map fun a ↦ 1 - PowerSeries.C ((starRingEnd ℂ) a) * PowerSeries.X).prod with hDB
  have hPser : (Pc : ℂ⟦X⟧) = NA * NB := by
    rw [← hPc, coe_multiset_prod_X_sub_C, ← hsplit, Multiset.map_add, Multiset.prod_add]
  have hRev : (Pc.reverse : ℂ⟦X⟧) = DA * DB := by
    rw [← hPc, reverse_multiset_prod_X_sub_C, coe_multiset_prod_one_sub_C_mul_X, ← hsplit,
      Multiset.map_add, Multiset.prod_add, hDA, hDB,
      prod_map_conj hSAc fun a ↦ 1 - PowerSeries.C a * PowerSeries.X,
      prod_map_conj hSBc fun a ↦ 1 - PowerSeries.C a * PowerSeries.X]
  have hRmul : PowerSeries.map (Int.castRingHom ℂ) (smythRatio P) * (Pc.reverse : ℂ⟦X⟧) =
      PowerSeries.C (P.coeff 0 : ℂ) * (Pc : ℂ⟦X⟧) := by
    have := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (smythRatio_mul_reverse hm)
    simp only [map_mul, map_coe, eq_intCast, map_intCast,
      ← reverse_map_of_injective (RingHom.injective_int (Int.castRingHom ℂ))] at this
    rw [map_intCast]
    exact this
  have hne : DA * NB ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp only [hDA, hNB, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def,
      map_sub, map_one, PowerSeries.constantCoeff_X, mul_zero, sub_zero,
      PowerSeries.constantCoeff_C, zero_sub, Multiset.map_const', Multiset.prod_replicate,
      one_pow, one_mul, map_zero] at this
    exact Multiset.prod_ne_zero (by simpa using fun h ↦ hSB0 0 h rfl) this
  have hOut : blaschkeOut SB * NB = DB := blaschkeOut_mul hSB0
  refine mul_right_cancel₀ hne ?_
  calc PowerSeries.C κf * blaschkeIn SA * (DA * NB)
      = PowerSeries.C κf * (blaschkeIn SA * DA) * NB := by ring
    _ = PowerSeries.C κg * (PowerSeries.C (P.coeff 0 : ℂ) * (Pc : ℂ⟦X⟧)) := by
        rw [blaschkeIn_mul, hPser, hκ, map_mul]; ring
    _ = PowerSeries.C κg *
        (PowerSeries.map (Int.castRingHom ℂ) (smythRatio P) * (DA * DB)) := by
        rw [← hRmul, hRev]
    _ = PowerSeries.map (Int.castRingHom ℂ) (smythRatio P) *
        (PowerSeries.C κg * blaschkeOut SB) * (DA * NB) := by
        rw [← hOut]; ring

/-- **Blaschke factorisation of `P(0) P / P*`.** Let `P ∈ ℤ[X]` be monic with `P(0)² = 1` and no
complex root of absolute value `1`. Then there are complex Schur contractions `f`, `g` with
`f(0) = g(0) = M(P)⁻¹` and `f = R g`, where `R = P(0) P / P*`. (Schinzel, Lemma 4, p. 393.) -/
theorem exists_isSchur_factors {P : ℤ[X]} (hm : P.Monic) (h0 : P.coeff 0 ^ 2 = 1)
    (hU : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ≠ 1) :
    ∃ f g : ℂ⟦X⟧, POLY.PowerSeries.IsSchur f ∧ POLY.PowerSeries.IsSchur g ∧
      PowerSeries.constantCoeff f = (((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ : ℝ) ∧
      PowerSeries.constantCoeff g = (((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ : ℝ) ∧
      f = PowerSeries.map (Int.castRingHom ℂ) (smythRatio P) * g := by
  classical
  set S := (P.map (Int.castRingHom ℂ)).roots with hS_def
  have hP0 : (P.coeff 0 : ℂ) ^ 2 = 1 := by exact_mod_cast h0
  have hS0 : ∀ α ∈ S, α ≠ 0 := fun α ↦ ne_zero_of_mem_roots_map (by rintro h; simp [h] at h0)
  have hconj : S.map (starRingEnd ℂ) = S := map_conj_roots P
  set SA := S.filter fun α ↦ ‖α‖ < 1 with hSA_def
  set SB := S.filter fun α ↦ ¬ ‖α‖ < 1 with hSB_def
  have hsplit : SA + SB = S := Multiset.filter_add_not _ _
  have hSA : ∀ α ∈ SA, ‖α‖ < 1 := fun α hα ↦ (Multiset.mem_filter.mp hα).2
  have hSB : ∀ α ∈ SB, 1 < ‖α‖ := fun α hα ↦ by
    obtain ⟨hαS, hα1⟩ := Multiset.mem_filter.mp hα
    exact lt_of_le_of_ne (not_lt.mp hα1) (hU α hαS).symm
  set A : ℂ := (SA.map fun α ↦ -α).prod with hA
  set B : ℂ := (SB.map fun α ↦ -α).prod with hB
  have hAB : A * B = P.coeff 0 := by
    rw [hA, hB, ← Multiset.prod_add, ← Multiset.map_add, hsplit, prod_neg_roots_eq_coeff_zero hm]
  have hSA0 : ∀ α ∈ SA, α ≠ 0 := fun α hα ↦ hS0 α (Multiset.mem_of_mem_filter hα)
  have hSB0 : ∀ α ∈ SB, α ≠ 0 := fun α hα ↦ hS0 α (Multiset.mem_of_mem_filter hα)
  have hA0 : A ≠ 0 := Multiset.prod_ne_zero (by simpa using fun h ↦ hSA0 0 h rfl)
  have hB0 : B ≠ 0 := Multiset.prod_ne_zero (by simpa using fun h ↦ hSB0 0 h rfl)
  have hnAB : ‖A‖ * ‖B‖ = 1 := by
    have : ‖(P.coeff 0 : ℂ)‖ ^ 2 = 1 := by rw [← norm_pow, hP0, norm_one]
    rw [← norm_mul, hAB]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = ‖B‖ := by
    rw [mahlerMeasure_eq_prod_norm_filter hm hU, hB, Multiset.norm_prod, Multiset.map_map]
    simp [hSB_def, hS_def]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖A‖ := ⟨_, rfl⟩
  have hcM : c = (P.map (Int.castRingHom ℂ)).mahlerMeasure⁻¹ := by
    rw [hM, hc]
    exact eq_inv_of_mul_eq_one_left hnAB
  have hκf1 : ‖(c : ℂ) / A‖ = 1 := by
    rw [norm_div, Complex.norm_real, hc, norm_norm, div_self (norm_ne_zero_iff.mpr hA0)]
  have hκg1 : ‖(c : ℂ) * B‖ = 1 := by
    rw [norm_mul, Complex.norm_real, hc, norm_norm, hnAB]
  refine ⟨PowerSeries.C ((c : ℂ) / A) * blaschkeIn SA, PowerSeries.C ((c : ℂ) * B) *
    blaschkeOut SB, (POLY.PowerSeries.isSchur_C hκf1.le).mul (isSchur_blaschkeIn hSA),
    (POLY.PowerSeries.isSchur_C hκg1.le).mul (isSchur_blaschkeOut hSB), ?_, ?_,
    C_mul_blaschkeIn_eq hm hsplit (map_conj_filter_norm hconj (· < 1))
      (map_conj_filter_norm hconj (¬ · < 1)) hSB0 ?_⟩
  · rw [map_mul, PowerSeries.constantCoeff_C, constantCoeff_blaschkeIn, ← hA,
      div_mul_cancel₀ _ hA0, ← hcM]
  · rw [map_mul, PowerSeries.constantCoeff_C, constantCoeff_blaschkeOut, Multiset.prod_map_inv,
      ← hB, mul_inv_cancel_right₀ hB0, ← hcM]
  · have hAB2 : A * B * (A * B) = 1 := by rw [hAB, ← sq, hP0]
    rw [← hAB, div_eq_iff hA0]
    linear_combination (-(c : ℂ)) * hAB2

end Polynomial

end POLY
