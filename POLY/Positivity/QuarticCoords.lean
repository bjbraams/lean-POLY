/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import POLY.Positivity.QuadricNet

/-!
# Coordinates on ternary forms and the sum of squares map

Real ternary forms of degree `d` are identified with their coefficient vectors, indexed by the
exponent vectors `v : Fin 3 → ℕ` with `v₀ + v₁ + v₂ = d`. This gives the finite-dimensional
normed spaces in which the analytic part of the proof of Hilbert's theorem on ternary quartics
takes place. The sum of squares map `(g₀, g₁, g₂) ↦ g₀² + g₁² + g₂²` from triples of quadratic
forms to quartic forms is a quadratic polynomial map; it is strictly differentiable, its range is
closed (the map is proper), and its derivative `(hᵢ) ↦ 2 ∑ gᵢ hᵢ` is onto whenever the `gᵢ`
have no common zero in `ℂ³ ∖ {0}` (`POLY.MvPolynomial.exists_eq_sum_mul_of_forall_eval_eq_zero`).

## Main results

* `POLY.MvPolynomial.formPoly`, `POLY.MvPolynomial.formCoord`: forms and coefficient vectors.
* `POLY.MvPolynomial.sumSqMap`: the sum of three squares map.
* `POLY.MvPolynomial.isClosed_range_sumSqMap`: its range is closed.
* `POLY.MvPolynomial.range_sumSqMap_mem_nhds`: its range is a neighbourhood of the image of a
  triple without common complex zero.
-/

public section

open MvPolynomial Finsupp

namespace POLY

namespace MvPolynomial

/-- The exponent vectors of the ternary monomials of degree `d`. -/
abbrev FormIdx (d : ℕ) := ↥(Finset.Nat.antidiagonalTuple 3 d)

/-- There are six ternary quadratic monomials. -/
theorem card_formIdx_two : Fintype.card (FormIdx 2) = 6 := by
  rw [Fintype.card_coe]; rfl

/-- There are fifteen ternary quartic monomials. -/
theorem card_formIdx_four : Fintype.card (FormIdx 4) = 15 := by
  rw [Fintype.card_coe]; decide

/-- The monomial exponent of an index. -/
@[expose] noncomputable def FormIdx.exp {d : ℕ} (v : FormIdx d) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm v.1

/-- Distinct indices give distinct monomial exponents. -/
theorem FormIdx.exp_injective {d : ℕ} : Function.Injective (FormIdx.exp (d := d)) :=
  fun _ _ h => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

/-- The monomial of an index of `FormIdx d` has degree `d`. -/
theorem FormIdx.degree_exp {d : ℕ} (v : FormIdx d) : (FormIdx.exp v).degree = d := by
  rw [Finsupp.degree_eq_sum, FormIdx.exp]
  simpa using Finset.Nat.mem_antidiagonalTuple.1 v.2

/-- The ternary form of degree `d` with coefficient vector `c`. -/
@[expose] noncomputable def formPoly (d : ℕ) : (FormIdx d → ℝ) →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun c := ∑ v, monomial (FormIdx.exp v) (c v)
  map_add' c c' := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_monomial]

/-- The coefficient vector of the degree `d` part of a ternary polynomial. -/
@[expose] noncomputable def formCoord (d : ℕ) : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] (FormIdx d → ℝ) where
  toFun p v := p.coeff (FormIdx.exp v)
  map_add' p q := by ext; simp
  map_smul' a p := by ext; simp

/-- The form with a given coefficient vector, as a sum of monomials. -/
theorem formPoly_apply {d : ℕ} (c : FormIdx d → ℝ) :
    formPoly d c = ∑ v, monomial (FormIdx.exp v) (c v) := rfl

/-- The coordinates of a polynomial are its coefficients. -/
theorem formCoord_apply {d : ℕ} (p : MvPolynomial (Fin 3) ℝ) (v : FormIdx d) :
    formCoord d p v = p.coeff (FormIdx.exp v) := rfl

/-- The coefficients of `formPoly d c` are the entries of `c`. -/
theorem coeff_formPoly {d : ℕ} (c : FormIdx d → ℝ) (v : FormIdx d) :
    (formPoly d c).coeff (FormIdx.exp v) = c v := by
  rw [formPoly_apply, coeff_sum, Finset.sum_eq_single v (fun w _ hw => by
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (FormIdx.exp_injective h) hw) (by simp)]
  simp

/-- `formCoord d` is a left inverse of `formPoly d`. -/
theorem formCoord_formPoly {d : ℕ} (c : FormIdx d → ℝ) : formCoord d (formPoly d c) = c :=
  funext fun v => by rw [formCoord_apply, coeff_formPoly]

/-- The polynomial with coefficient vector `c` is a form of degree `d`. -/
theorem isHomogeneous_formPoly {d : ℕ} (c : FormIdx d → ℝ) : (formPoly d c).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun v _ => by
    simpa [FormIdx.degree_exp] using isHomogeneous_monomial (R := ℝ) (c v) (FormIdx.degree_exp v)

/-- A form of degree `d` is recovered from its coefficient vector. -/
theorem formPoly_formCoord {d : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous d) :
    formPoly d (formCoord d p) = p := by
  ext m
  by_cases hm : m.degree = d
  · have hv : Finsupp.equivFunOnFinite m ∈ Finset.Nat.antidiagonalTuple 3 d := by
      rw [Finset.Nat.mem_antidiagonalTuple, ← hm, Finsupp.degree_eq_sum]
      simp
    have : m = FormIdx.exp (⟨_, hv⟩ : FormIdx d) := by simp [FormIdx.exp]
    rw [this, coeff_formPoly, formCoord_apply]
  · rw [hp.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm)]
    exact (isHomogeneous_formPoly _).coeff_eq_zero (by
      simpa [Finsupp.degree_eq_weight_one] using hm)

section RealPart

variable {σ : Type*}

/-- The real part of a complex polynomial, taken coefficientwise. -/
noncomputable def rePoly (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, monomial m (p.coeff m).re

/-- The coefficients of `rePoly p` are the real parts of those of `p`. -/
theorem coeff_rePoly (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (rePoly p).coeff m = (p.coeff m).re := by
  classical
  rw [rePoly, coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m (fun n _ hn => by rw [coeff_monomial, ite_eq_right_iff]; tauto)
      (by tauto)]
    simp
  · rw [Finset.sum_eq_zero fun n hn => by
      rw [coeff_monomial, ite_eq_right_iff]
      exact fun h => absurd (h ▸ hn) hm]
    simp [MvPolynomial.notMem_support_iff.1 hm]

/-- The real part of a finite sum of complex polynomials. -/
theorem rePoly_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℂ) :
    rePoly (∑ i ∈ s, p i) = ∑ i ∈ s, rePoly (p i) := by
  ext m; simp [coeff_rePoly]

/-- The real part of a real polynomial viewed over `ℂ` is the polynomial itself. -/
theorem rePoly_map_ofReal (p : MvPolynomial σ ℝ) : rePoly (map Complex.ofRealHom p) = p := by
  ext m; simp [coeff_rePoly, coeff_map]

/-- The real part is linear over real polynomials. -/
theorem rePoly_map_ofReal_mul (g : MvPolynomial σ ℝ) (h : MvPolynomial σ ℂ) :
    rePoly (map Complex.ofRealHom g * h) = g * rePoly h := by
  classical
  ext m
  simp [coeff_rePoly, coeff_mul, coeff_map]

/-- The real part of a homogeneous complex polynomial is homogeneous. -/
theorem isHomogeneous_rePoly {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) :
    (rePoly p).IsHomogeneous n := fun m hm => hp fun h => hm (by rw [coeff_rePoly, h]; rfl)

end RealPart

/-- Multiplication of quadratic forms, as a bilinear map to quartic forms. -/
@[expose] noncomputable def mulForm : (FormIdx 2 → ℝ) →ₗ[ℝ] (FormIdx 2 → ℝ) →ₗ[ℝ] (FormIdx 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => formCoord 4 (formPoly 2 a * formPoly 2 b))
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)

/-- Multiplication of quadratic forms, as a continuous bilinear map. -/
@[expose] noncomputable def mulFormCLM :
    (FormIdx 2 → ℝ) →L[ℝ] (FormIdx 2 → ℝ) →L[ℝ] (FormIdx 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((↑(LinearMap.toContinuousLinearMap : ((FormIdx 2 → ℝ) →ₗ[ℝ] (FormIdx 4 → ℝ)) ≃ₗ[ℝ]
      ((FormIdx 2 → ℝ) →L[ℝ] (FormIdx 4 → ℝ))) : _ →ₗ[ℝ] _) ∘ₗ mulForm)

/-- `mulFormCLM a b` is the coefficient vector of the product of the forms. -/
theorem mulFormCLM_apply (a b : FormIdx 2 → ℝ) :
    mulFormCLM a b = formCoord 4 (formPoly 2 a * formPoly 2 b) := rfl

/-- The sum of three squares map `(g₀, g₁, g₂) ↦ g₀² + g₁² + g₂²` on coefficient vectors. -/
@[expose] noncomputable def sumSqMap (g : Fin 3 → FormIdx 2 → ℝ) : FormIdx 4 → ℝ :=
  ∑ i, mulFormCLM (g i) (g i)

/-- The quartic `sumSqMap g` is `∑ gᵢ²`. -/
theorem formPoly_sumSqMap (g : Fin 3 → FormIdx 2 → ℝ) :
    formPoly 4 (sumSqMap g) = ∑ i, formPoly 2 (g i) ^ 2 := by
  simp only [sumSqMap, mulFormCLM_apply, ← map_sum, sq]
  exact formPoly_formCoord (IsHomogeneous.sum _ _ _ fun i _ =>
    (isHomogeneous_formPoly _).mul (isHomogeneous_formPoly _))

/-- The derivative `(hᵢ) ↦ ∑ (gᵢ hᵢ + hᵢ gᵢ)` of the sum of squares map at `g`. -/
@[expose] noncomputable def sumSqDeriv (g : Fin 3 → FormIdx 2 → ℝ) :
    (Fin 3 → FormIdx 2 → ℝ) →L[ℝ] (FormIdx 4 → ℝ) :=
  ∑ i, (mulFormCLM.precompR (Fin 3 → FormIdx 2 → ℝ) (g i) (ContinuousLinearMap.proj i) +
    mulFormCLM.precompL (Fin 3 → FormIdx 2 → ℝ) (ContinuousLinearMap.proj i) (g i))

/-- The value of the derivative of the sum of squares map. -/
theorem sumSqDeriv_apply (g h : Fin 3 → FormIdx 2 → ℝ) :
    sumSqDeriv g h = ∑ i, (mulFormCLM (g i) (h i) + mulFormCLM (h i) (g i)) := by
  simp [sumSqDeriv]

/-- The sum of squares map is strictly differentiable. -/
theorem hasStrictFDerivAt_sumSqMap (g : Fin 3 → FormIdx 2 → ℝ) :
    HasStrictFDerivAt sumSqMap (sumSqDeriv g) g := by
  have : sumSqMap = fun g => ∑ i ∈ Finset.univ, mulFormCLM (g i) (g i) := rfl
  rw [this]
  exact HasStrictFDerivAt.fun_sum fun i _ => mulFormCLM.hasStrictFDerivAt_of_bilinear
    (hasStrictFDerivAt_apply i g) (hasStrictFDerivAt_apply i g)

/-- The sum of squares map is continuous. -/
theorem continuous_sumSqMap : Continuous sumSqMap :=
  continuous_iff_continuousAt.2 fun g => (hasStrictFDerivAt_sumSqMap g).continuousAt

/-- **Openness of the sum of squares map.** If the quadratic forms `gᵢ` have no common zero in
`ℂ³ ∖ {0}`, the range of the sum of squares map is a neighbourhood of `∑ gᵢ²`. -/
theorem range_sumSqMap_mem_nhds {g : Fin 3 → FormIdx 2 → ℝ}
    (hg : ∀ z : Fin 3 → ℂ, (∀ i, eval z (map Complex.ofRealHom (formPoly 2 (g i))) = 0) →
      z = 0) :
    Set.range sumSqMap ∈ nhds (sumSqMap g) := by
  have hsurj : LinearMap.range (sumSqDeriv g :
      (Fin 3 → FormIdx 2 → ℝ) →ₗ[ℝ] (FormIdx 4 → ℝ)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨c, hc, hFc⟩ := exists_eq_sum_mul_of_forall_eval_eq_zero
      (g := fun i => map Complex.ofRealHom (formPoly 2 (g i)))
      (fun i => (isHomogeneous_formPoly _).map _) hg ((isHomogeneous_formPoly y).map
        Complex.ofRealHom)
    have hF : formPoly 4 y = ∑ i, formPoly 2 (g i) * rePoly (c i) := by
      rw [← rePoly_map_ofReal (formPoly 4 y), hFc, rePoly_sum]
      simp only [rePoly_map_ofReal_mul]
    refine ⟨fun i => (1 / 2 : ℝ) • formCoord 2 (rePoly (c i)), ?_⟩
    have hc' (i : Fin 3) : formPoly 2 (formCoord 2 (rePoly (c i))) = rePoly (c i) :=
      formPoly_formCoord (isHomogeneous_rePoly (hc i))
    rw [← formCoord_formPoly y, hF, map_sum, ContinuousLinearMap.coe_coe, sumSqDeriv_apply]
    simp only [map_smul, _root_.smul_apply, mulFormCLM_apply, hc']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (rePoly (c i)), ← smul_add, ← two_smul ℝ, smul_smul]
    norm_num
  rw [← (hasStrictFDerivAt_sumSqMap g).map_nhds_eq_of_surj hsurj, ← Set.image_univ]
  exact Filter.image_mem_map Filter.univ_mem

section Proper

/-- Six points of `ℝ³` on which a ternary quadratic form is determined by its values. -/
private def quadPt : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- The values of a quadratic form at the six points `quadPt`. -/
private noncomputable def quadEval : (FormIdx 2 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun g k := eval (quadPt k) (formPoly 2 g)
  map_add' g g' := by ext; simp
  map_smul' a g := by ext; simp

private theorem quadEval_injective : Function.Injective quadEval := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have hq := eq_sum_quadCoeff (isHomogeneous_formPoly (d := 2) g)
  have hv (k : Fin 6) : eval (quadPt k) (formPoly 2 g) = 0 := congrFun hg k
  set q := quadCoeff (formPoly 2 g)
  have h01 : q 0 1 = q 1 0 := quadCoeff_comm _ 0 1
  have h02 : q 0 2 = q 2 0 := quadCoeff_comm _ 0 2
  have h12 : q 1 2 = q 2 1 := quadCoeff_comm _ 1 2
  have e (k : Fin 6) := hv k
  simp only [hq, Fin.sum_univ_three, quadPt] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  simp only [Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, eval_C, eval_X, mul_one,
    Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val, zero_add] at e0 e1 e2 e3 e4 e5
  have hz : formPoly 2 g = 0 := by
    rw [hq]
    simp only [Fin.sum_univ_three]
    have a01 : q 0 1 = 0 := by linarith
    have a02 : q 0 2 = 0 := by linarith
    have a12 : q 1 2 = 0 := by linarith
    simp [e0, e1, e2, a01, a02, a12, ← h01, ← h02, ← h12]
  rw [← formCoord_formPoly g, hz, map_zero]

/-- The range of the sum of squares map is closed: the map is proper. -/
theorem isClosed_range_sumSqMap : IsClosed (Set.range sumSqMap) := by
  have hprop : IsProperMap sumSqMap := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_sumSqMap, fun K hK => ?_⟩
    obtain ⟨A, hA0, hA⟩ := (LinearMap.injective_iff_antilipschitz quadEval).1 quadEval_injective
    let E : (FormIdx 4 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
      { toFun y k := eval (quadPt k) (formPoly 4 y)
        map_add' y y' := by ext; simp
        map_smul' a y := by ext; simp }
    obtain ⟨M, hM⟩ := (hK.image E.continuous_of_finiteDimensional).isBounded.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_sumSqMap)
      (isBounded_iff_forall_norm_le.2 ⟨A * Real.sqrt M, fun g hg => ?_⟩)
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun i => ?_
    refine (hA.le_mul_norm (map_zero _) (g i)).trans ?_
    gcongr
    refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.2 fun k => ?_
    have hk := (norm_le_pi_norm (E (sumSqMap g)) k).trans (hM _ ⟨_, hg, rfl⟩)
    have he : E (sumSqMap g) k = ∑ j, (quadEval (g j) k) ^ 2 := by
      simp [E, quadEval, formPoly_sumSqMap]
    rw [he, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hk
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun j _ => sq_nonneg (quadEval (g j) k))
      (Finset.mem_univ i)).trans hk)
  simpa using hprop.isClosedMap.isClosed_range

end Proper

end MvPolynomial

end POLY
