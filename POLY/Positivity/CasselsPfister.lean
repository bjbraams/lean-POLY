/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import POLY.Positivity.Basic

/-!
# Cassels' theorem and `1 + x₁² + ⋯ + xₙ²`

A commutative ring is *anisotropic for sums of squares* if a vanishing finite sum of squares has
vanishing terms; a field has this property exactly when it is semireal. Anisotropy passes to
polynomial rings (compare the top coefficients) and to fraction fields of domains.

Cassels' theorem: over a field `K` anisotropic for sums of squares, a polynomial `p ∈ K[t]` that
is a sum of `n` squares in `K(t)` is a sum of `n` squares in `K[t]`. If `p f² = ∑ gᵢ²` with
`deg f = d > 0`, divide `gᵢ = f yᵢ + rᵢ` with `deg rᵢ < d`; with `Y = ∑ yᵢ²`, `B = ∑ yᵢ rᵢ`, the
polynomial `f' = (p - Y) f - 2B` satisfies `f f' = ∑ rᵢ²`, so `deg f' ≤ d - 2`, and
`p f'² = ∑ (f' yᵢ - (p - Y) rᵢ)²` (the reflection of `g/f` in the hyperplane orthogonal to
`r/f`).

Consequently, for a semireal field `F`, the element `1 + x₁² + ⋯ + xₙ²` is not a sum of `n`
squares in `F(x₁, …, xₙ)`: viewing `F(x₀, …, xₙ) ⊆ L(t)` with `L = F(x₁, …, xₙ)`, Cassels'
theorem writes `c + t² = ∑ (aᵢ + bᵢ t)²` with `c = 1 + x₁² + ⋯ + xₙ²`, so `∑ bᵢ² = 1`,
`∑ aᵢbᵢ = 0` and `c = ∑ aᵢ²`, and the orthogonal complement of the unit vector `b` makes `c` a
sum of `n` squares in `L`.

## Main results

* `POLY.Polynomial.exists_eq_sum_sq_of_mul_sq_eq_sum_sq`: Cassels' theorem.
* `POLY.MvPolynomial.algebraMap_one_add_sum_sq_ne_sum_sq`: `1 + x₁² + ⋯ + xₙ²` is not a sum of
  `n` squares in `F(x₁, …, xₙ)`.
* `POLY.SumSqAnisotropic`, `POLY.sumSqAnisotropic_of_isSemireal`,
  `POLY.Polynomial.sumSqAnisotropic`, `POLY.SumSqAnisotropic.of_isFractionRing`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Proposition 6.4.6 (Cassels),
  p. 116, Corollary 6.4.8, p. 117.
* A. Prestel, C. N. Delzell, *Positive Polynomials*, §3.4.
-/

public section

open Polynomial

namespace POLY

/-- A commutative ring is *anisotropic for sums of squares* if a vanishing finite sum of squares
has vanishing terms. -/
def SumSqAnisotropic (R : Type*) [CommSemiring R] : Prop :=
  ∀ (k : ℕ) (v : Fin k → R), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0

/-- The defining property of `SumSqAnisotropic`. -/
theorem sumSqAnisotropic_iff {R : Type*} [CommSemiring R] :
    SumSqAnisotropic R ↔ ∀ (k : ℕ) (v : Fin k → R), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0 :=
  Iff.rfl

/-- Anisotropy is transported along ring isomorphisms. -/
theorem SumSqAnisotropic.of_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (h : SumSqAnisotropic R) : SumSqAnisotropic S := fun k v hv i => by
  have := h k (e.symm ∘ v) (by simpa [map_sum, map_pow] using congrArg e.symm hv) i
  simpa using congrArg e this

/-- A semireal field is anisotropic for sums of squares. -/
theorem sumSqAnisotropic_of_isSemireal (K : Type*) [Field K] [IsSemireal K] :
    SumSqAnisotropic K := by
  intro k v hv j
  by_contra hj
  refine IsSemireal.one_add_ne_zero (IsSumSq.sum_sq (Finset.univ.erase j) fun i => v i / v j) ?_
  have h1 : (1 : K) = (v j / v j) ^ 2 := by rw [div_self hj, one_pow]
  rw [h1, Finset.add_sum_erase _ (fun i => (v i / v j) ^ 2) (Finset.mem_univ j)]
  simp only [div_pow, ← Finset.sum_div, hv, zero_div]

/-- A field that is anisotropic for sums of squares is semireal. -/
theorem SumSqAnisotropic.isSemireal {K : Type*} [Field K] (h : SumSqAnisotropic K) :
    IsSemireal K := by
  refine ⟨fun {s} hs h0 => ?_⟩
  obtain ⟨k, v, rfl⟩ := IsSumSq.exists_fin hs
  have := h (k + 1) (Fin.cons 1 v) (by rw [Fin.sum_univ_succ]; simpa using h0) 0
  simp at this

/-- Expansion of `∑ (a uᵢ + b vᵢ)²`. -/
theorem sum_mul_add_mul_sq {A : Type*} [CommRing A] {k : ℕ} (a b : A) (u v : Fin k → A) :
    ∑ i, (a * u i + b * v i) ^ 2 =
      a ^ 2 * ∑ i, u i ^ 2 + 2 * a * b * ∑ i, u i * v i + b ^ 2 * ∑ i, v i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- If a sum of squares of polynomials over an anisotropic ring has degree at most `2E`, every
summand has degree at most `E`: the coefficients of the top degree `2D` add up to the sum of
squares of the coefficients of degree `D`. -/
theorem natDegree_le_of_natDegree_sum_sq_le (hR : SumSqAnisotropic R) {k : ℕ}
    (g : Fin k → R[X]) {E : ℕ} (h : (∑ i, g i ^ 2).natDegree ≤ 2 * E) :
    ∀ i, (g i).natDegree ≤ E := by
  suffices ∀ D, (∀ i, (g i).natDegree ≤ E + D) → ∀ i, (g i).natDegree ≤ E from
    this (Finset.univ.sup fun i => (g i).natDegree) fun i =>
      (Finset.le_sup (f := fun i => (g i).natDegree) (Finset.mem_univ i)).trans le_add_self
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    intro hD
    refine ih fun i => ?_
    have hc : ∑ j, (g j).coeff (E + (D + 1)) ^ 2 = 0 := by
      rw [← coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega : 2 * E < 2 * (E + (D + 1)))),
        finsetSum_coeff]
      exact Finset.sum_congr rfl fun j _ => (coeff_pow_of_natDegree_le (hD j)).symm
    have := natDegree_le_pred (hD i) (hR k _ hc i)
    omega

/-- Polynomials over an anisotropic ring are anisotropic. -/
theorem sumSqAnisotropic (hR : SumSqAnisotropic R) : SumSqAnisotropic R[X] := by
  intro k g hg
  have hdeg := natDegree_le_of_natDegree_sum_sq_le hR g (E := 0) (by rw [hg]; simp)
  have hC (i : Fin k) : g i = C ((g i).coeff 0) := eq_C_of_natDegree_le_zero (hdeg i)
  have h0 : ∑ i, (g i).coeff 0 ^ 2 = 0 := by
    have := congrArg (·.coeff 0) hg
    simp only [finsetSum_coeff, coeff_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by
      rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow]
  intro i
  rw [hC i, hR k _ h0 i, C_0]

/-- **Cassels' theorem** for sums of squares. Let `K` be a field anisotropic for sums of squares.
If `p ∈ K[t]` times a nonzero square is a sum of `n` squares in `K[t]`, then `p` itself is a sum
of `n` squares in `K[t]`. -/
theorem exists_eq_sum_sq_of_mul_sq_eq_sum_sq {K : Type*} [Field K] (hK : SumSqAnisotropic K)
    {k : ℕ} {p : K[X]} : ∀ {f : K[X]} {g : Fin k → K[X]}, f ≠ 0 → p * f ^ 2 = ∑ i, g i ^ 2 →
      ∃ h : Fin k → K[X], p = ∑ i, h i ^ 2 := by
  intro f
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
  intro g hf h
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · -- `f` is a nonzero constant
    rw [eq_C_of_natDegree_eq_zero hd] at h hf
    have hc : f.coeff 0 ≠ 0 := fun h0 => hf (by rw [h0, C_0])
    refine ⟨fun i => g i * C (f.coeff 0)⁻¹, ?_⟩
    simp only [mul_pow, ← Finset.sum_mul, ← h, mul_assoc, ← C_pow, ← C_mul]
    rw [← mul_pow, mul_inv_cancel₀ hc, one_pow, C_1, mul_one]
  set y : Fin k → K[X] := fun i => g i / f
  set r : Fin k → K[X] := fun i => g i % f
  have hg (i : Fin k) : g i = f * y i + 1 * r i := by
    rw [one_mul]; exact (EuclideanDomain.div_add_mod (g i) f).symm
  have hr (i : Fin k) : (r i).natDegree ≤ d - 1 := by
    exact Nat.le_sub_one_of_lt ((natDegree_mod_lt (g i) (q := f) (by omega)).trans_eq hd)
  have h' : p * f ^ 2 = f ^ 2 * ∑ i, y i ^ 2 + 2 * f * 1 * ∑ i, y i * r i +
      1 ^ 2 * ∑ i, r i ^ 2 := by
    rw [h, ← sum_mul_add_mul_sq]
    exact Finset.sum_congr rfl fun i _ => by rw [← hg i]
  by_cases hr0 : ∑ i, r i ^ 2 = 0
  · -- `f` divides every `gᵢ`
    have hr0' := sumSqAnisotropic hK k r hr0
    refine ⟨y, mul_right_cancel₀ (pow_ne_zero 2 hf) ?_⟩
    rw [h', hr0]
    simp only [hr0', mul_zero, Finset.sum_const_zero, add_zero]
    ring
  set Y := ∑ i, y i ^ 2
  set B := ∑ i, y i * r i
  set Q := ∑ i, r i ^ 2
  set f' := (p - Y) * f - 2 * B with hf'
  have key1 : f * f' = Q := by rw [hf']; linear_combination h'
  have hf'0 : f' ≠ 0 := fun h0 => hr0 (by rw [← key1, h0, mul_zero])
  have hlt : f'.natDegree < d := by
    have hQ : Q.natDegree ≤ 2 * (d - 1) :=
      natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_pow_le.trans (by
        have := hr i; nlinarith)
    rw [← key1, natDegree_mul hf hf'0, hd] at hQ
    omega
  refine ih _ hlt rfl (g := fun i => f' * y i + (-(p - Y)) * r i) hf'0 ?_
  rw [sum_mul_add_mul_sq]
  linear_combination (p - Y) ^ 2 * key1

end Polynomial

/-- Multivariate polynomials over an anisotropic ring are anisotropic. -/
theorem MvPolynomial.sumSqAnisotropic {R : Type*} [CommRing R] (hR : SumSqAnisotropic R) :
    ∀ n : ℕ, SumSqAnisotropic (MvPolynomial (Fin n) R)
  | 0 => hR.of_ringEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | n + 1 => (Polynomial.sumSqAnisotropic (MvPolynomial.sumSqAnisotropic hR n)).of_ringEquiv
      (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

/-- The fraction field of an anisotropic domain is anisotropic. -/
theorem SumSqAnisotropic.of_isFractionRing {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (hA : SumSqAnisotropic A) : SumSqAnisotropic K := by
  intro k v hv
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) Finset.univ v
  choose a ha using fun i => hb i (Finset.mem_univ i)
  have hb0 : algebraMap A K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hsum : ∑ i, a i ^ 2 = 0 := by
    refine IsFractionRing.injective A K ?_
    simp only [map_sum, map_pow, ha, Algebra.smul_def, mul_pow, ← Finset.mul_sum, hv, mul_zero,
      map_zero]
  intro i
  have := ha i
  rw [hA k a hsum i, map_zero, Algebra.smul_def] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hb0

/-- **Orthogonal complement of a unit vector.** In a field anisotropic for sums of squares, if
`∑ bᵢ² = 1` and `∑ aᵢ bᵢ = 0` for `a, b ∈ Lⁿ⁺¹`, then `∑ aᵢ²` is a sum of `n` squares. -/
theorem exists_sum_sq_eq_of_sum_mul_eq_zero {L : Type*} [Field L] (hL : SumSqAnisotropic L)
    {n : ℕ} (a b : Fin (n + 1) → L) (hb : ∑ i, b i ^ 2 = 1) (hab : ∑ i, a i * b i = 0) :
    ∃ v : Fin n → L, ∑ i, a i ^ 2 = ∑ i, v i ^ 2 := by
  rw [Fin.sum_univ_succ] at hb hab ⊢
  by_cases h1 : b 0 = 1
  · have hs := hL n (fun i => b i.succ) (by rw [h1] at hb; linear_combination hb)
    simp only [hs, mul_zero, Finset.sum_const_zero, add_zero, h1, mul_one] at hab
    exact ⟨fun i => a i.succ, by rw [hab]; ring⟩
  have hu : b 0 - 1 ≠ 0 := sub_ne_zero.2 h1
  refine ⟨fun i => 1 * a i.succ + (-(a 0 / (b 0 - 1))) * b i.succ, ?_⟩
  rw [sum_mul_add_mul_sq]
  have hab' : ∑ i : Fin n, a i.succ * b i.succ = -(a 0 * b 0) := by linear_combination hab
  have hb' : ∑ i : Fin n, b i.succ ^ 2 = 1 - b 0 ^ 2 := by linear_combination hb
  rw [hab', hb']
  field_simp
  ring


namespace MvPolynomial

/-- The ring homomorphism `F[x₀, …, xₙ] → F(x₁, …, xₙ)[t]` sending `x₀ ↦ t` and `xᵢ₊₁ ↦ xᵢ₊₁`;
it is injective. -/
noncomputable def toPolynomialFractionRing (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) F →+* (FractionRing (MvPolynomial (Fin n) F))[X] :=
  (mapRingHom (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))).comp
    (MvPolynomial.finSuccEquiv F n).toRingEquiv.toRingHom

/-- The map `F[x₀, …, xₙ] → F(x₁, …, xₙ)[t]` is injective. -/
theorem toPolynomialFractionRing_injective (F : Type*) [CommRing F] (n : ℕ) :
    Function.Injective (toPolynomialFractionRing F n) :=
  (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
    (MvPolynomial.finSuccEquiv F n).injective

/-- The image of `1 + x₀² + ⋯ + xₙ²` in `F(x₁, …, xₙ)[t]` is `c + t²` with
`c = 1 + x₁² + ⋯ + xₙ²`. -/
theorem toPolynomialFractionRing_one_add_sum_sq (F : Type*) [CommRing F] (n : ℕ) :
    toPolynomialFractionRing F n
        (1 + ∑ i : Fin (n + 1), _root_.MvPolynomial.X i ^ 2 : MvPolynomial (Fin (n + 1)) F) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin n) F))
        (1 + ∑ i : Fin n, _root_.MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) F)) + X ^ 2 := by
  simp only [toPolynomialFractionRing, RingHom.comp_apply, map_add, map_one, map_sum, map_pow,
    Fin.sum_univ_succ, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, _root_.MvPolynomial.finSuccEquiv_X_zero,
    _root_.MvPolynomial.finSuccEquiv_X_succ, coe_mapRingHom, Polynomial.map_X, Polynomial.map_C]
  ring

/-- **`1 + x₁² + ⋯ + xₙ²` is not a sum of `n` squares** in `F(x₁, …, xₙ)` for a semireal field
`F` (Cassels–Pfister; Bochnak–Coste–Roy, Corollary 6.4.8, p. 117). -/
theorem algebraMap_one_add_sum_sq_ne_sum_sq {F : Type*} [Field F] [IsSemireal F] :
    ∀ (n : ℕ) (v : Fin n → FractionRing (MvPolynomial (Fin n) F)),
      algebraMap _ _ (1 + ∑ i, _root_.MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) F) ≠
        ∑ i, v i ^ 2
  | 0, v, h => by simp at h
  | n + 1, v, h => by
    have hL : SumSqAnisotropic (FractionRing (MvPolynomial (Fin n) F)) :=
      (MvPolynomial.sumSqAnisotropic (sumSqAnisotropic_of_isSemireal F) n).of_isFractionRing
    set c := algebraMap _ (FractionRing (MvPolynomial (Fin n) F))
      (1 + ∑ i : Fin n, _root_.MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) F)
    have hg : Function.Injective ((algebraMap (FractionRing (MvPolynomial (Fin n) F))[X]
        (FractionRing (FractionRing (MvPolynomial (Fin n) F))[X])).comp
          (toPolynomialFractionRing F n)) :=
      by rw [RingHom.coe_comp]
         exact (IsFractionRing.injective _ _).comp (toPolynomialFractionRing_injective F n)
    have h1 := congrArg (IsFractionRing.lift hg) h
    rw [IsFractionRing.lift_algebraMap, map_sum, RingHom.comp_apply,
      toPolynomialFractionRing_one_add_sum_sq] at h1
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
      (nonZeroDivisors (FractionRing (MvPolynomial (Fin n) F))[X]) Finset.univ
      fun i => IsFractionRing.lift hg (v i)
    choose a ha using fun i => hb i (Finset.mem_univ i)
    have hpb : (C c + X ^ 2) * (b : (FractionRing (MvPolynomial (Fin n) F))[X]) ^ 2 =
        ∑ i, a i ^ 2 := by
      refine IsFractionRing.injective _ (FractionRing (FractionRing (MvPolynomial (Fin n) F))[X]) ?_
      rw [map_mul, map_pow, h1, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow _ (a i), ha i, Algebra.smul_def, map_pow]
      ring
    obtain ⟨h, hh⟩ := Polynomial.exists_eq_sum_sq_of_mul_sq_eq_sum_sq hL
      (nonZeroDivisors.ne_zero b.2) hpb
    have hdeg := Polynomial.natDegree_le_of_natDegree_sum_sq_le hL h (E := 1)
      (by rw [← hh]; compute_degree!)
    have hsq (i : Fin (n + 1)) : h i ^ 2 = C ((h i).coeff 1 ^ 2) * X ^ 2 +
        C (2 * ((h i).coeff 0 * (h i).coeff 1)) * X + C ((h i).coeff 0 ^ 2) := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (hdeg i)]
      simp only [map_pow, map_mul, map_ofNat]
      ring
    rw [Finset.sum_congr rfl fun i _ => hsq i] at hh
    have hcoeff (k : ℕ) := congrArg (·.coeff k) hh
    have h0 := hcoeff 0
    have h1' := hcoeff 1
    have h2 := hcoeff 2
    simp only [finsetSum_coeff, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      at h0 h1' h2
    norm_num at h0 h1' h2
    have := hL.isSemireal
    rw [← Finset.mul_sum] at h1'
    have hab := (mul_eq_zero.1 h1'.symm).resolve_left two_ne_zero
    obtain ⟨w, hw⟩ := exists_sum_sq_eq_of_sum_mul_eq_zero hL (fun i => (h i).coeff 0)
      (fun i => (h i).coeff 1) h2.symm hab
    exact algebraMap_one_add_sum_sq_ne_sum_sq n w (h0.trans hw)

end MvPolynomial

end POLY
