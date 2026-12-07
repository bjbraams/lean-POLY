/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Hilbert series of a graded algebra free over a polynomial subalgebra

Let `B = ⨁ₙ ℬ n` be an `ℕ`-graded algebra over a field `K` with finite-dimensional pieces, and let
`A ⊆ B` be a homogeneous subalgebra which is a polynomial algebra on homogeneous generators
`f i ∈ ℬ (d i)`. If `B` is a free `A`-module on homogeneous elements `η j ∈ ℬ (e j)`, then
`ℬ n ≅ ⨁ⱼ A_{n - e j}` for every `n`, and the Hilbert series of `B` is

`∑ₙ dim (ℬ n) tⁿ = (∑ⱼ t ^ e j) / ∏ᵢ (1 - t ^ d i)`.

This is the counting step of the Hironaka decomposition of an invariant ring. It uses TauCeti's
Hilbert series of a graded polynomial algebra
(`TauCeti.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow`) and its induced grading of a
homogeneous subalgebra (`Subalgebra.grading`, `Subalgebra.gradedAlgebra`).

## Main results

* `POLY.GradedAlgebra.finrank_eq_sum_of_basis`: `dim ℬ n = ∑ⱼ dim A_{n - e j}`, the sum over the
  `j` with `e j ≤ n`.
* `POLY.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow_eq_sum`: the Hilbert series identity.
-/

public section

open DirectSum Module

namespace POLY.GradedAlgebra

variable {K B J : Type*} [Field K] [CommRing B] [Algebra K B] (ℬ : ℕ → Submodule K B)
  (A : Subalgebra K B) [Fintype J] {η : J → B} {e : J → ℕ}

/-- The piece of degree `n` of the summand `A η j` of a free graded module, as a subspace of `A`:
the coefficients of degree `n - e j`, or `0` if `e j > n`. -/
@[expose] noncomputable def coeffPiece (e : J → ℕ) (n : ℕ) (j : J) :
    Submodule K A :=
  if e j ≤ n then A.grading ℬ (n - e j) else ⊥

omit [Fintype J] in
variable {ℬ A} in
/-- Membership in a coefficient piece. -/
theorem mem_coeffPiece {n : ℕ} {j : J} {x : A} :
    x ∈ coeffPiece ℬ A e n j ↔ if e j ≤ n then (x : B) ∈ ℬ (n - e j) else x = 0 := by
  unfold coeffPiece
  split_ifs <;> simp [Subalgebra.mem_grading_iff]

omit [Fintype J] in
variable {ℬ A} in
/-- A coefficient piece in degree at least `e j`. -/
theorem coeffPiece_of_le {n : ℕ} {j : J} (h : e j ≤ n) :
    coeffPiece ℬ A e n j = A.grading ℬ (n - e j) :=
  ite_eq_left_iff.2 fun h' ↦ absurd h h'

omit [Fintype J] in
variable {ℬ A} in
/-- A coefficient piece in degree less than `e j`. -/
theorem coeffPiece_of_not_le {n : ℕ} {j : J} (h : ¬e j ≤ n) : coeffPiece ℬ A e n j = ⊥ :=
  ite_eq_right_iff.2 fun h' ↦ absurd h' h

/-- The map `(aⱼ) ↦ ∑ⱼ aⱼ ηⱼ` on coefficient pieces. -/
@[expose] noncomputable def sumSMulMap (η : J → B) (e : J → ℕ) (n : ℕ) :
    (∀ j, coeffPiece ℬ A e n j) →ₗ[K] B where
  toFun a := ∑ j, ((a j : A) : B) * η j
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

/-- The value of `sumSMulMap`. -/
theorem sumSMulMap_apply (n : ℕ) (a : ∀ j, coeffPiece ℬ A e n j) :
    sumSMulMap ℬ A η e n a = ∑ j, ((a j : A) : B) * η j :=
  rfl

variable {A} in
/-- The map `(aⱼ) ↦ ∑ⱼ aⱼ ηⱼ` is injective when the `η j` are linearly independent over `A`. -/
theorem sumSMulMap_injective (hli : LinearIndependent A η) (n : ℕ) :
    Function.Injective (sumSMulMap ℬ A η e n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h := Fintype.linearIndependent_iff.1 hli (fun j ↦ (a j : A)) (by
    simpa [sumSMulMap_apply, Subalgebra.smul_def] using ha)
  funext j
  exact Subtype.ext (h j)

variable [GradedAlgebra ℬ] {A}

/-- The homogeneous components of coefficients `c j ∈ A` relevant in degree `n`: the component of
degree `n - e j` of `c j`, or `0` if `e j > n`. -/
@[expose] noncomputable def compVec (hA : SetLike.IsHomogeneous ℬ A) (e : J → ℕ) (c : J → A)
    (n : ℕ) :
    ∀ j, coeffPiece ℬ A e n j := fun j ↦
  if hj : e j ≤ n then
    ⟨⟨decompose ℬ (c j : B) (n - e j), hA _ (c j).2⟩, mem_coeffPiece.2 (by simp [hj])⟩
  else ⟨0, zero_mem _⟩

omit [Fintype J] in
/-- The component of `compVec` at an index `j` with `e j ≤ n`. -/
theorem coe_compVec_of_le (hA : SetLike.IsHomogeneous ℬ A) (c : J → A) {n : ℕ} {j : J}
    (hj : e j ≤ n) : ((compVec ℬ hA e c n j : A) : B) = decompose ℬ (c j : B) (n - e j) := by
  simp [compVec, hj]

/-- `sumSMulMap` sends the components of the coefficients `c` to the degree-`n` component of
`∑ⱼ c j • η j`. -/
theorem sumSMulMap_compVec (hA : SetLike.IsHomogeneous ℬ A) (hη : ∀ j, η j ∈ ℬ (e j))
    (c : J → A) (n : ℕ) :
    sumSMulMap ℬ A η e n (compVec ℬ hA e c n) = decompose ℬ (∑ j, c j • η j) n := by
  classical
  rw [sumSMulMap_apply, decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Subalgebra.smul_def, smul_eq_mul, coe_decompose_mul_of_right_mem ℬ n (hη j)]
  by_cases hj : e j ≤ n
  · rw [coe_compVec_of_le ℬ hA c hj]
    simp only [hj, ↓reduceIte]
  · simp [compVec, hj]

/-- The map `(aⱼ) ↦ ∑ⱼ aⱼ ηⱼ` has range `ℬ n` when the `η j ∈ ℬ (e j)` span `B` over a homogeneous
subalgebra `A`. -/
theorem range_sumSMulMap (hA : SetLike.IsHomogeneous ℬ A) (hη : ∀ j, η j ∈ ℬ (e j))
    (hsp : Submodule.span A (Set.range η) = ⊤) (n : ℕ) :
    LinearMap.range (sumSMulMap ℬ A η e n) = ℬ n := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨a, rfl⟩
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have ha := mem_coeffPiece.1 (a j).2
    split_ifs at ha with hj
    · have := SetLike.mul_mem_graded ha (hη j)
      rwa [Nat.sub_add_cancel hj] at this
    · simp [ha]
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
      (hsp.symm ▸ Submodule.mem_top : x ∈ Submodule.span A (Set.range η))
    exact ⟨compVec ℬ hA e c n, by rw [sumSMulMap_compVec ℬ hA hη, hc, decompose_of_mem_same ℬ hx]⟩

/-- The subalgebra generated by homogeneous elements is homogeneous. -/
theorem isHomogeneous_adjoin_range {ι : Type*} {θ : ι → B} {d : ι → ℕ}
    (hθ : ∀ i, θ i ∈ ℬ (d i)) : SetLike.IsHomogeneous ℬ (Algebra.adjoin K (Set.range θ)) := by
  classical
  intro i x hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hx ⊢
  obtain ⟨φ, rfl⟩ := (AlgHom.mem_range _).1 hx
  rw [← TauCeti.GradedAlgebra.aeval_weightedHomogeneousComponent _ hθ]
  exact AlgHom.mem_range_self _ _

variable [∀ n, Module.Finite K (ℬ n)]

omit [GradedAlgebra ℬ] in
/-- The pieces of the induced grading of a subalgebra are finite-dimensional. -/
theorem finite_grading (n : ℕ) : Module.Finite K (A.grading ℬ n) :=
  Module.Finite.of_injective (LinearMap.codRestrict (ℬ n)
    (A.val.toLinearMap.comp (A.grading ℬ n).subtype) fun x ↦ (Subalgebra.mem_grading_iff _ _).1 x.2)
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val h :))

omit [GradedAlgebra ℬ] in
/-- The coefficient pieces are finite-dimensional. -/
instance (n : ℕ) (j : J) : Module.Finite K (coeffPiece ℬ A e n j) := by
  by_cases h : e j ≤ n
  · rw [coeffPiece_of_le h]
    exact finite_grading ℬ _
  · rw [coeffPiece_of_not_le h]
    infer_instance

omit [GradedAlgebra ℬ] in
/-- The dimension of the space of coefficient pieces in degree `n`. -/
theorem finrank_pi_coeffPiece (n : ℕ) :
    finrank K (∀ j, coeffPiece ℬ A e n j) =
      ∑ j, if e j ≤ n then finrank K (A.grading ℬ (n - e j)) else 0 := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : e j ≤ n
  · rw [coeffPiece_of_le h]
    simp only [h, ↓reduceIte]
  · simp [coeffPiece_of_not_le h, h]

/-- **Dimensions of a free graded module.** If the `η j ∈ ℬ (e j)` form a basis of `B` over a
homogeneous subalgebra `A`, then `dim ℬ n = ∑ⱼ dim A_{n - e j}`, where the summand is `0` when
`e j > n`. -/
theorem finrank_eq_sum_of_basis (hA : SetLike.IsHomogeneous ℬ A) (hη : ∀ j, η j ∈ ℬ (e j))
    (hli : LinearIndependent A η) (hsp : Submodule.span A (Set.range η) = ⊤) (n : ℕ) :
    finrank K (ℬ n) = ∑ j, if e j ≤ n then finrank K (A.grading ℬ (n - e j)) else 0 := by
  rw [← range_sumSMulMap ℬ hA hη hsp n,
    ← (LinearEquiv.ofInjective _ (sumSMulMap_injective ℬ hli n)).finrank_eq, finrank_pi_coeffPiece]

/-- **The Hilbert series of a free graded module over a polynomial subalgebra.** Let `A` be a
homogeneous subalgebra of `B` which is a polynomial algebra on `f i ∈ ℬ (d i)`, where `ℬ 0`
consists of scalars. If the `η j ∈ ℬ (e j)` form a basis of `B` over `A`, then
`(∑ₙ dim (ℬ n) tⁿ) ∏ᵢ (1 - t ^ d i) = ∑ⱼ t ^ e j`. -/
theorem mk_finrank_mul_prod_one_sub_X_pow_eq_sum (S : Type*) [CommRing S] {ι : Type*}
    [Fintype ι] {f : ι → A} {d : ι → ℕ} (hf : ∀ i, (f i : B) ∈ ℬ (d i))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) f))
    (h0 : ∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra K B)) (hA : SetLike.IsHomogeneous ℬ A)
    (hη : ∀ j, η j ∈ ℬ (e j)) (hli : LinearIndependent A η)
    (hsp : Submodule.span A (Set.range η) = ⊤) :
    PowerSeries.mk (fun n ↦ (finrank K (ℬ n) : S)) * ∏ i, (1 - PowerSeries.X ^ d i) =
      ∑ j, PowerSeries.X ^ e j := by
  let := Subalgebra.gradedAlgebra hA
  have hf' (i : ι) : f i ∈ A.grading ℬ (d i) := (Subalgebra.mem_grading_iff _ _).2 (hf i)
  have h0' (x : A) (hx : x ∈ A.grading ℬ 0) : x ∈ (⊥ : Subalgebra K A) := by
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (h0 _ ((Subalgebra.mem_grading_iff _ _).1 hx))
    exact Algebra.mem_bot.2 ⟨r, Subtype.ext hr⟩
  have hA' := TauCeti.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow (A.grading ℬ) S hf' hbij
    (TauCeti.GradedAlgebra.ne_zero_of_injective_aeval _ h0' hf' hbij.1)
  have key : PowerSeries.mk (fun n ↦ (finrank K (ℬ n) : S)) = (∑ j, PowerSeries.X ^ e j) *
      PowerSeries.mk (fun n ↦ (finrank K (A.grading ℬ n) : S)) := by
    ext n
    rw [PowerSeries.coeff_mk, finrank_eq_sum_of_basis ℬ hA hη hli hsp, Finset.sum_mul, map_sum,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    split_ifs <;> simp
  rw [key, mul_assoc, hA', mul_one]

end POLY.GradedAlgebra
