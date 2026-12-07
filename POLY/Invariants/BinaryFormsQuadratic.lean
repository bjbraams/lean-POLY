/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Invariants.BinaryFormsCayleySylvester
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The invariants of the binary quadratic

The homogeneous components of an invariant of binary forms are invariants, since the raising and
lowering derivations preserve degrees. For the binary quadratic `a₀ x² + a₁ x y + a₂ y²`, the
monomials of degree `k` and weight `0` are the `a₀ⁱ a₁ʲ a₂ⁱ` with `2 i + j = k`, and those of
weight `2` are the `a₀ⁱ⁺¹ a₁ʲ a₂ⁱ` with `2 i + 1 + j = k`; dividing by `a₁` and multiplying by
`a₀` matches the first kind with `j > 0` to the second. Hence the invariants of degree `k` form a
space of dimension at most `1`, and `0` when `k` is odd, and the power `D^(k/2)` of the
discriminant `D = a₁² - 4 a₀ a₂` spans it when `k` is even.

## Main results

* `POLY.homogeneousComponent_mem_formInvariants_two`: homogeneous components of invariants are
  invariants.
* `POLY.binaryDiscriminantQuadratic_mem_formInvariants`: the discriminant is an invariant.
* `POLY.finrank_binaryInvariantsOfDegree_two_le`: the dimension bound.
-/

public section

open MvPolynomial Module

namespace POLY

variable (K : Type*) [Field K] (d : ℕ)

/-! ### Homogeneous components -/

/-- A derivation of a polynomial ring that preserves degrees commutes with taking homogeneous
components. -/
theorem homogeneousComponent_derivation {σ : Type*} (D : Derivation K (MvPolynomial σ K)
    (MvPolynomial σ K)) (hD : ∀ (k : ℕ) (φ : MvPolynomial σ K),
      φ ∈ homogeneousSubmodule σ K k → D φ ∈ homogeneousSubmodule σ K k)
    (k : ℕ) (P : MvPolynomial σ K) :
    homogeneousComponent k (D P) = D (homogeneousComponent k P) := by
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum, map_sum]
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ by
        rw [homogeneousComponent_of_mem (hD j _ (homogeneousComponent_mem j P)), ite_eq_right
          (Ne.symm hj)]) (fun h ↦ absurd hk h),
      homogeneousComponent_of_mem (hD k _ (homogeneousComponent_mem k P)), ite_eq_left rfl]
  · rw [homogeneousComponent_eq_zero k P (by simpa using hk), map_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [homogeneousComponent_of_mem (hD j _ (homogeneousComponent_mem j P)), ite_eq_right]
    rintro rfl
    exact absurd hj hk

/-- Over a field of characteristic `0`, the homogeneous components of an invariant of binary
forms are invariants. -/
theorem homogeneousComponent_mem_formInvariants_two [CharZero K]
    {P : MvPolynomial (FormIndex 2 d) K} (hP : P ∈ formInvariants K 2 d) (k : ℕ) :
    homogeneousComponent k P ∈ formInvariants K 2 d := by
  rw [mem_formInvariants_two_iff] at hP ⊢
  refine ⟨?_, ?_⟩
  · rw [← homogeneousComponent_derivation K _
      (fun _ _ ↦ binaryRaise_mem_homogeneousSubmodule K d), hP.1, map_zero]
  · rw [← homogeneousComponent_derivation K _
      (fun _ _ ↦ binaryLower_mem_homogeneousSubmodule K d), hP.2, map_zero]

/-- Over a field of characteristic `0`, the invariants of binary forms lie in a subalgebra as soon
as the invariants of each degree do. -/
theorem formInvariants_two_le [CharZero K] {A : Subalgebra K (MvPolynomial (FormIndex 2 d) K)}
    (hA : ∀ k, binaryInvariantsOfDegree K d k ≤ Subalgebra.toSubmodule A) :
    formInvariants K 2 d ≤ A := by
  intro P hP
  rw [← sum_homogeneousComponent P]
  exact Subalgebra.sum_mem _ fun k _ ↦ hA k
    ⟨homogeneousComponent_mem_formInvariants_two K d hP k, homogeneousComponent_mem k P⟩

/-! ### The binary quadratic -/

/-- The discriminant of the binary quadratic is an invariant. -/
theorem binaryDiscriminantQuadratic_mem_formInvariants [CharZero K] :
    binaryDiscriminantQuadratic K ∈ formInvariants K 2 2 := by
  have r0 : binaryRaise K 2 (binaryCoeff K 2 0) = 0 := by
    rw [binaryCoeff_eq_binaryCoeffInt, binaryRaise_binaryCoeffInt,
      binaryCoeffInt_of_not_mem K 2 (by simp), smul_zero]
  have r1 : binaryRaise K 2 (binaryCoeff K 2 1) = (2 : K) • binaryCoeff K 2 0 := by
    rw [binaryCoeff_eq_binaryCoeffInt, binaryRaise_binaryCoeffInt, binaryCoeff_eq_binaryCoeffInt]
    norm_num
  have r2 : binaryRaise K 2 (binaryCoeff K 2 2) = binaryCoeff K 2 1 := by
    rw [binaryCoeff_eq_binaryCoeffInt, binaryRaise_binaryCoeffInt, binaryCoeff_eq_binaryCoeffInt]
    norm_num
  have l0 : binaryLower K 2 (binaryCoeff K 2 0) = binaryCoeff K 2 1 := by
    rw [binaryCoeff_eq_binaryCoeffInt, binaryLower_binaryCoeffInt, binaryCoeff_eq_binaryCoeffInt]
    norm_num
  have l1 : binaryLower K 2 (binaryCoeff K 2 1) = (2 : K) • binaryCoeff K 2 2 := by
    rw [binaryCoeff_eq_binaryCoeffInt, binaryLower_binaryCoeffInt, binaryCoeff_eq_binaryCoeffInt]
    norm_num
  have l2 : binaryLower K 2 (binaryCoeff K 2 2) = 0 := by
    rw [binaryCoeff_eq_binaryCoeffInt, binaryLower_binaryCoeffInt,
      binaryCoeffInt_of_not_mem K 2 (by simp), smul_zero]
  rw [mem_formInvariants_two_iff, binaryDiscriminantQuadratic_def]
  constructor
  · simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, r0, r1, r2, smul_eq_mul,
      Derivation.map_ofNat, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  · simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, l0, l1, l2, smul_eq_mul,
      Derivation.map_ofNat, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring

/-- The discriminant of the binary quadratic is homogeneous of degree `2`. -/
theorem isHomogeneous_binaryDiscriminantQuadratic :
    (binaryDiscriminantQuadratic K).IsHomogeneous 2 := by
  rw [binaryDiscriminantQuadratic_def, binaryCoeff_def, binaryCoeff_def, binaryCoeff_def,
    ← map_ofNat C 4]
  exact (isHomogeneous_X_pow _ 2).sub (((isHomogeneous_C _ _).mul (isHomogeneous_X K _)).mul
    (isHomogeneous_X K _))

/-- The discriminant of the binary quadratic is nonzero. -/
theorem binaryDiscriminantQuadratic_ne_zero : binaryDiscriminantQuadratic K ≠ 0 := by
  intro h
  have := congrArg (eval fun e : FormIndex 2 2 ↦ if e.1 1 = 1 then (1 : K) else 0) h
  simp [binaryDiscriminantQuadratic_def, binaryCoeff_def, binaryIndex_apply_one] at this

private theorem card_weight_zero_le (k : ℕ) :
    ((Finset.univ.finsuppAntidiag k).filter fun s : FormIndex 2 2 →₀ ℕ ↦
        binaryWeightOf 2 s = 0).card ≤
      ((Finset.univ.finsuppAntidiag k).filter fun s : FormIndex 2 2 →₀ ℕ ↦
        binaryWeightOf 2 s = 2).card + if Even k then 1 else 0 := by
  classical
  set e0 := binaryIndex 2 0
  set e1 := binaryIndex 2 1
  set e2 := binaryIndex 2 2
  have hsum (f : FormIndex 2 2 → ℕ) : ∑ e, f e = f e0 + f e1 + f e2 := by
    rw [← (binaryIndexEquiv 2).sum_comp, Fin.sum_univ_three, binaryIndexEquiv_apply,
      binaryIndexEquiv_apply, binaryIndexEquiv_apply]
  have hcases (e : FormIndex 2 2) : e = e0 ∨ e = e1 ∨ e = e2 := by
    obtain ⟨i, rfl⟩ := (binaryIndexEquiv 2).surjective e
    rw [binaryIndexEquiv_apply]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have v0 : e0.1 1 = 0 := binaryIndex_apply_one 2 0
  have v1 : e1.1 1 = 1 := binaryIndex_apply_one 2 1
  have v2 : e2.1 1 = 2 := binaryIndex_apply_one 2 2
  have n01 : e0 ≠ e1 := fun h ↦ by simpa [v0, v1] using congrArg (fun e : FormIndex 2 2 ↦ e.1 1) h
  have n12 : e1 ≠ e2 := fun h ↦ by simpa [v1, v2] using congrArg (fun e : FormIndex 2 2 ↦ e.1 1) h
  have n02 : e0 ≠ e2 := fun h ↦ by simpa [v0, v2] using congrArg (fun e : FormIndex 2 2 ↦ e.1 1) h
  have hext {s t : FormIndex 2 2 →₀ ℕ} (h0 : s e0 = t e0) (h1 : s e1 = t e1) (h2 : s e2 = t e2) :
      s = t := by
    ext e
    rcases hcases e with rfl | rfl | rfl <;> assumption
  have hmem (s : FormIndex 2 2 →₀ ℕ) (w : ℤ) :
      s ∈ (Finset.univ.finsuppAntidiag k).filter (fun s ↦ binaryWeightOf 2 s = w) ↔
        s e0 + s e1 + s e2 = k ∧ 2 * (k : ℤ) - 2 * (s e1 + 2 * s e2) = w := by
    have hN : binaryIndexSum 2 s = s e1 + 2 * s e2 := by
      rw [binaryIndexSum_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), hsum, v0, v1, v2]
      ring
    have hD : s.degree = s e0 + s e1 + s e2 := by
      rw [Finsupp.degree_eq_sum, hsum]
    have hS : ∑ e, s e = s e0 + s e1 + s e2 := hsum s
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
      binaryWeightOf_eq, hN, hD, hS]
    refine and_congr_right fun h1 ↦ ?_
    rw [h1]
    push_cast
    rfl
  rw [← Finset.card_filter_add_card_filter_not (fun s ↦ s e1 = 0), add_comm]
  refine add_le_add ?_ ?_
  · let f (s : FormIndex 2 2 →₀ ℕ) : FormIndex 2 2 →₀ ℕ :=
      s + Finsupp.single e0 1 - Finsupp.single e1 1
    have f0 (s) : f s e0 = s e0 + 1 := by simp [f, n01]
    have f1 (s) : f s e1 = s e1 - 1 := by simp [f, n01.symm]
    have f2 (s) : f s e2 = s e2 := by simp [f, n02.symm, n12.symm]
    refine Finset.card_le_card_of_injOn f (fun s hs ↦ ?_) (fun s hs t ht hst ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, hmem] at hs
      rw [Finset.mem_coe, hmem, f0, f1, f2]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub (by omega)]
      push_cast
      linear_combination h2
    · rw [Finset.mem_coe, Finset.mem_filter] at hs ht
      have a0 := congrArg (· e0) hst
      have a1 := congrArg (· e1) hst
      have a2 := congrArg (· e2) hst
      simp only [f0, f1, f2] at a0 a1 a2
      exact hext (by omega) (by omega) a2
  · split_ifs with hk
    · refine Finset.card_le_one.2 fun s hs t ht ↦ ?_
      rw [Finset.mem_filter, hmem] at hs ht
      obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hs
      obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
      exact hext (by omega) (by omega) (by omega)
    · refine Nat.le_zero.2 (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs hs0 ↦ ?_))
      rw [hmem] at hs
      exact hk ⟨s e2, by omega⟩

/-- Over a field of characteristic `0`, the invariants of degree `k` of the binary quadratic
form a space of dimension at most `1`, and `0` when `k` is odd. -/
theorem finrank_binaryInvariantsOfDegree_two_le [CharZero K] (k : ℕ) :
    finrank K (binaryInvariantsOfDegree K 2 k) ≤ if Even k then 1 else 0 := by
  have h := finrank_binaryInvariantsOfDegree_add K 2 k
  have h0 := finrank_eigenspace_binaryWeightOfDegree K 2 k 0
  have h2 := finrank_eigenspace_binaryWeightOfDegree K 2 k 2
  rw [Int.cast_zero] at h0
  rw [Int.cast_ofNat] at h2
  have := card_weight_zero_le k
  omega

/-- Over a field of characteristic `0`, the invariants of the binary quadratic are the
polynomials in the discriminant. -/
theorem formInvariants_two_two_eq [CharZero K] :
    formInvariants K 2 2 = Algebra.adjoin K {binaryDiscriminantQuadratic K} := by
  refine le_antisymm (formInvariants_two_le K 2 fun k P hP ↦ ?_)
    (Algebra.adjoin_le (Set.singleton_subset_iff.2
      (binaryDiscriminantQuadratic_mem_formInvariants K)))
  have hle := finrank_binaryInvariantsOfDegree_two_le K k
  split_ifs at hle with hk
  · obtain ⟨m, rfl⟩ := hk
    have hD : binaryDiscriminantQuadratic K ^ m ∈ binaryInvariantsOfDegree K 2 (m + m) := by
      refine ⟨pow_mem (binaryDiscriminantQuadratic_mem_formInvariants K) m, ?_⟩
      have := (isHomogeneous_binaryDiscriminantQuadratic K).pow m
      rwa [two_mul, ← mem_homogeneousSubmodule] at this
    have hD0 := pow_ne_zero m (binaryDiscriminantQuadratic_ne_zero K)
    have h1 : finrank K (binaryInvariantsOfDegree K 2 (m + m)) = 1 := by
      refine le_antisymm hle (Nat.one_le_iff_ne_zero.2 fun h ↦ hD0 ?_)
      rw [Submodule.finrank_eq_zero] at h
      rw [h] at hD
      exact (Submodule.mem_bot K).1 hD
    rw [eq_span_singleton_of_mem_of_finrank_eq_one h1 hD hD0, Submodule.mem_span_singleton] at hP
    obtain ⟨c, rfl⟩ := hP
    exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin rfl) m) c
  · rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hle), Submodule.mem_bot] at hP
    rw [hP]
    exact zero_mem _

end POLY
