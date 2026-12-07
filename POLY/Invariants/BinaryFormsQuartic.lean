/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Invariants.BinaryFormsCubic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The invariants of the binary quartic

As for the binary cubic (`POLY.Invariants.BinaryFormsCubic`), the dimension of the invariants of
degree `k` of the binary quartic is bounded by a comparison of the monomials of degree `k` and
weights `0` and `2`, recorded by their exponent vectors `v : Fin 5 → ℕ`. The monomials of weight
`0` with `v₁ > 0` go injectively to the monomials of weight `2` with `v₀ > 0` by
`aᵢ ↦ a₀ a₁⁻¹ aᵢ`. The monomials of weight `0` with `v₁ = 0` are those with `v₃ = 2u` and
`v₂ + 3u + 2v₄ = k`; those with `v₂ > 0` go injectively to the monomials of weight `2` with
`v₀ = 0`, which are given by `v₂ + 2v₃ + 3v₄ = k - 1`, and those with `v₂ = 0` correspond to the
pairs `(a, b)` with `2a + 3b = k`. Hence the invariants of degree `k` form a space of dimension at
most the number of such pairs, and the products `iᵃ jᵇ` of the invariants `i` and `j`, which are
linearly independent because `i` and `j` are algebraically independent, span it. The algebraic
independence is seen by specializing to the quartics `x³ y + d x y³ + e y⁴`, on which `i = -3d`
and `j = -27e`.

## Main results

* `POLY.binaryQuarticI_mem_formInvariants`, `POLY.binaryQuarticJ_mem_formInvariants`: `i` and `j`
  are invariants.
* `POLY.algebraicIndependent_binaryQuartic`: `i` and `j` are algebraically independent.
* `POLY.finrank_binaryInvariantsOfDegree_four_le`: the dimension bound.
* `POLY.formInvariants_two_four_eq`: the invariants of the binary quartic are the polynomials in
  `i` and `j`.

## References

* P. J. Olver, *Classical Invariant Theory*, Definition 2.41, p. 39.
-/

public section

open MvPolynomial Module

namespace POLY

variable (K : Type*) [Field K]

/-! ### Counting monomials -/

/-- The exponent vectors of the monomials of degree `k` and weight `w` of the binary quartic. -/
theorem mem_binaryExponents_four {k : ℕ} {w : ℤ} {v : Fin (4 + 1) → ℕ} :
    v ∈ binaryExponents 4 k w ↔ v 0 + v 1 + v 2 + v 3 + v 4 = k ∧
      4 * (k : ℤ) - 2 * (v 1 + 2 * v 2 + 3 * v 3 + 4 * v 4) = w := by
  rw [mem_binaryExponents]
  have h3 : (Fin.succ 2 : Fin (4 + 1)) = 3 := rfl
  have h4 : ((Fin.succ 2 : Fin (3 + 1)).succ : Fin (4 + 1)) = 4 := rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_succ, Fin.val_zero, h4, h3]
  omega

/-- Two vectors in `ℕ⁵` agreeing in each coordinate are equal. -/
private theorem fin_five_ext {v w : Fin (4 + 1) → ℕ} (h0 : v 0 = w 0) (h1 : v 1 = w 1)
    (h2 : v 2 = w 2) (h3 : v 3 = w 3) (h4 : v 4 = w 4) : v = w := by
  funext i
  fin_cases i <;> assumption

/-- The pairs `(a, b)` of natural numbers with `2a + 3b = k`, which index the products `iᵃ jᵇ` of
degree `k`. -/
noncomputable def quarticDegreePairs (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p ↦ 2 * p.1 + 3 * p.2 = k

/-- Membership in the pairs `(a, b)` with `2a + 3b = k`. -/
theorem mem_quarticDegreePairs {k : ℕ} {p : ℕ × ℕ} :
    p ∈ quarticDegreePairs k ↔ 2 * p.1 + 3 * p.2 = k := by
  rw [quarticDegreePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  omega

/-- For the binary quartic there are at most as many monomials of degree `k` and weight `0` as of
weight `2`, plus the number of pairs `(a, b)` with `2a + 3b = k`. -/
theorem card_binaryExponents_four_le (k : ℕ) :
    (binaryExponents 4 k 0).card ≤
      (binaryExponents 4 k 2).card + (quarticDegreePairs k).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := binaryExponents 4 k 0) (fun v ↦ v 1 ≠ 0),
    ← Finset.card_filter_add_card_filter_not (s := binaryExponents 4 k 2) (fun v ↦ v 0 ≠ 0),
    ← Finset.card_filter_add_card_filter_not
      (s := (binaryExponents 4 k 0).filter fun v ↦ ¬ v 1 ≠ 0) (fun v ↦ v 2 ≠ 0)]
  have i1 : ((binaryExponents 4 k 0).filter fun v ↦ v 1 ≠ 0).card ≤
      ((binaryExponents 4 k 2).filter fun v ↦ v 0 ≠ 0).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ ![v 0 + 1, v 1 - 1, v 2, v 3, v 4])
      (fun v hv ↦ ?_) (fun v hv w hw hvw ↦ ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_binaryExponents_four] at hv ⊢
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      omega
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_binaryExponents_four] at hv hw
      have := congrFun hvw
      have e0 := this 0
      have e1 := this 1
      have e2 := this 2
      have e3 := this 3
      have e4 := this 4
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons] at e0 e1 e2 e3 e4
      exact fin_five_ext (by omega) (by omega) e2 e3 e4
  have i2 : (((binaryExponents 4 k 0).filter fun v ↦ ¬ v 1 ≠ 0).filter fun v ↦ v 2 ≠ 0).card ≤
      ((binaryExponents 4 k 2).filter fun v ↦ ¬ v 0 ≠ 0).card := by
    refine Finset.card_le_card_of_injOn
      (fun v ↦ ![0, k - (v 2 - 1) - v 4 - v 3 / 2, v 2 - 1, v 4, v 3 / 2])
      (fun v hv ↦ ?_) (fun v hv w hw hvw ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
        mem_binaryExponents_four] at hv ⊢
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      omega
    · simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
        mem_binaryExponents_four] at hv hw
      have := congrFun hvw
      have e2 := this 2
      have e3 := this 3
      have e4 := this 4
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons] at e2 e3 e4
      exact fin_five_ext (by omega) (by omega) (by omega) (by omega) (by omega)
  have i3 : (((binaryExponents 4 k 0).filter fun v ↦ ¬ v 1 ≠ 0).filter fun v ↦ ¬ v 2 ≠ 0).card ≤
      (quarticDegreePairs k).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ (v 4, v 3 / 2)) (fun v hv ↦ ?_)
      (fun v hv w hw hvw ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
        mem_binaryExponents_four] at hv
      rw [Finset.mem_coe, mem_quarticDegreePairs]
      dsimp only
      omega
    · simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
        mem_binaryExponents_four] at hv hw
      simp only [Prod.mk.injEq] at hvw
      exact fin_five_ext (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-! ### The invariants `i` and `j` -/

/-- The raising derivation on the coefficients of the binary quartic. -/
private theorem binaryRaise_four :
    binaryRaise K 4 (binaryCoeff K 4 0) = 0 ∧
      binaryRaise K 4 (binaryCoeff K 4 1) = (4 : K) • binaryCoeff K 4 0 ∧
      binaryRaise K 4 (binaryCoeff K 4 2) = (3 : K) • binaryCoeff K 4 1 ∧
      binaryRaise K 4 (binaryCoeff K 4 3) = (2 : K) • binaryCoeff K 4 2 ∧
      binaryRaise K 4 (binaryCoeff K 4 4) = binaryCoeff K 4 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [binaryCoeff_eq_binaryCoeffInt, binaryRaise_binaryCoeffInt,
      binaryCoeffInt_of_not_mem K 4 (by simp), smul_zero]
  all_goals
    rw [binaryCoeff_eq_binaryCoeffInt, binaryRaise_binaryCoeffInt, binaryCoeff_eq_binaryCoeffInt]
    norm_num

/-- The lowering derivation on the coefficients of the binary quartic. -/
private theorem binaryLower_four :
    binaryLower K 4 (binaryCoeff K 4 0) = binaryCoeff K 4 1 ∧
      binaryLower K 4 (binaryCoeff K 4 1) = (2 : K) • binaryCoeff K 4 2 ∧
      binaryLower K 4 (binaryCoeff K 4 2) = (3 : K) • binaryCoeff K 4 3 ∧
      binaryLower K 4 (binaryCoeff K 4 3) = (4 : K) • binaryCoeff K 4 4 ∧
      binaryLower K 4 (binaryCoeff K 4 4) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  pick_goal 5
  · rw [binaryCoeff_eq_binaryCoeffInt, binaryLower_binaryCoeffInt,
      binaryCoeffInt_of_not_mem K 4 (by simp), smul_zero]
  all_goals
    rw [binaryCoeff_eq_binaryCoeffInt, binaryLower_binaryCoeffInt, binaryCoeff_eq_binaryCoeffInt]
    norm_num

/-- The invariant `i` of the binary quartic is an invariant. -/
theorem binaryQuarticI_mem_formInvariants [CharZero K] :
    binaryQuarticI K ∈ formInvariants K 2 4 := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := binaryRaise_four K
  obtain ⟨l0, l1, l2, l3, l4⟩ := binaryLower_four K
  rw [mem_formInvariants_two_iff, binaryQuarticI_def]
  constructor
  · simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, r0, r1, r2, r3, r4,
      smul_eq_mul, Derivation.map_ofNat, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  · simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, l0, l1, l2, l3, l4,
      smul_eq_mul, Derivation.map_ofNat, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring

/-- The invariant `j` of the binary quartic is an invariant. -/
theorem binaryQuarticJ_mem_formInvariants [CharZero K] :
    binaryQuarticJ K ∈ formInvariants K 2 4 := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := binaryRaise_four K
  obtain ⟨l0, l1, l2, l3, l4⟩ := binaryLower_four K
  rw [mem_formInvariants_two_iff, binaryQuarticJ_def]
  constructor
  · simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, r0, r1, r2, r3, r4,
      smul_eq_mul, Derivation.map_ofNat, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  · simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, l0, l1, l2, l3, l4,
      smul_eq_mul, Derivation.map_ofNat, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring

/-- The coefficient variables of the binary quartic are homogeneous of degree `1`. -/
private theorem isHomogeneous_binaryCoeff_four (i : Fin 5) :
    (binaryCoeff K 4 i).IsHomogeneous 1 := by
  rw [binaryCoeff_def]
  exact isHomogeneous_X K _

/-- The invariant `i` of the binary quartic is homogeneous of degree `2`. -/
theorem isHomogeneous_binaryQuarticI : (binaryQuarticI K).IsHomogeneous 2 := by
  have hX := isHomogeneous_binaryCoeff_four K
  rw [binaryQuarticI_def]
  exact ((((isHomogeneous_ofNat K 12).mul (hX 0)).mul (hX 4)).sub
    (((isHomogeneous_ofNat K 3).mul (hX 1)).mul (hX 3))).add ((hX 2).pow 2)

/-- The invariant `j` of the binary quartic is homogeneous of degree `3`. -/
theorem isHomogeneous_binaryQuarticJ : (binaryQuarticJ K).IsHomogeneous 3 := by
  have hX := isHomogeneous_binaryCoeff_four K
  rw [binaryQuarticJ_def]
  exact (((((((isHomogeneous_ofNat K 72).mul (hX 0)).mul (hX 2)).mul (hX 4)).add
    ((((isHomogeneous_ofNat K 9).mul (hX 1)).mul (hX 2)).mul (hX 3))).sub
    (((isHomogeneous_ofNat K 27).mul (hX 0)).mul ((hX 3).pow 2))).sub
    (((isHomogeneous_ofNat K 27).mul (hX 4)).mul ((hX 1).pow 2))).sub
    ((isHomogeneous_ofNat K 2).mul ((hX 2).pow 3))

/-- The invariants `i` and `j` of the binary quartic are algebraically independent, so that the
invariants of the binary quartic form a polynomial algebra in two variables. Olver,
Definition 2.41, p. 39. -/
theorem algebraicIndependent_binaryQuartic [CharZero K] :
    AlgebraicIndependent K ![binaryQuarticI K, binaryQuarticJ K] := by
  let f : ℕ → MvPolynomial (Fin 2) K := fun k ↦
    if k = 1 then 1 else if k = 3 then -(X 0 * C 3⁻¹) else if k = 4 then -(X 1 * C 27⁻¹) else 0
  let ψ : MvPolynomial (FormIndex 2 4) K →ₐ[K] MvPolynomial (Fin 2) K := aeval fun e ↦ f (e.1 1)
  have hψ (k : Fin 5) : ψ (binaryCoeff K 4 k) = f k := by
    rw [binaryCoeff_def, aeval_X, binaryIndex_apply_one]
  have g0 : ψ (binaryCoeff K 4 0) = 0 := (hψ 0).trans (by simp [f])
  have g1 : ψ (binaryCoeff K 4 1) = 1 := (hψ 1).trans (by simp [f])
  have g2 : ψ (binaryCoeff K 4 2) = 0 := (hψ 2).trans (by simp [f])
  have g3 : ψ (binaryCoeff K 4 3) = -(X 0 * C 3⁻¹) := (hψ 3).trans (by simp [f])
  have g4 : ψ (binaryCoeff K 4 4) = -(X 1 * C 27⁻¹) := (hψ 4).trans (by simp [f])
  have h3 : (3 : MvPolynomial (Fin 2) K) * C 3⁻¹ = 1 := by
    rw [← map_ofNat C 3, ← C_mul, mul_inv_cancel₀ (by norm_num), C_1]
  have h27 : (27 : MvPolynomial (Fin 2) K) * C 27⁻¹ = 1 := by
    rw [← map_ofNat C 27, ← C_mul, mul_inv_cancel₀ (by norm_num), C_1]
  refine AlgebraicIndependent.of_comp ψ ?_
  have hcomp : ψ ∘ ![binaryQuarticI K, binaryQuarticJ K] = X := by
    funext i
    fin_cases i
    · simp only [binaryQuarticI_def, Fin.zero_eta, Fin.isValue, Function.comp_apply,
        Matrix.cons_val_zero, map_add, map_sub, map_mul, map_ofNat, map_pow, g0, g1, g2, g3, g4]
      linear_combination X 0 * h3
    · simp only [binaryQuarticJ_def, Fin.mk_one, Fin.isValue, Function.comp_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_sub, map_mul, map_ofNat,
        map_pow, g0, g1, g2, g3, g4]
      linear_combination X 1 * h27
  rw [hcomp]
  exact algebraicIndependent_X _ _

/-- The products `iᵃ jᵇ` of the invariants `i` and `j` of the binary quartic are linearly
independent. -/
theorem linearIndependent_binaryQuarticI_pow_mul [CharZero K] :
    LinearIndependent K fun p : ℕ × ℕ ↦ binaryQuarticI K ^ p.1 * binaryQuarticJ K ^ p.2 := by
  have hinj : Function.Injective fun p : ℕ × ℕ ↦
      Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 := by
    intro p q h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Fin.isValue,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero, zero_add] at h0 h1
    exact Prod.ext h0 h1
  have h := ((basisMonomials (Fin 2) K).linearIndependent.comp _ hinj).map'
    (aeval ![binaryQuarticI K, binaryQuarticJ K]).toLinearMap
    (LinearMap.ker_eq_bot.2 (algebraicIndependent_binaryQuartic K))
  convert h using 1
  funext p
  have hm : monomial (Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2) (1 : K) =
      X 0 ^ p.1 * X 1 ^ p.2 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  simp [hm]

/-- Over a field of characteristic `0`, the invariants of degree `k` of the binary quartic form a
space of dimension at most the number of pairs `(a, b)` with `2a + 3b = k`. -/
theorem finrank_binaryInvariantsOfDegree_four_le [CharZero K] (k : ℕ) :
    finrank K (binaryInvariantsOfDegree K 4 k) ≤ (quarticDegreePairs k).card := by
  have h := finrank_binaryInvariantsOfDegree_add_card K 4 k
  have := card_binaryExponents_four_le k
  omega

/-- Over a field of characteristic `0`, the invariants of the binary quartic are the polynomials in
`i` and `j`. -/
theorem formInvariants_two_four_eq [CharZero K] :
    formInvariants K 2 4 = Algebra.adjoin K {binaryQuarticI K, binaryQuarticJ K} := by
  have hI := binaryQuarticI_mem_formInvariants K
  have hJ := binaryQuarticJ_mem_formInvariants K
  refine le_antisymm (formInvariants_two_le K 4 fun k ↦ ?_)
    (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hI, Set.singleton_subset_iff.2 hJ⟩))
  let f : quarticDegreePairs k → MvPolynomial (FormIndex 2 4) K :=
    fun p ↦ binaryQuarticI K ^ p.1.1 * binaryQuarticJ K ^ p.1.2
  have hf : LinearIndependent K f :=
    (linearIndependent_binaryQuarticI_pow_mul K).comp _ Subtype.val_injective
  have hmem (p : quarticDegreePairs k) : f p ∈ binaryInvariantsOfDegree K 4 k := by
    refine Submodule.mem_inf.2 ⟨(Subalgebra.mem_toSubmodule _).2 (mul_mem (pow_mem hI _)
      (pow_mem hJ _)), (mem_homogeneousSubmodule _ _).2 ?_⟩
    have := ((isHomogeneous_binaryQuarticI K).pow p.1.1).mul
      ((isHomogeneous_binaryQuarticJ K).pow p.1.2)
    rwa [← mem_quarticDegreePairs.1 p.2]
  refine (binaryInvariantsOfDegree_le_span K 4 hf hmem ?_).trans (Submodule.span_le.2 ?_)
  · rw [Fintype.card_coe]
    exact finrank_binaryInvariantsOfDegree_four_le K k
  · rintro _ ⟨p, rfl⟩
    exact Subalgebra.mul_mem _ (pow_mem (Algebra.subset_adjoin (by simp)) _)
      (pow_mem (Algebra.subset_adjoin (by simp)) _)

end POLY
