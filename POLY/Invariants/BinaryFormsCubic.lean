/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Invariants.BinaryFormsQuadratic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The invariants of the binary cubic

By the identity `dim (invariants of degree k) + dim V_k(2) = dim V_k(0)`
(`POLY.finrank_binaryInvariantsOfDegree_add`), an upper bound on the dimension of the invariants
of degree `k` follows from a comparison of the monomials of degree `k` and weights `0` and `2`.
A monomial `∏ᵢ aᵢ^vᵢ` of degree `k` in the coefficients of a binary form of degree `d` is recorded
by its exponent vector `v : Fin (d + 1) → ℕ`, with `∑ᵢ vᵢ = k`; its weight is
`d k - 2 ∑ᵢ i vᵢ` (`POLY.card_filter_binaryWeightOf_eq_card_binaryExponents`).

For the binary cubic, the monomials of weight `0` with `v₁ > 0` go injectively to the monomials
of weight `2` with `v₀ > 0` by `aᵢ ↦ a₀ a₁⁻¹ aᵢ`; those with `v₁ = 0 < v₃` go injectively to the
monomials of weight `2` with `v₀ = 0`; and there is at most one with `v₁ = v₃ = 0`, namely
`a₀^(k/4) a₂^(3k/4)`, and only when `4 ∣ k`. Hence the invariants of degree `k` form a space of
dimension at most `1`, and `0` unless `4 ∣ k`, and the power `Δ^(k/4)` of the discriminant spans
it.

## Main results

* `POLY.card_filter_binaryWeightOf_eq_card_binaryExponents`: monomials by exponent vectors.
* `POLY.binaryInvariantsOfDegree_le_span`: invariants of degree `k` are spanned by enough linearly
  independent invariants of degree `k`.
* `POLY.binaryDiscriminantCubic_mem_formInvariants`: the discriminant is an invariant.
* `POLY.finrank_binaryInvariantsOfDegree_three_le`: the dimension bound.
* `POLY.formInvariants_two_three_eq`: the invariants of the binary cubic are the polynomials in
  the discriminant.

## References

* P. J. Olver, *Classical Invariant Theory*, Definition 2.41, p. 39.
-/

public section

open MvPolynomial Module

namespace POLY

variable (K : Type*) [Field K] (d : ℕ)

/-! ### Monomials by exponent vectors -/

/-- A monomial in the coefficients of a binary form of degree `d` as its exponent vector, indexed
by the exponent of `y` in the corresponding coefficient. -/
noncomputable def binaryExponentEquiv : (FormIndex 2 d →₀ ℕ) ≃ (Fin (d + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.arrowCongr (binaryIndexEquiv d).symm (Equiv.refl ℕ))

/-- The exponent vector of a monomial lists the exponents of `a₀, …, a_d`. -/
@[simp]
theorem binaryExponentEquiv_apply (s : FormIndex 2 d →₀ ℕ) (i : Fin (d + 1)) :
    binaryExponentEquiv d s i = s (binaryIndex d i) := by
  simp [binaryExponentEquiv, Equiv.arrowCongr_apply]

/-- The exponent vectors of the monomials of degree `k` and weight `w` in the coefficients of a
binary form of degree `d`. -/
noncomputable def binaryExponents (k : ℕ) (w : ℤ) : Finset (Fin (d + 1) → ℕ) :=
  (Fintype.piFinset fun _ ↦ Finset.range (k + 1)).filter fun v ↦
    ∑ i, v i = k ∧ ((d * k : ℕ) : ℤ) - 2 * ∑ i : Fin (d + 1), ((i : ℕ) : ℤ) * v i = w

variable {d} in
/-- Membership in the exponent vectors of degree `k` and weight `w`. -/
theorem mem_binaryExponents {k : ℕ} {w : ℤ} {v : Fin (d + 1) → ℕ} :
    v ∈ binaryExponents d k w ↔
      ∑ i, v i = k ∧ ((d * k : ℕ) : ℤ) - 2 * ∑ i : Fin (d + 1), ((i : ℕ) : ℤ) * v i = w := by
  rw [binaryExponents, Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  rintro ⟨hk, -⟩ i
  rw [Finset.mem_range, Nat.lt_succ_iff, ← hk]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (v j)) (Finset.mem_univ i)

/-- The monomials of degree `k` and weight `w` correspond to their exponent vectors. -/
theorem card_filter_binaryWeightOf_eq_card_binaryExponents (k : ℕ) (w : ℤ) :
    ((Finset.univ.finsuppAntidiag k).filter fun s ↦ binaryWeightOf d s = w).card =
      (binaryExponents d k w).card := by
  refine Finset.card_equiv (binaryExponentEquiv d) fun s ↦ ?_
  have hsum : ∑ i, binaryExponentEquiv d s i = ∑ e, s e := by
    simp only [binaryExponentEquiv_apply]
    simpa only [binaryIndexEquiv_apply] using (binaryIndexEquiv d).sum_comp fun e ↦ s e
  have hN : (binaryIndexSum d s : ℤ) =
      ∑ i : Fin (d + 1), ((i : ℕ) : ℤ) * binaryExponentEquiv d s i := by
    rw [binaryIndexSum_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
      ← (binaryIndexEquiv d).sum_comp]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [binaryIndexEquiv_apply, binaryIndex_apply_one, binaryExponentEquiv_apply, mul_comm]
  rw [Finset.mem_filter, Finset.mem_finsuppAntidiag, mem_binaryExponents, hsum, ← hN]
  simp only [Finset.subset_univ, and_true]
  refine and_congr_right fun hk ↦ ?_
  rw [binaryWeightOf_eq, Finsupp.degree_eq_sum, hk]
  push_cast
  rfl

/-- The dimension of the invariants of degree `k` is at most the number of monomials of weight
`0` minus the number of monomials of weight `2`. -/
theorem finrank_binaryInvariantsOfDegree_add_card [CharZero K] (k : ℕ) :
    finrank K (binaryInvariantsOfDegree K d k) + (binaryExponents d k 2).card =
      (binaryExponents d k 0).card := by
  have h := finrank_binaryInvariantsOfDegree_add K d k
  have h0 := finrank_eigenspace_binaryWeightOfDegree K d k 0
  have h2 := finrank_eigenspace_binaryWeightOfDegree K d k 2
  rw [Int.cast_zero] at h0
  rw [Int.cast_ofNat] at h2
  rw [h0, h2, card_filter_binaryWeightOf_eq_card_binaryExponents,
    card_filter_binaryWeightOf_eq_card_binaryExponents] at h
  exact h

/-- If the invariants of degree `k` have dimension at most the number of members of a linearly
independent family of invariants of degree `k`, then they are spanned by this family. -/
theorem binaryInvariantsOfDegree_le_span {k : ℕ} {ι : Type*} [Fintype ι]
    {f : ι → MvPolynomial (FormIndex 2 d) K} (hf : LinearIndependent K f)
    (hmem : ∀ i, f i ∈ binaryInvariantsOfDegree K d k)
    (hcard : finrank K (binaryInvariantsOfDegree K d k) ≤ Fintype.card ι) :
    binaryInvariantsOfDegree K d k ≤ Submodule.span K (Set.range f) := by
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).ge
  · rintro _ ⟨i, rfl⟩
    exact hmem i
  · rwa [finrank_span_eq_card hf]

/-! ### The binary cubic -/

/-- The exponent vectors of the monomials of degree `k` and weight `w` of the binary cubic. -/
theorem mem_binaryExponents_three {k : ℕ} {w : ℤ} {v : Fin (3 + 1) → ℕ} :
    v ∈ binaryExponents 3 k w ↔
      v 0 + v 1 + v 2 + v 3 = k ∧ 3 * (k : ℤ) - 2 * (v 1 + 2 * v 2 + 3 * v 3) = w := by
  rw [mem_binaryExponents]
  have h3 : (Fin.succ 2 : Fin (3 + 1)) = 3 := rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_succ, Fin.val_zero, h3]
  omega

/-- Two vectors in `ℕ⁴` agreeing in each coordinate are equal. -/
private theorem fin_four_ext {v w : Fin (3 + 1) → ℕ} (h0 : v 0 = w 0) (h1 : v 1 = w 1)
    (h2 : v 2 = w 2) (h3 : v 3 = w 3) : v = w := by
  funext i
  fin_cases i <;> assumption

/-- For the binary cubic there are at most as many monomials of degree `k` and weight `0` as of
weight `2`, plus one when `4 ∣ k`. -/
theorem card_binaryExponents_three_le (k : ℕ) :
    (binaryExponents 3 k 0).card ≤ (binaryExponents 3 k 2).card + if 4 ∣ k then 1 else 0 := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := binaryExponents 3 k 0) (fun v ↦ v 1 ≠ 0),
    ← Finset.card_filter_add_card_filter_not (s := binaryExponents 3 k 2) (fun v ↦ v 0 ≠ 0),
    ← Finset.card_filter_add_card_filter_not
      (s := (binaryExponents 3 k 0).filter fun v ↦ ¬ v 1 ≠ 0) (fun v ↦ v 3 ≠ 0)]
  have i1 : ((binaryExponents 3 k 0).filter fun v ↦ v 1 ≠ 0).card ≤
      ((binaryExponents 3 k 2).filter fun v ↦ v 0 ≠ 0).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ ![v 0 + 1, v 1 - 1, v 2, v 3])
      (fun v hv ↦ ?_) (fun v hv w hw hvw ↦ ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq,
        mem_binaryExponents_three] at hv ⊢
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      omega
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq,
        mem_binaryExponents_three] at hv hw
      have := congrFun hvw
      have e0 := this 0
      have e1 := this 1
      have e2 := this 2
      have e3 := this 3
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3
      exact fin_four_ext (by omega) (by omega) e2 e3
  have i2 : (((binaryExponents 3 k 0).filter fun v ↦ ¬ v 1 ≠ 0).filter fun v ↦ v 3 ≠ 0).card ≤
      ((binaryExponents 3 k 2).filter fun v ↦ ¬ v 0 ≠ 0).card := by
    refine Finset.card_le_card_of_injOn
      (fun v ↦ ![0, k / 2 + 1 + (k / 2 - v 3) / 2, v 3 - 1, (k / 2 - v 3) / 2])
      (fun v hv ↦ ?_) (fun v hv w hw hvw ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
        mem_binaryExponents_three] at hv ⊢
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      omega
    · simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
        mem_binaryExponents_three] at hv hw
      have e2 := congrFun hvw 2
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e2
      exact fin_four_ext (by omega) (by omega) (by omega) (by omega)
  have i3 : (((binaryExponents 3 k 0).filter fun v ↦ ¬ v 1 ≠ 0).filter fun v ↦ ¬ v 3 ≠ 0).card ≤
      if 4 ∣ k then 1 else 0 := by
    split_ifs with hk
    · refine Finset.card_le_one.2 fun v hv w hw ↦ ?_
      simp only [Finset.mem_filter, mem_binaryExponents_three] at hv hw
      exact fin_four_ext (by omega) (by omega) (by omega) (by omega)
    · refine Nat.le_zero.2 (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v hv ↦ ?_))
      simp only [Finset.mem_filter, mem_binaryExponents_three] at hv
      omega
  omega

/-- The raising derivation on the coefficients of the binary cubic. -/
private theorem binaryRaise_three :
    binaryRaise K 3 (binaryCoeff K 3 0) = 0 ∧
      binaryRaise K 3 (binaryCoeff K 3 1) = (3 : K) • binaryCoeff K 3 0 ∧
      binaryRaise K 3 (binaryCoeff K 3 2) = (2 : K) • binaryCoeff K 3 1 ∧
      binaryRaise K 3 (binaryCoeff K 3 3) = binaryCoeff K 3 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [binaryCoeff_eq_binaryCoeffInt, binaryRaise_binaryCoeffInt,
      binaryCoeffInt_of_not_mem K 3 (by simp), smul_zero]
  all_goals
    rw [binaryCoeff_eq_binaryCoeffInt, binaryRaise_binaryCoeffInt, binaryCoeff_eq_binaryCoeffInt]
    norm_num

/-- The lowering derivation on the coefficients of the binary cubic. -/
private theorem binaryLower_three :
    binaryLower K 3 (binaryCoeff K 3 0) = binaryCoeff K 3 1 ∧
      binaryLower K 3 (binaryCoeff K 3 1) = (2 : K) • binaryCoeff K 3 2 ∧
      binaryLower K 3 (binaryCoeff K 3 2) = (3 : K) • binaryCoeff K 3 3 ∧
      binaryLower K 3 (binaryCoeff K 3 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 4
  · rw [binaryCoeff_eq_binaryCoeffInt, binaryLower_binaryCoeffInt,
      binaryCoeffInt_of_not_mem K 3 (by simp), smul_zero]
  all_goals
    rw [binaryCoeff_eq_binaryCoeffInt, binaryLower_binaryCoeffInt, binaryCoeff_eq_binaryCoeffInt]
    norm_num

/-- The discriminant of the binary cubic is an invariant. -/
theorem binaryDiscriminantCubic_mem_formInvariants [CharZero K] :
    binaryDiscriminantCubic K ∈ formInvariants K 2 3 := by
  obtain ⟨r0, r1, r2, r3⟩ := binaryRaise_three K
  obtain ⟨l0, l1, l2, l3⟩ := binaryLower_three K
  rw [mem_formInvariants_two_iff, binaryDiscriminantCubic_def]
  constructor
  · simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, r0, r1, r2, r3,
      smul_eq_mul, Derivation.map_ofNat, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  · simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, l0, l1, l2, l3,
      smul_eq_mul, Derivation.map_ofNat, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring

/-- A numeral is a homogeneous polynomial of degree `0`. -/
theorem isHomogeneous_ofNat {σ : Type*} (m : ℕ) [m.AtLeastTwo] :
    (OfNat.ofNat m : MvPolynomial σ K).IsHomogeneous 0 := by
  rw [← map_ofNat C]
  exact isHomogeneous_C _ _

/-- The discriminant of the binary cubic is homogeneous of degree `4`. -/
theorem isHomogeneous_binaryDiscriminantCubic :
    (binaryDiscriminantCubic K).IsHomogeneous 4 := by
  have hX (i : Fin 4) : (binaryCoeff K 3 i).IsHomogeneous 1 := by
    rw [binaryCoeff_def]
    exact isHomogeneous_X K _
  rw [binaryDiscriminantCubic_def]
  exact (((((hX 1).pow 2).mul ((hX 2).pow 2)).sub
    (((isHomogeneous_ofNat K 4).mul (hX 0)).mul ((hX 2).pow 3))).sub
    (((isHomogeneous_ofNat K 4).mul ((hX 1).pow 3)).mul (hX 3))).sub
    (((isHomogeneous_ofNat K 27).mul ((hX 0).pow 2)).mul ((hX 3).pow 2)) |>.add
    ((((isHomogeneous_ofNat K 18).mul (hX 0)).mul (hX 1)).mul (hX 2) |>.mul (hX 3))

/-- The discriminant of the binary cubic is nonzero. -/
theorem binaryDiscriminantCubic_ne_zero [CharZero K] : binaryDiscriminantCubic K ≠ 0 := by
  intro h
  have := congrArg (eval fun e : FormIndex 2 3 ↦ if e.1 1 = 0 ∨ e.1 1 = 3 then (1 : K) else 0) h
  simp [binaryDiscriminantCubic_def, binaryCoeff_def, binaryIndex_apply_one] at this

/-- Over a field of characteristic `0`, the invariants of degree `k` of the binary cubic form a
space of dimension at most `1`, and `0` unless `4 ∣ k`. -/
theorem finrank_binaryInvariantsOfDegree_three_le [CharZero K] (k : ℕ) :
    finrank K (binaryInvariantsOfDegree K 3 k) ≤ if 4 ∣ k then 1 else 0 := by
  have h := finrank_binaryInvariantsOfDegree_add_card K 3 k
  have := card_binaryExponents_three_le k
  omega

/-- Over a field of characteristic `0`, the invariants of the binary cubic are the polynomials in
the discriminant. -/
theorem formInvariants_two_three_eq [CharZero K] :
    formInvariants K 2 3 = Algebra.adjoin K {binaryDiscriminantCubic K} := by
  refine le_antisymm (formInvariants_two_le K 3 fun k P hP ↦ ?_)
    (Algebra.adjoin_le (Set.singleton_subset_iff.2
      (binaryDiscriminantCubic_mem_formInvariants K)))
  have hle := finrank_binaryInvariantsOfDegree_three_le K k
  split_ifs at hle with hk
  · obtain ⟨m, rfl⟩ := hk
    have hD : binaryDiscriminantCubic K ^ m ∈ binaryInvariantsOfDegree K 3 (4 * m) :=
      ⟨pow_mem (binaryDiscriminantCubic_mem_formInvariants K) m,
        (mem_homogeneousSubmodule _ _).2 ((isHomogeneous_binaryDiscriminantCubic K).pow m)⟩
    have hD0 := pow_ne_zero m (binaryDiscriminantCubic_ne_zero K)
    have h1 : finrank K (binaryInvariantsOfDegree K 3 (4 * m)) = 1 := by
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
