/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Groebner.MonomialCount
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Finsupp
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Growth of the number of monomials outside a monomial ideal

Let `A` be a finite set of exponents in finitely many variables, and suppose that every set `T`
of variables such that no `a ∈ A` is supported in `T` has at most `D` elements. Then the number
of monomials of degree `s` divisible by no `xᵃ`, `a ∈ A`, is at most a constant times
`(s + D - 1 choose D - 1)`. Indeed, if every entry of every `a ∈ A` is less than `N`, then for a
monomial `xᶜ` outside the ideal the variables `xᵢ` with `cᵢ ≥ N` form such a set `T`; and the
exponents `c` with `cᵢ < N` off `T` number at most `N ^ n (s + |T| - 1 choose |T| - 1)`.

Together with a lower bound of the same shape this pins down the degree of the polynomial that
eventually agrees with the count: a polynomial that is eventually nonnegative and bounded by
another one at the natural numbers has at most its degree.

## Main results

* `POLY.Finsupp.exists_avoidCount_le`: the upper bound.
* `POLY.Polynomial.natDegree_le_of_eventually_le`: comparison of degrees from comparison of
  values.
-/

public section

open Filter Finset

namespace POLY

namespace Finsupp

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
/-- The number of exponents of degree `r ≥ 1` supported in a set `T` of at most `D` variables is
at most `(D + s - 1 choose s)` for `s ≥ r`. -/
theorem card_finsuppAntidiag_le_choose {T : Finset σ} {D r s : ℕ} (hT : #T ≤ D) (hr : 0 < r)
    (hrs : r ≤ s) : #(T.finsuppAntidiag r) ≤ (D + s - 1).choose s := by
  rw [card_finsuppAntidiag_nat_eq_choose]
  rcases Nat.eq_zero_or_pos #T with h | h
  · rw [h, zero_add, Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  · calc (#T + r - 1).choose r ≤ (D + r - 1).choose r := Nat.choose_le_choose r (by omega)
      _ = (D + r - 1).choose (D - 1) := Nat.choose_symm_of_eq_add (by omega)
      _ ≤ (D + s - 1).choose (D - 1) := Nat.choose_le_choose _ (by omega)
      _ = (D + s - 1).choose s := (Nat.choose_symm_of_eq_add (by omega)).symm

/-- **Upper bound for the number of monomials outside a monomial ideal.** If every set of
variables supporting no member of `A` has at most `D` elements, then for large `s` the number of
monomials of degree `s` divisible by no `xᵃ`, `a ∈ A`, is at most `K (D + s - 1 choose s)` for a
constant `K`. -/
theorem exists_avoidCount_le (A : Finset (σ →₀ ℕ)) {D : ℕ}
    (hD : ∀ T : Finset σ, (∀ a ∈ A, ¬ (a.support ⊆ T)) → #T ≤ D) :
    ∃ K s₀ : ℕ, ∀ s, s₀ ≤ s → avoidCount A s ≤ K * (D + s - 1).choose s := by
  set N := ∑ a ∈ A, a.degree + 1
  have hN (a : σ →₀ ℕ) (ha : a ∈ A) (i : σ) : a i < N := by
    have h1 : a i ≤ a.degree := by
      rw [_root_.Finsupp.degree_eq_sum]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have h2 : a.degree ≤ ∑ a ∈ A, a.degree := single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
    omega
  set box := (univ : Finset σ).finsupp fun _ ↦ range N
  have hbox (u : σ →₀ ℕ) (hu : u ∈ box) : u.degree ≤ Fintype.card σ * N := by
    rw [mem_finsupp_iff] at hu
    rw [_root_.Finsupp.degree_eq_sum, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun i hi ↦ (mem_range.1 (hu.2 i hi)).le
  refine ⟨2 ^ Fintype.card σ * #box, Fintype.card σ * N + 1, fun s hs ↦ ?_⟩
  set 𝒯 := (univ : Finset σ).powerset.filter (#· ≤ D)
  set S := fun T : Finset σ ↦
    box.biUnion fun u ↦ (T.finsuppAntidiag (s - u.degree)).image (u + ·)
  have hsub : {c ∈ (univ : Finset σ).finsuppAntidiag s | ∀ a ∈ A, ¬ a ≤ c} ⊆ 𝒯.biUnion S := by
    intro c hc
    rw [mem_filter, mem_univ_finsuppAntidiag] at hc
    set T := (univ : Finset σ).filter fun i ↦ N ≤ c i
    have hT : ∀ a ∈ A, ¬ a.support ⊆ T := fun a ha hsupp ↦ hc.2 a ha fun i ↦ by
      by_cases hi : i ∈ a.support
      · have h1 := (mem_filter.1 (hsupp hi)).2
        have h2 := hN a ha i
        omega
      · rw [_root_.Finsupp.notMem_support_iff.1 hi]
        exact Nat.zero_le _
    have hsplit := _root_.Finsupp.filter_add_filter_not c (· ∈ T)
    have hdeg := congrArg _root_.Finsupp.degree hsplit
    rw [map_add] at hdeg
    refine mem_biUnion.2 ⟨T, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hD T hT⟩,
      mem_biUnion.2 ⟨c.filter (· ∉ T), ?_, mem_image.2 ⟨c.filter (· ∈ T), ?_, ?_⟩⟩⟩
    · rw [mem_finsupp_iff]
      refine ⟨subset_univ _, fun i _ ↦ ?_⟩
      rw [mem_range, _root_.Finsupp.filter_apply]
      by_cases h : i ∈ T
      · simp only [h, not_true_eq_false, ↓reduceIte]
        omega
      · simp only [h, not_false_eq_true, ↓reduceIte]
        simpa [T] using h
    · rw [mem_finsuppAntidiag]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · have : T.sum (c.filter (· ∈ T)) = (c.filter (· ∈ T)).degree := by
          rw [_root_.Finsupp.degree_eq_sum]
          refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
          simp [hi]
        omega
      · rw [_root_.Finsupp.mem_support_iff, _root_.Finsupp.filter_apply] at hi
        by_contra h
        exact hi (by simp [h])
    · rw [add_comm]
      exact hsplit
  calc avoidCount A s ≤ #(𝒯.biUnion S) := by
        rw [avoidCount_def]
        exact card_le_card hsub
    _ ≤ ∑ T ∈ 𝒯, #(S T) := card_biUnion_le
    _ ≤ ∑ _T ∈ 𝒯, #box * (D + s - 1).choose s := by
        refine sum_le_sum fun T hT ↦ card_biUnion_le.trans ?_
        rw [← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun u hu ↦ card_image_le.trans ?_
        have := hbox u hu
        exact card_finsuppAntidiag_le_choose (mem_filter.1 hT).2 (by omega) (by omega)
    _ ≤ 2 ^ Fintype.card σ * #box * (D + s - 1).choose s := by
        rw [sum_const, smul_eq_mul, ← mul_assoc]
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        exact (card_filter_le _ _).trans (by rw [card_powerset, card_univ])

end Finsupp

namespace Polynomial

open _root_.Polynomial

/-- **Comparing degrees through values.** If `P` is eventually nonnegative and eventually at
most `Q` at the natural numbers, then `deg P ≤ deg Q`. -/
theorem natDegree_le_of_eventually_le {P Q : Polynomial ℚ}
    (h0 : ∀ᶠ s : ℕ in atTop, 0 ≤ P.eval (s : ℚ))
    (h : ∀ᶠ s : ℕ in atTop, P.eval (s : ℚ) ≤ Q.eval (s : ℚ)) : P.natDegree ≤ Q.natDegree := by
  by_contra hlt
  rw [not_le] at hlt
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hlt
  have hPdeg : 0 < P.degree := natDegree_pos_iff_degree_pos.1 (by omega)
  have hQP : Q.degree < P.degree := degree_lt_degree hlt
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.2 hP0) with hneg | hpos
  · have h2 := (tendsto_atBot_of_leadingCoeff_nonpos (P := P) hPdeg hneg.le).comp
      tendsto_natCast_atTop_atTop
    obtain ⟨s, hs1, hs2⟩ := ((h2.eventually (eventually_lt_atBot 0)).and h0).exists
    simp only [Function.comp_apply] at hs1
    linarith
  · have hdeg : 0 < (Q - P).degree := by rwa [degree_sub_eq_right_of_degree_lt hQP]
    have hlc : (Q - P).leadingCoeff ≤ 0 := by
      rw [leadingCoeff_sub_of_degree_lt' hQP]
      linarith
    have h2 := (tendsto_atBot_of_leadingCoeff_nonpos (P := Q - P) hdeg hlc).comp
      tendsto_natCast_atTop_atTop
    obtain ⟨s, hs1, hs2⟩ := ((h2.eventually (eventually_lt_atBot 0)).and h).exists
    simp only [Function.comp_apply, eval_sub] at hs1
    linarith

end Polynomial

end POLY
