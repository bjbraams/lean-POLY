/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Groebner.ConeDecomposition
import Mathlib.Tactic.Linarith

/-!
# An exact cone decomposition of the polynomial ring

For `q ≥ 1` the polynomial ring `F[x₁, …, x_N]` has a `q`-exact cone decomposition, with exactly
one cone of positive dimension in each degree from `q` to `b - 1` and none beyond, where
`b ≤ (q + 1) ^ 2 ^ N`. Here only the degrees and dimensions of the cones matter, and the
statement is about multisets of pairs with the Hilbert function `N multichoose z` of the
polynomial ring (`POLY.Cone.exists_exact`).

The construction peels off the cones layer by layer, as in Liang's proof of her Lemma 34 (after
Mayr and Ritscher). At layer `k` the part of the ring not yet decomposed has the Hilbert function
of `T × F[k variables]` for a finite multiset `T` of degrees, all at most the next free degree
`b`. Pairing the members `t` of `T` with the degrees `b, b + 1, …, b + #T - 1`, the cone
`x^(b + i - t) · F[k variables]` is split off from each, and the rest is
`T' × F[k - 1 variables]` with `T'` the union of the intervals `[t, b + i)`. Thus
`#T' ≤ #T · b + #T (#T - 1) / 2`, and the next free degree `b + #T` is squared at most.

Combined with `POLY.Cone.le_of_hilbertFn_eq`, every `q`-standard family of cones with the
Hilbert function of the polynomial ring has degree at most `(q + 1) ^ 2 ^ N`
(`POLY.Cone.le_pow_of_isStandard`).

## Main results

* `POLY.Cone.exists_exact`: the exact decomposition of the polynomial ring.
* `POLY.Cone.le_pow_of_isStandard`: the degree bound for standard families.

## References

* Y. Liang, *Degree bounds for Gröbner bases of modules*, arXiv:1905.07517 (2020), Lemmas 31–34
  and Corollary 35.
* E. W. Mayr and S. Ritscher, *Dimension-dependent bounds for Gröbner bases of polynomial
  ideals*, J. Symbolic Comput. 49 (2013), 78–94, §3.3.
* T. W. Dubé, *The structure of polynomial ideals and Gröbner bases*, SIAM J. Comput. 19 (1990),
  750–773, §8.
-/

public section

namespace POLY

namespace Cone

/-- One layer of the construction: the cones `(b + i, k + 1)` for `i < #T` and the rest
`T' × F[k variables]` split `T × F[k + 1 variables]`, when all members of `T` are at most `b`. -/
private theorem exists_layer (k b : ℕ) (T : Multiset ℕ) (hT : ∀ t ∈ T, t ≤ b) :
    ∃ T' : Multiset ℕ, (∀ z, (T.map fun t ↦ coneHF t (k + 1) z).sum =
      hilbertFn ((Multiset.range T.card).map fun i ↦ (b + i, k + 1)) z +
        (T'.map fun t ↦ coneHF t k z).sum) ∧ (∀ t ∈ T', t < b + T.card) ∧
      2 * T'.card ≤ T.card * (2 * b + T.card) := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons t T ih =>
    obtain ⟨T', hf, hlt, hcard⟩ := ih fun t' ht' ↦ hT t' (Multiset.mem_cons_of_mem ht')
    have htb : t ≤ b := hT t (Multiset.mem_cons_self t T)
    refine ⟨T' + (Finset.Ico t (b + T.card)).val, fun z ↦ ?_, fun t' ht' ↦ ?_, ?_⟩
    · simp only [Multiset.card_cons, Multiset.range_succ, Multiset.map_cons, hilbertFn_cons,
        Multiset.sum_cons, Multiset.map_add, Multiset.sum_add]
      rw [hf z, coneHF_eq_add_sum (show t ≤ b + T.card by omega), Finset.sum_eq_multiset_sum]
      ring
    · rw [Multiset.card_cons]
      rcases Multiset.mem_add.1 ht' with h | h
      · have := hlt t' h
        omega
      · have := Finset.mem_Ico.1 (Finset.mem_def.2 h)
        omega
    · rw [Multiset.card_add, Multiset.card_cons, Finset.card_val, Nat.card_Ico]
      have : (T.card + 1) * (2 * b + (T.card + 1)) =
          T.card * (2 * b + T.card) + 2 * b + 2 * T.card + 1 := by ring
      omega

/-- The cones `(b + i, k)` for `i < s` have pairwise distinct degrees. -/
private theorem card_filter_range_le_one (b k s a : ℕ) :
    (((Multiset.range s).map fun i ↦ (b + i, k)).filter fun C ↦ C.1 = a).card ≤ 1 := by
  rw [Multiset.filter_map, Multiset.card_map]
  have hle : (Multiset.range s).filter (fun i ↦ b + i = a) ≤ {a - b} := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_filter]
    split_ifs with hx
    · have hx' : b + x = a := hx
      rw [Multiset.count_singleton, ite_eq_left (by omega)]
      exact Multiset.nodup_iff_count_le_one.1 (Multiset.nodup_range s) x
    · exact Nat.zero_le _
  simpa using Multiset.card_le_card hle

/-- The state of the construction after `j` layers: cones `P` of dimension greater than `N - j`,
one in each degree from `q` to `b - 1`, and the rest `T × F[N - j variables]`. -/
private theorem exists_level (q N : ℕ) (hq : 1 ≤ q) : ∀ j ≤ N, ∃ (b : ℕ) (T : Multiset ℕ)
    (P : Multiset (ℕ × ℕ)),
    (∀ z, N.multichoose z = hilbertFn P z + (T.map fun t ↦ coneHF t (N - j) z).sum) ∧
    IsStandard q P ∧ (∀ C ∈ P, N - j < C.2 ∧ q ≤ C.1 ∧ C.1 < b) ∧
    (∀ a, (P.filter fun C ↦ C.1 = a).card ≤ 1) ∧ (∀ a, q ≤ a → a < b → ∃ C ∈ P, C.1 = a) ∧
    (∀ t ∈ T, t ≤ b) ∧ q ≤ b ∧ b + T.card ≤ (q + 1) ^ 2 ^ j := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨q, {0}, 0, fun z ↦ ?_, isStandard_zero q, by simp, by simp, fun a h1 h2 ↦ by omega,
      by simp, le_rfl, by simp⟩
    simp [coneHF_of_le (Nat.zero_le z)]
  | succ j ih =>
    obtain ⟨b, T, P, hf, hP, hdim, huniq, hcover, hTb, hqb, hbound⟩ := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, N - j = k + 1 := ⟨N - j - 1, by omega⟩
    have hk' : N - (j + 1) = k := by omega
    obtain ⟨T', hf', hT'lt, hT'card⟩ := exists_layer k b T hTb
    set new := (Multiset.range T.card).map fun i ↦ (b + i, k + 1) with hnew
    have hmem_new : ∀ C ∈ new, ∃ i < T.card, C = (b + i, k + 1) := by
      intro C hC
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hC
      exact ⟨i, Multiset.mem_range.1 hi, rfl⟩
    refine ⟨b + T.card, T', P + new, fun z ↦ ?_, ?_, ?_, fun a ↦ ?_, fun a h1 h2 ↦ ?_,
      fun t ht ↦ (hT'lt t ht).le, by omega, ?_⟩
    · rw [hf z, hk, hf' z, hk', hilbertFn_add]
      ring
    · intro C hC hpos
      rcases Multiset.mem_add.1 hC with hC | hC
      · obtain ⟨hq', hw⟩ := hP C hC hpos
        refine ⟨hq', fun a ha haC ↦ ?_⟩
        obtain ⟨C', hC', h1, h2⟩ := hw a ha haC
        exact ⟨C', Multiset.mem_add.2 (Or.inl hC'), h1, h2⟩
      · obtain ⟨i, hi, rfl⟩ := hmem_new _ hC
        refine ⟨by simp only; omega, fun a ha haC ↦ ?_⟩
        by_cases hab : a < b
        · obtain ⟨C', hC', rfl⟩ := hcover a ha hab
          exact ⟨C', Multiset.mem_add.2 (Or.inl hC'), rfl, by have := (hdim C' hC').1; omega⟩
        · refine ⟨(b + (a - b), k + 1), Multiset.mem_add.2 (Or.inr ?_), by simp only; omega,
            le_rfl⟩
          exact Multiset.mem_map.2 ⟨a - b, Multiset.mem_range.2 (by simp only at haC; omega), rfl⟩
    · intro C hC
      rcases Multiset.mem_add.1 hC with hC | hC
      · have := hdim C hC
        omega
      · obtain ⟨i, hi, rfl⟩ := hmem_new _ hC
        simp only
        omega
    · rw [Multiset.filter_add, Multiset.card_add]
      by_cases hab : a < b
      · have h0 : new.filter (fun C ↦ C.1 = a) = 0 := by
          refine Multiset.filter_eq_nil.2 fun C hC h ↦ ?_
          obtain ⟨i, -, rfl⟩ := hmem_new C hC
          simp only at h
          omega
        simpa [h0] using huniq a
      · have h0 : P.filter (fun C ↦ C.1 = a) = 0 := by
          refine Multiset.filter_eq_nil.2 fun C hC h ↦ ?_
          have := (hdim C hC).2.2
          omega
        simpa [h0] using card_filter_range_le_one b (k + 1) T.card a
    · by_cases hab : a < b
      · obtain ⟨C, hC, hCa⟩ := hcover a h1 hab
        exact ⟨C, Multiset.mem_add.2 (Or.inl hC), hCa⟩
      · refine ⟨(b + (a - b), k + 1), Multiset.mem_add.2 (Or.inr ?_), by simp only; omega⟩
        exact Multiset.mem_map.2 ⟨a - b, Multiset.mem_range.2 (by omega), rfl⟩
    · have hb1 : 1 ≤ b := hq.trans hqb
      have hsq : (b + T.card) ^ 2 ≤ (q + 1) ^ 2 ^ (j + 1) := by
        rw [show 2 ^ (j + 1) = 2 ^ j * 2 by ring, pow_mul]
        exact Nat.pow_le_pow_left hbound 2
      refine le_trans ?_ hsq
      nlinarith

/-- **An exact cone decomposition of the polynomial ring** (Liang, Lemma 34 and Corollary 35).
For `q ≥ 1` there is a `q`-standard family of cones with the Hilbert function `N multichoose z`
of `F[x₁, …, x_N]`, with exactly one cone of positive dimension in each degree from `q` to
`b - 1`, none of larger degree, and all of whose cones have degree at most `b`, where
`b ≤ (q + 1) ^ 2 ^ N`. -/
theorem exists_exact (q N : ℕ) (hq : 1 ≤ q) : ∃ (b : ℕ) (E : Multiset (ℕ × ℕ)),
    IsStandard q E ∧ (∀ a, (E.filter fun C ↦ C.1 = a ∧ 0 < C.2).card ≤ 1) ∧
    (∀ a, q ≤ a → a < b → ∃ C ∈ E, C.1 = a ∧ 0 < C.2) ∧ (∀ C ∈ E, 0 < C.2 → C.1 < b) ∧
    (∀ C ∈ E, C.1 ≤ b) ∧ q ≤ b ∧ (∀ z, hilbertFn E z = N.multichoose z) ∧
    b ≤ (q + 1) ^ 2 ^ N := by
  obtain ⟨b, T, P, hf, hP, hdim, huniq, hcover, hTb, hqb, hbound⟩ := exists_level q N hq N le_rfl
  rw [Nat.sub_self] at hf hdim
  have hpoint : ∀ C ∈ T.map fun t ↦ (t, 0), C.2 = 0 ∧ C.1 ≤ b := by
    intro C hC
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hC
    exact ⟨rfl, hTb t ht⟩
  refine ⟨b, P + T.map fun t ↦ (t, 0), ?_, fun a ↦ ?_, fun a h1 h2 ↦ ?_, fun C hC hpos ↦ ?_,
    fun C hC ↦ ?_, hqb, fun z ↦ ?_, le_trans (Nat.le_add_right _ _) hbound⟩
  · intro C hC hpos
    rcases Multiset.mem_add.1 hC with hC | hC
    · obtain ⟨hq', hw⟩ := hP C hC hpos
      refine ⟨hq', fun a ha haC ↦ ?_⟩
      obtain ⟨C', hC', h1, h2⟩ := hw a ha haC
      exact ⟨C', Multiset.mem_add.2 (Or.inl hC'), h1, h2⟩
    · exact absurd (hpoint C hC).1 hpos.ne'
  · have h0 : (T.map fun t ↦ (t, 0)).filter (fun C : ℕ × ℕ ↦ C.1 = a ∧ 0 < C.2) = 0 :=
      Multiset.filter_eq_nil.2 fun C hC h ↦ by have := (hpoint C hC).1; omega
    rw [Multiset.filter_add, Multiset.card_add, h0, Multiset.card_zero, add_zero]
    refine le_trans (Multiset.card_le_card (Multiset.monotone_filter_right _ ?_)) (huniq a)
    intro C h
    exact h.1
  · obtain ⟨C, hC, hCa⟩ := hcover a h1 h2
    exact ⟨C, Multiset.mem_add.2 (Or.inl hC), hCa, (hdim C hC).1⟩
  · rcases Multiset.mem_add.1 hC with hC | hC
    · exact (hdim C hC).2.2
    · exact absurd (hpoint C hC).1 hpos.ne'
  · rcases Multiset.mem_add.1 hC with hC | hC
    · exact (hdim C hC).2.2.le
    · exact (hpoint C hC).2
  · rw [hf z, hilbertFn_add]
    congr 1
    unfold hilbertFn
    rw [Multiset.map_map]
    rfl

/-- **Degree bound for standard cone decompositions of the polynomial ring** (Dubé, §8; Liang,
Corollary 35). For `q ≥ 1`, every cone of a `q`-standard family with the Hilbert function
`N multichoose z` of `F[x₁, …, x_N]` has degree at most `(q + 1) ^ 2 ^ N`. -/
theorem le_pow_of_isStandard {q N : ℕ} (hq : 1 ≤ q) {P : Multiset (ℕ × ℕ)}
    (hP : IsStandard q P) (h : ∀ z, hilbertFn P z = N.multichoose z) :
    ∀ C ∈ P, C.1 ≤ (q + 1) ^ 2 ^ N := by
  obtain ⟨b, E, hE, hEu, hEc, hEn, hEd, hqb, hEf, hb⟩ := exists_exact q N hq
  intro C hC
  exact (le_of_hilbertFn_eq hE hEu hEn hEc hEd hqb hP (fun z ↦ (h z).trans (hEf z).symm) C
    hC).trans hb

end Cone

end POLY
