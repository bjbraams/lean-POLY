/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Towers of root extensions

Let `P` be a predicate on exponents. An intermediate field `K` of `Ω/F` is the top of a
**`P`-tower** if `K = F(β₀, …, β_{r-1})` with `βᵢ^{nᵢ} ∈ F(β₀, …, βᵢ₋₁)` and `P nᵢ` for all
`i`. For `P n = (n ≠ 0)` these are the radical towers of `POLY.IsRadicalTower`, and for
`P n = (n = 2)` the towers of quadratic extensions describing constructible numbers. This file
proves the closure properties shared by both: a tower can be extended by an admissible root of
one of its elements, two towers lie in a common tower, and a tower lies in every intermediate
field closed under admissible roots.

## Main definitions

* `POLY.IsRootTower P K`: `K` is the top of a `P`-tower over `F`.

## Main results

* `POLY.IsRootTower.exists_le_of_pow_mem`: extension by an admissible root.
* `POLY.IsRootTower.exists_le_le`: two towers lie in a common tower.
* `POLY.IsRootTower.le_of_forall_pow_mem`: towers lie in fields closed under admissible roots.
-/

public section

open IntermediateField

namespace POLY

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (P : ℕ → Prop)

/-- An intermediate field `K` of `Ω/F` is the top of a **`P`-tower**: there are
`β₀, …, β_{r-1} ∈ Ω` and exponents `nᵢ` with `P nᵢ`, `βᵢ^{nᵢ} ∈ F(β₀, …, βᵢ₋₁)` and
`K = F(β₀, …, β_{r-1})`. -/
def IsRootTower (K : IntermediateField F Ω) : Prop :=
  ∃ (r : ℕ) (β : Fin r → Ω) (m : Fin r → ℕ),
    (∀ i, P (m i) ∧ β i ^ m i ∈ adjoin F (β '' {j | j < i})) ∧ K = adjoin F (Set.range β)

/-- The defining property of a `P`-tower. -/
theorem isRootTower_iff {K : IntermediateField F Ω} :
    IsRootTower P K ↔ ∃ (r : ℕ) (β : Fin r → Ω) (m : Fin r → ℕ),
      (∀ i, P (m i) ∧ β i ^ m i ∈ adjoin F (β '' {j | j < i})) ∧
        K = adjoin F (Set.range β) :=
  Iff.rfl

/-- The base field is the top of the empty tower. -/
theorem isRootTower_bot : IsRootTower P (⊥ : IntermediateField F Ω) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by rw [Set.range_eq_empty, adjoin_empty]⟩

variable {P}

/-- Appending `x` to `β : Fin r → α`, the entries before `castSucc i` are those of `β` before
`i`. -/
theorem image_snoc_castSucc_setOf_lt {α : Type*} {r : ℕ} (β : Fin r → α) (x : α) (i : Fin r) :
    (Fin.snoc β x : Fin (r + 1) → α) '' {j | j < i.castSucc} = β '' {j | j < i} := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hj.trans (Fin.castSucc_lt_last i)))
    exact ⟨j', Fin.castSucc_lt_castSucc_iff.1 hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by simp⟩

/-- Appending `x` to `β : Fin r → α`, the entries before the last index are those of `β`. -/
theorem image_snoc_last_setOf_lt {α : Type*} {r : ℕ} (β : Fin r → α) (x : α) :
    (Fin.snoc β x : Fin (r + 1) → α) '' {j | j < Fin.last r} = Set.range β := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt hj)
    exact ⟨j', by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simp⟩

/-- A tower can be extended by an `n`-th root of one of its elements, for an admissible
exponent `n`. -/
theorem IsRootTower.exists_le_of_pow_mem {K : IntermediateField F Ω} (hK : IsRootTower P K)
    {x : Ω} {n : ℕ} (hn : P n) (hx : x ^ n ∈ K) :
    ∃ K' : IntermediateField F Ω, IsRootTower P K' ∧ K ≤ K' ∧ x ∈ K' := by
  obtain ⟨r, β, m, hβ, rfl⟩ := hK
  refine ⟨adjoin F (Set.range (Fin.snoc β x : Fin (r + 1) → Ω)),
    ⟨r + 1, Fin.snoc β x, Fin.snoc m n, fun i ↦ ?_, rfl⟩, adjoin.mono _ _ _ ?_,
    subset_adjoin _ _ ⟨Fin.last r, by simp⟩⟩
  · induction i using Fin.lastCases with
    | last => simpa [image_snoc_last_setOf_lt] using ⟨hn, hx⟩
    | cast i => simpa [image_snoc_castSucc_setOf_lt] using hβ i
  · rintro _ ⟨j, rfl⟩
    exact ⟨j.castSucc, by simp⟩

/-- Any two towers are contained in a common tower. -/
theorem IsRootTower.exists_le_le {K₁ K₂ : IntermediateField F Ω} (h₁ : IsRootTower P K₁)
    (h₂ : IsRootTower P K₂) :
    ∃ K : IntermediateField F Ω, IsRootTower P K ∧ K₁ ≤ K ∧ K₂ ≤ K := by
  obtain ⟨r, β, m, hβ, rfl⟩ := h₂
  have key : ∀ k ≤ r, ∃ K : IntermediateField F Ω, IsRootTower P K ∧ K₁ ≤ K ∧
      ∀ j : Fin r, j.val < k → β j ∈ K := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨K₁, h₁, le_rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨K, hK, hK₁, hβK⟩ := ih (Nat.le_of_succ_le hk)
      have hsub : adjoin F (β '' {j | j < ⟨k, hk⟩}) ≤ K := by
        rw [adjoin_le_iff]
        rintro _ ⟨j, hj, rfl⟩
        exact hβK j hj
      obtain ⟨K', hK', hKK', hx⟩ := hK.exists_le_of_pow_mem (hβ ⟨k, hk⟩).1
        (hsub (hβ ⟨k, hk⟩).2)
      refine ⟨K', hK', hK₁.trans hKK', fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact hKK' (hβK j hj)
      · rwa [show j = ⟨k, hk⟩ from Fin.ext hj]
  obtain ⟨K, hK, hK₁, hβK⟩ := key r le_rfl
  refine ⟨K, hK, hK₁, ?_⟩
  rw [adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact hβK j j.isLt

/-- The top of a tower lies in every intermediate field that contains the `n`-th roots of its
elements for all admissible exponents `n`. -/
theorem IsRootTower.le_of_forall_pow_mem {K S : IntermediateField F Ω} (hK : IsRootTower P K)
    (hS : ∀ (x : Ω) (n : ℕ), P n → x ^ n ∈ S → x ∈ S) : K ≤ S := by
  obtain ⟨r, β, m, hβ, rfl⟩ := hK
  have key : ∀ k, ∀ i : Fin r, i.val = k → β i ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      refine hS _ _ (hβ i).1 ((adjoin_le_iff.2 ?_) (hβ i).2)
      rintro _ ⟨j, hj, rfl⟩
      exact ih j.val (hi ▸ hj) j rfl
  rw [adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact key _ j rfl

end POLY
