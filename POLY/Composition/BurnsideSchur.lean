/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive

import Mathlib.Algebra.Group.Action.TransferInstance
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import POLY.Composition.BurnsidePrime
import POLY.Composition.SchurCyclic

/-!
# The Burnside–Schur theorem

A primitive permutation group of degree `n` containing an `n`-cycle is doubly transitive, unless
`n` is a prime `p` and the group is contained in `AGL(1, p)`. The composite case is Schur's
theorem (`POLY.ZModAction.isMultiplyPretransitive_two_of_not_prime`), the prime case Burnside's
(`POLY.ZModAction.exists_eq_mul_add_of_not_isMultiplyPretransitive`). This file transfers both
from actions on `ℤ/n` containing the translation `x ↦ x + 1` to actions on an arbitrary finite
set with an element `σ` whose powers move a point to every point (an `n`-cycle).

In the second alternative we record the consequence used for polynomials: a group element fixing
two points acts trivially. Then an element with a fixed point has all its other cycles of the
same length.

## Main results

* `POLY.isMultiplyPretransitive_two_or_of_pow_smul`: **the Burnside–Schur theorem**.

## References

* H. Wielandt, *Finite Permutation Groups*, Academic Press (1964), Theorems 11.7 and 25.3.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Appendix C, Theorem 4 and Corollary 5, p. 496.
-/

public section

open MulAction

namespace POLY

variable {G α β : Type*} [Group G] [MulAction G α] [MulAction G β]

/-- Double transitivity is transported along a `G`-equivariant bijection. -/
theorem isMultiplyPretransitive_two_of_equivariant {f : α → β} (hf : Function.Bijective f)
    (hfg : ∀ (g : G) x, f (g • x) = g • f x) (h : IsMultiplyPretransitive G α 2) :
    IsMultiplyPretransitive G β 2 := by
  rw [is_two_pretransitive_iff] at h ⊢
  intro a b c d hab hcd
  obtain ⟨a', rfl⟩ := hf.2 a
  obtain ⟨b', rfl⟩ := hf.2 b
  obtain ⟨c', rfl⟩ := hf.2 c
  obtain ⟨d', rfl⟩ := hf.2 d
  obtain ⟨g, h₁, h₂⟩ := h (fun h ↦ hab (congrArg f h)) (fun h ↦ hcd (congrArg f h))
  exact ⟨g, by rw [← hfg, h₁], by rw [← hfg, h₂]⟩

variable [Finite α]

/-- An element `σ` whose powers move `x₀` to every point has `σ ^ |α| • x₀ = x₀`, and more
precisely `σ ^ k • x₀` depends only on `k` modulo `|α|`. -/
theorem pow_mod_smul_eq {σ : G} {x₀ : α} (hσ : ∀ y : α, ∃ k : ℕ, σ ^ k • x₀ = y) (k : ℕ) :
    σ ^ (k % Nat.card α) • x₀ = σ ^ k • x₀ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have horb : orbit (Subgroup.zpowers σ) x₀ = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨k, rfl⟩ := hσ y
    exact ⟨⟨σ ^ k, Subgroup.npow_mem_zpowers σ k⟩, rfl⟩
  have hper : Function.minimalPeriod (σ • ·) x₀ = Nat.card α := by
    rw [minimalPeriod_eq_card, Fintype.card_eq_nat_card, horb, Nat.card_univ]
  rw [← hper, pow_smul_mod_minimalPeriod]

/-- **The Burnside–Schur theorem.** Let `G` act primitively on a finite set `α` with at least two
points, and let some `σ ∈ G` act as a full cycle. Then either `G` is doubly transitive, or
`|α|` is prime and every element of `G` fixing two points acts trivially. -/
theorem isMultiplyPretransitive_two_or_of_pow_smul [IsPreprimitive G α] {σ : G} {x₀ : α}
    (hσ : ∀ y : α, ∃ k : ℕ, σ ^ k • x₀ = y) (h1 : 1 < Nat.card α) :
    IsMultiplyPretransitive G α 2 ∨
      ((Nat.card α).Prime ∧
        ∀ g : G, ∀ a b : α, a ≠ b → g • a = a → g • b = b → ∀ x : α, g • x = x) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  set n := Nat.card α with hn
  have : NeZero n := ⟨by omega⟩
  let e : ZMod n → α := fun k ↦ σ ^ k.val • x₀
  have he : ∀ k : ℕ, e k = σ ^ k • x₀ := fun k ↦ by
    simp only [e, ZMod.val_natCast]
    exact pow_mod_smul_eq hσ k
  have hsurj : Function.Surjective e := fun y ↦ by
    obtain ⟨k, rfl⟩ := hσ y
    exact ⟨k, he k⟩
  have hbij : Function.Bijective e := (Fintype.bijective_iff_surjective_and_card e).2
    ⟨hsurj, by rw [ZMod.card, hn, Nat.card_eq_fintype_card]⟩
  let E : ZMod n ≃ α := Equiv.ofBijective e hbij
  let _ : MulAction G (ZMod n) := E.mulAction G
  have hE : ∀ (g : G) (k : ZMod n), E (g • k) = g • E k := fun g k ↦ by
    rw [Equiv.smul_def, Equiv.apply_symm_apply]
  have hEs : ∀ (g : G) (y : α), E.symm (g • y) = g • E.symm y := fun g y ↦ by
    rw [Equiv.smul_def, Equiv.apply_symm_apply]
  have hc : ∀ k : ZMod n, σ • k = k + 1 := fun k ↦ by
    apply E.injective
    rw [hE]
    have hk1 : k + 1 = ((k.val + 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    simp only [E, Equiv.ofBijective_apply, hk1, he, e, ← mul_smul, ← pow_succ']
  let f : ZMod n →ₑ[@id G] α := ⟨E, hE⟩
  have hprim : IsPreprimitive G (ZMod n) :=
    (isPreprimitive_congr (f := f) Function.surjective_id E.bijective).2 inferInstance
  by_cases hp : n.Prime
  · by_cases h2 : IsMultiplyPretransitive G α 2
    · exact Or.inl h2
    · have h2' : ¬ IsMultiplyPretransitive G (ZMod n) 2 := fun h ↦
        h2 (isMultiplyPretransitive_two_of_equivariant E.bijective hE h)
      have : Fact n.Prime := ⟨hp⟩
      refine Or.inr ⟨hp, fun g a b hab ha hb x ↦ ?_⟩
      have := ZModAction.smul_eq_self_of_not_isMultiplyPretransitive hc h2'
        (a := E.symm a) (b := E.symm b) (E.symm.injective.ne hab) (by rw [← hEs, ha])
        (by rw [← hEs, hb]) (E.symm x)
      rwa [← hEs, E.symm.injective.eq_iff] at this
  · exact Or.inl (isMultiplyPretransitive_two_of_equivariant E.bijective hE
      (ZModAction.isMultiplyPretransitive_two_of_not_prime hc h1 hp))

end POLY
