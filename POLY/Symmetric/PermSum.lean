/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

import Mathlib.Data.Nat.Cast.Field

/-!
# Averages of power-sum products over the symmetric group

For a permutation `π` of a finite set `α` with `k` elements, let `p_{ρ(π)}` be the product of the
power sums over the cycle lengths of `π` (fixed points counted as cycles of length one). Then

* `∑_π p_{ρ(π)} = k! • h_k`, and
* `∑_π sign(π) • p_{ρ(π)} = k! • e_k`.

Grouping the permutations by their cycle type, with `k! / z_λ` permutations of cycle type `λ`,
gives Macdonald's expansions `h_k = ∑_{|λ| = k} z_λ⁻¹ p_λ` and
`e_k = ∑_{|λ| = k} ε_λ z_λ⁻¹ p_λ` over a `ℚ`-algebra, in the multiplied-out forms
`POLY.MvPolynomial.smul_hsymm_eq_sum_psumPart` and `POLY.MvPolynomial.smul_esymm_eq_sum_psumPart`.

The sign identity expands `p_{ρ(π)}` as the sum of the monomials `∏_a x_{f a}` over the colourings
`f : α → σ` fixed by `π` (TauCeti's `TauCeti.psumPart_partition_eq_sum_prod_X`). For a colouring
that is not injective the signs of its stabiliser cancel in pairs, and an injective colouring is
fixed only by the identity; the injective colourings with a given image `s` number `k!`.

The identity for `h_k` is TauCeti's `TauCeti.sum_card_smul_psumPart_partition` with a single
colour, and the class sizes are TauCeti's `TauCeti.card_partition_parts_div_zPart_fin`.

## Main results

* `POLY.Equiv.Perm.sign_eq_neg_one_pow_card_sub_card_parts`: `sign π = (-1)^{k - ℓ(ρ(π))}`.
* `POLY.MvPolynomial.sum_sign_smul_psumPart_partition`: `∑_π sign(π) • p_{ρ(π)} = k! • e_k`.
* `POLY.MvPolynomial.sum_psumPart_partition`: `∑_π p_{ρ(π)} = k! • h_k`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  (2.14) and (2.14′), pp. 24–25.
-/

public section

namespace POLY

open _root_.Equiv _root_.Equiv.Perm Finset _root_.MvPolynomial
open scoped Nat

namespace Equiv.Perm

variable {α σ : Type*} [Fintype α] [DecidableEq α]

/-- The sign of a permutation of a set with `k` elements is `(-1)^{k - ℓ}`, where `ℓ` is the
number of its cycles, fixed points included. -/
theorem sign_eq_neg_one_pow_card_sub_card_parts (π : Perm α) :
    ((sign π : ℤˣ) : ℤ) = (-1) ^ (Fintype.card α - π.partition.parts.card) := by
  rw [sign_of_cycleType, parts_partition, Multiset.card_add, Multiset.card_replicate,
    ← sum_cycleType]
  have h2 : Multiset.card π.cycleType • 2 ≤ π.cycleType.sum :=
    Multiset.card_nsmul_le_sum fun _ h ↦ two_le_of_mem_cycleType h
  have hS := sum_cycleType_le π
  rw [smul_eq_mul] at h2
  rw [show π.cycleType.sum + Multiset.card π.cycleType =
      (Fintype.card α - (Multiset.card π.cycleType + (Fintype.card α - π.cycleType.sum))) +
        2 * Multiset.card π.cycleType by omega, pow_add, pow_mul]
  simp

/-- Summing a function of the cycle type over the permutations of `Fin k` is summing over the
partitions `λ` of `k`, each counted `k! / z_λ` times. -/
theorem sum_comp_parts_partition_fin {M : Type*} [AddCommMonoid M] (k : ℕ)
    (F : Multiset ℕ → M) :
    ∑ π : Perm (Fin k), F π.partition.parts =
      ∑ μ : k.Partition, (k ! / TauCeti.zPart μ) • F μ.parts := by
  classical
  let g : Perm (Fin k) → k.Partition := fun π ↦
    ⟨π.partition.parts, π.partition.parts_pos, by rw [π.partition.parts_sum, Fintype.card_fin]⟩
  have hg : ∀ π, F π.partition.parts = F (g π).parts := fun _ ↦ rfl
  simp_rw [hg]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := univ) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_congr rfl fun π hπ ↦ by rw [(mem_filter.mp hπ).2], sum_const,
    ← TauCeti.card_partition_parts_div_zPart_fin, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 2
  ext π
  simp [g, Nat.Partition.ext_iff]

variable [DecidableEq σ]

/-- An injective map `f` is fixed only by the identity, so the signs of the permutations `π`
with `f ∘ π = f` add up to `1`. -/
theorem sum_sign_filter_comp_eq_of_injective {f : α → σ} (hf : Function.Injective f) :
    ∑ π ∈ univ.filter (fun π : Perm α ↦ f ∘ π = f), ((sign π : ℤˣ) : ℤ) = 1 := by
  rw [sum_eq_single_of_mem 1 (by simp) fun π hπ hne ↦ ?_]
  · simp
  · exact absurd (Equiv.ext fun a ↦ hf (by simpa using congrFun (mem_filter.mp hπ).2 a)) hne

/-- If `f a = f b` with `a ≠ b`, composing with the transposition of `a` and `b` pairs off the
permutations `π` with `f ∘ π = f` into pairs of opposite signs, so their signs add up to `0`. -/
theorem sum_sign_filter_comp_eq_of_not_injective {f : α → σ} (hf : ¬ Function.Injective f) :
    ∑ π ∈ univ.filter (fun π : Perm α ↦ f ∘ π = f), ((sign π : ℤˣ) : ℤ) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    simpa [Function.Injective] using hf
  have hτ : f ∘ swap a b = f := funext fun x ↦ by
    rcases eq_or_ne x a with rfl | hxa
    · simp [hab]
    rcases eq_or_ne x b with rfl | hxb
    · simp [hab]
    simp [swap_apply_of_ne_of_ne hxa hxb]
  have hiff : ∀ π : Perm α, f ∘ ⇑(π * swap a b) = f ↔ f ∘ π = f := fun π ↦ by
    rw [Perm.coe_mul, ← Function.comp_assoc]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hτ]⟩
    funext x
    have h1 := congrFun h (swap a b x)
    have h2 := congrFun hτ x
    simp only [Function.comp_apply, swap_apply_self] at h1 h2 ⊢
    rw [h1, h2]
  have key := Fintype.sum_equiv (Equiv.mulRight (swap a b))
    (fun π ↦ - if f ∘ π = f then ((sign π : ℤˣ) : ℤ) else 0)
    (fun π ↦ if f ∘ π = f then ((sign π : ℤˣ) : ℤ) else 0) fun π ↦ by
      simp only [coe_mulRight, hiff, sign_mul, sign_swap hne]
      split_ifs <;> simp
  rw [sum_neg_distrib, ← sum_filter] at key
  omega

end Equiv.Perm

namespace Fintype

variable {α σ : Type*} [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]

/-- The injective maps from `α` onto a set `s` with as many elements as `α` number
`(card α)!`. -/
theorem card_filter_injective_image_eq {s : Finset σ} (hs : #s = Fintype.card α) :
    #{f : α → σ | Function.Injective f ∧ univ.image f = s} = (Fintype.card α)! := by
  rw [← Fintype.card_subtype]
  have e : {f : α → σ // Function.Injective f ∧ univ.image f = s} ≃ (α ≃ s) :=
    { toFun := fun f ↦ Equiv.ofBijective
        (fun a ↦ ⟨f.1 a, by
          have h := mem_image_of_mem f.1 (mem_univ a)
          rwa [f.2.2] at h⟩)
        ⟨fun _ _ h ↦ f.2.1 (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ by
          rw [← f.2.2] at hi
          obtain ⟨a, -, rfl⟩ := mem_image.mp hi
          exact ⟨a, rfl⟩⟩
      invFun := fun e ↦ ⟨fun a ↦ (e a : σ), Subtype.val_injective.comp e.injective, by
        ext i
        refine ⟨fun hi ↦ ?_, fun hi ↦ mem_image.mpr ⟨e.symm ⟨i, hi⟩, mem_univ _, by simp⟩⟩
        obtain ⟨a, -, rfl⟩ := mem_image.mp hi
        exact (e a).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hs]))]

end Fintype

namespace MvPolynomial

variable {α σ : Type*} [Fintype α] [DecidableEq α] (R : Type*) [CommRing R]

/-- The monomials `∏_a x_{f a}` of the injective maps `f : α → σ` add up to `(card α)! • e_k`,
`k = card α`: each set of `k` variables is the image of `k!` injective maps. -/
theorem sum_filter_injective_prod_X [DecidableEq σ] [Fintype σ] :
    ∑ f ∈ univ.filter (Function.Injective : (α → σ) → Prop), ∏ a, (X (f a) : MvPolynomial σ R) =
      (Fintype.card α)! • esymm σ R (Fintype.card α) := by
  rw [esymm, smul_sum, ← sum_fiberwise_of_maps_to (g := fun f : α → σ ↦ univ.image f)
    (t := powersetCard (Fintype.card α) univ) fun f hf ↦ mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_image_of_injective _ (mem_filter.mp hf).2, card_univ]⟩]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_congr rfl fun f hf ↦ ?_, sum_const, filter_filter,
    Fintype.card_filter_injective_image_eq (mem_powersetCard.mp hs).2]
  obtain ⟨hinj, hfs⟩ := mem_filter.mp hf
  rw [← hfs, prod_image fun x _ y _ h ↦ (mem_filter.mp hinj).2 h]

/-- **The signed average of the power-sum products is `e_k`**: summed over the permutations `π`
of a set with `k` elements, `∑_π sign(π) • p_{ρ(π)} = k! • e_k`. -/
theorem sum_sign_smul_psumPart_partition [Fintype σ] :
    ∑ π : Perm α, ((sign π : ℤˣ) : ℤ) • psumPart σ R π.partition =
      (Fintype.card α)! • esymm σ R (Fintype.card α) := by
  classical
  simp_rw [TauCeti.psumPart_partition_eq_sum_prod_X, smul_sum, sum_filter]
  rw [sum_comm, ← sum_filter_injective_prod_X, sum_filter]
  refine sum_congr rfl fun f _ ↦ ?_
  simp_rw [← ite_zero_smul]
  rw [← sum_smul]
  split_ifs with h
  · convert one_smul ℤ (∏ a, X (f a) : MvPolynomial σ R)
    refine Eq.trans ?_ (Equiv.Perm.sum_sign_filter_comp_eq_of_injective h)
    rw [sum_filter]
  · convert zero_smul ℤ (∏ a, X (f a) : MvPolynomial σ R)
    refine Eq.trans ?_ (Equiv.Perm.sum_sign_filter_comp_eq_of_not_injective h)
    rw [sum_filter]

/-- **The average of the power-sum products is `h_k`**: summed over the permutations `π` of a
set with `k` elements, `∑_π p_{ρ(π)} = k! • h_k`. This is TauCeti's
`TauCeti.sum_card_smul_psumPart_partition` with a single colour. -/
theorem sum_psumPart_partition [DecidableEq σ] [Fintype σ] :
    ∑ π : Perm α, psumPart σ R π.partition =
      (Fintype.card α)! • hsymm σ R (Fintype.card α) := by
  have h := TauCeti.sum_card_smul_psumPart_partition (σ := σ) (α := α) R
    (fun _ : Unit ↦ Fintype.card α) (by simp)
  simpa [filter_singleton, funext_iff] using h

/-- `k! • e_k = ∑_{|λ| = k} k! ε_λ z_λ⁻¹ p_λ` over a `ℚ`-algebra, with `ε_λ = (-1)^{k - ℓ(λ)}`. -/
theorem smul_esymm_eq_sum_psumPart [Fintype σ] [Algebra ℚ R] (k : ℕ) :
    ((k ! : ℕ) : ℚ) • esymm σ R k = ∑ μ : k.Partition,
      ((k ! : ℚ) * ((-1) ^ (k - μ.parts.card) * ((TauCeti.zPart μ : ℚ))⁻¹)) • psumPart σ R μ := by
  have key := sum_sign_smul_psumPart_partition (α := Fin k) (σ := σ) R
  simp only [Fintype.card_fin, Equiv.Perm.sign_eq_neg_one_pow_card_sub_card_parts,
    psumPart] at key
  rw [Equiv.Perm.sum_comp_parts_partition_fin k
    (fun m ↦ ((-1 : ℤ) ^ (k - m.card)) • (m.map (psum σ R)).prod)] at key
  rw [Nat.cast_smul_eq_nsmul, ← key]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, psumPart,
    Nat.cast_div (TauCeti.zPart_dvd_factorial μ) (by exact_mod_cast (TauCeti.zPart_pos μ).ne')]
  push_cast
  congr 1
  ring

/-- `k! • h_k = ∑_{|λ| = k} k! z_λ⁻¹ p_λ` over a `ℚ`-algebra. -/
theorem smul_hsymm_eq_sum_psumPart [DecidableEq σ] [Fintype σ] [Algebra ℚ R] (k : ℕ) :
    ((k ! : ℕ) : ℚ) • hsymm σ R k = ∑ μ : k.Partition,
      ((k ! : ℚ) * ((TauCeti.zPart μ : ℚ))⁻¹) • psumPart σ R μ := by
  have key := sum_psumPart_partition (α := Fin k) (σ := σ) R
  simp only [Fintype.card_fin, psumPart] at key
  rw [Equiv.Perm.sum_comp_parts_partition_fin k (fun m ↦ (m.map (psum σ R)).prod)] at key
  rw [Nat.cast_smul_eq_nsmul, ← key]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ, psumPart,
    Nat.cast_div (TauCeti.zPart_dvd_factorial μ) (by exact_mod_cast (TauCeti.zPart_pos μ).ne'),
    div_eq_mul_inv]

end MvPolynomial

end POLY
