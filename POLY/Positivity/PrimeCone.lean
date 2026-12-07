/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Ideal.Maximal
import TauCeti.Algebra.Order.Ring.Ordering.Extension

/-!
# Orderings of residue fields avoiding a preordering relation

Let `A` be a commutative ring, `T ⊆ A` a set containing the squares and closed under addition and
multiplication, `I` an ideal and `G ∈ A`. If there is no relation `p + G²ᵐ + q = 0` with `p ∈ T`
and `q ∈ I`, then there is a prime ideal `𝔭 ⊇ I` with `G ∉ 𝔭` and an ordering of the fraction
field of `A/𝔭` in which the image of every element of `T` is nonnegative
(`POLY.exists_isPrime_linearOrder`). This is the algebraic half of the abstract
Positivstellensatz (Bochnak–Coste–Roy, Proposition 4.4.1; Marshall, Theorem 2.5.2 for prime
cones). The ideal `𝔭` is an ideal maximal for the absence of such relations; the ordering
extends the preordering `{t / u² : t ∈ T, u ∉ 𝔭}` of the residue field by TauCeti's
`Subsemiring.IsPreordering.exists_linearOrder`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Proposition 4.4.1 and the proof of
  Theorem 4.4.2, pp. 91–92.
-/

public section

namespace POLY

variable {A : Type*} [CommRing A] {T : Set A}

/-- No relation `p + G²ᵐ + q = 0` with `p ∈ T` and `q ∈ J`. -/
private def NoRel (T : Set A) (G : A) (J : Ideal A) : Prop :=
  ∀ p ∈ T, ∀ m : ℕ, ∀ q ∈ J, p + G ^ (2 * m) + q ≠ 0

/-- Under maximality, an element outside `𝔭` produces a relation modulo `𝔭`. -/
private theorem exists_rel_of_notMem {G : A} {𝔭 : Ideal A}
    (hmax : ∀ J : Ideal A, 𝔭 ≤ J → NoRel T G J → J ≤ 𝔭) {x : A} (hx : x ∉ 𝔭) :
    ∃ p ∈ T, ∃ m : ℕ, ∃ q ∈ 𝔭, ∃ a : A, p + G ^ (2 * m) + q + a * x = 0 := by
  by_contra! h
  refine hx (hmax (𝔭 ⊔ Ideal.span {x}) le_sup_left (fun p hp m q hq => ?_)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)))
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hq₂
  rw [← add_assoc]
  exact h p hp m q₁ hq₁ a

/-- **Prime ideals avoiding a relation.** If no relation `p + G²ᵐ + q = 0` holds with `p ∈ T`
and `q ∈ I`, there is a prime ideal `𝔭 ⊇ I` with `G ∉ 𝔭` such that `u² + t ∉ 𝔭` for all `t ∈ T`
and `u ∉ 𝔭`. -/
theorem exists_isPrime_of_forall_add_pow_ne_zero (hT0 : 0 ∈ T)
    (hTadd : ∀ p ∈ T, ∀ q ∈ T, p + q ∈ T) (hTmul : ∀ p ∈ T, ∀ q ∈ T, p * q ∈ T)
    (hTsq : ∀ a : A, a ^ 2 ∈ T) (G : A) (I : Ideal A)
    (h : ∀ p ∈ T, ∀ m : ℕ, ∀ q ∈ I, p + G ^ (2 * m) + q ≠ 0) :
    ∃ 𝔭 : Ideal A, 𝔭.IsPrime ∧ I ≤ 𝔭 ∧ G ∉ 𝔭 ∧ ∀ t ∈ T, ∀ u ∉ 𝔭, u ^ 2 + t ∉ 𝔭 := by
  have hTpow (m : ℕ) : G ^ (2 * m) ∈ T := by rw [pow_mul']; exact hTsq _
  -- a maximal ideal without relations
  obtain ⟨𝔭, hI𝔭, h𝔭, hmax⟩ := zorn_le_nonempty₀ {J : Ideal A | NoRel T G J}
    (fun c hc hchain J hJ => by
      refine ⟨sSup c, fun p hp m q hq => ?_, fun K hK => le_sSup hK⟩
      obtain ⟨K, hK, hqK⟩ := (Submodule.mem_sSup_of_directed ⟨J, hJ⟩ hchain.directedOn).1 hq
      exact hc hK p hp m q hqK) I h
  have hmax' (J : Ideal A) (hJ : 𝔭 ≤ J) (hJ' : NoRel T G J) : J ≤ 𝔭 :=
    hmax hJ' hJ
  have hrel := fun {x} (hx : x ∉ 𝔭) => exists_rel_of_notMem hmax' hx
  have hG : G ∉ 𝔭 := fun hG => h𝔭 0 hT0 1 (-(G ^ 2)) (𝔭.neg_mem (𝔭.pow_mem_of_mem hG 2
    two_pos)) (by ring)
  refine ⟨𝔭, ⟨fun htop => h𝔭 0 hT0 0 (-1) (by simp [htop]) (by ring), fun {x y} hxy => ?_⟩,
    hI𝔭, hG, fun t ht u hu htu => ?_⟩
  · -- primality: multiply the relations for `x` and for `y`
    by_contra! hn
    obtain ⟨p₁, hp₁, m₁, q₁, hq₁, a, h₁⟩ := hrel hn.1
    obtain ⟨p₂, hp₂, m₂, q₂, hq₂, b, h₂⟩ := hrel hn.2
    refine h𝔭 (p₁ * p₂ + p₁ * G ^ (2 * m₂) + p₂ * G ^ (2 * m₁))
      (hTadd _ (hTadd _ (hTmul _ hp₁ _ hp₂) _ (hTmul _ hp₁ _ (hTpow m₂))) _
        (hTmul _ hp₂ _ (hTpow m₁))) (m₁ + m₂)
      (-(q₁ * q₂ + q₁ * (b * y) + q₂ * (a * x) + a * b * (x * y))) (𝔭.neg_mem ?_) ?_
    · exact 𝔭.add_mem (𝔭.add_mem (𝔭.add_mem (𝔭.mul_mem_right _ hq₁)
        (𝔭.mul_mem_right _ hq₁)) (𝔭.mul_mem_right _ hq₂)) (𝔭.mul_mem_left _ hxy)
    · linear_combination (p₂ + G ^ (2 * m₂)) * h₁ - (q₁ + a * x) * h₂
  · -- `u² + t ∈ 𝔭` with `u ∉ 𝔭` squares the relation for `u`
    obtain ⟨p, hp, m, q, hq, a, h₁⟩ := hrel hu
    have hpG : 2 * p * G ^ (2 * m) ∈ T := by
      rw [mul_assoc, two_mul]
      exact hTadd _ (hTmul _ hp _ (hTpow m)) _ (hTmul _ hp _ (hTpow m))
    have hq' : -(a ^ 2 * (u ^ 2 + t)) + 2 * q * (p + G ^ (2 * m)) + q ^ 2 ∈ 𝔭 :=
      𝔭.add_mem (𝔭.add_mem (𝔭.neg_mem (𝔭.mul_mem_left _ htu))
        (𝔭.mul_mem_right _ (𝔭.mul_mem_left _ hq))) (𝔭.pow_mem_of_mem hq 2 two_pos)
    refine h𝔭 (p ^ 2 + 2 * p * G ^ (2 * m) + a ^ 2 * t)
      (hTadd _ (hTadd _ (hTsq p) _ hpG) _ (hTmul _ (hTsq a) _ ht)) (2 * m) _ hq' ?_
    linear_combination (p + G ^ (2 * m) + q - a * u) * h₁

/-- **Ordering of the residue field.** If `𝔭` is a prime ideal such that `u² + t ∉ 𝔭` for all
`t ∈ T` and `u ∉ 𝔭`, where `T` contains the squares and is closed under addition and
multiplication, then every fraction field `k` of `A/𝔭` has an ordering in which the image of every
element of `T` is nonnegative. -/
theorem exists_linearOrder_fractionRing_quotient (hT0 : 0 ∈ T) (hT1 : 1 ∈ T)
    (hTadd : ∀ p ∈ T, ∀ q ∈ T, p + q ∈ T) (hTmul : ∀ p ∈ T, ∀ q ∈ T, p * q ∈ T)
    (hTsq : ∀ a : A, a ^ 2 ∈ T) (𝔭 : Ideal A) [𝔭.IsPrime]
    (h𝔭 : ∀ t ∈ T, ∀ u ∉ 𝔭, u ^ 2 + t ∉ 𝔭) (k : Type*) [Field k] [Algebra (A ⧸ 𝔭) k]
    [IsFractionRing (A ⧸ 𝔭) k] :
    ∃ o : LinearOrder k, letI := o
      IsStrictOrderedRing k ∧ ∀ t ∈ T, 0 ≤ algebraMap (A ⧸ 𝔭) k (Ideal.Quotient.mk 𝔭 t) := by
  set π : A →+* k := (algebraMap (A ⧸ 𝔭) k).comp (Ideal.Quotient.mk 𝔭)
  have hπ (u : A) : π u = 0 ↔ u ∈ 𝔭 := by
    simp [π, Ideal.Quotient.eq_zero_iff_mem]
  let P : Subsemiring k :=
    { carrier := {z | ∃ t ∈ T, ∃ u : A, π u ≠ 0 ∧ z * π u ^ 2 = π t}
      zero_mem' := ⟨0, hT0, 1, by simp, by simp⟩
      one_mem' := ⟨1, hT1, 1, by simp, by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨t₁, ht₁, u₁, hu₁, h₁⟩ ⟨t₂, ht₂, u₂, hu₂, h₂⟩
        refine ⟨t₁ * u₂ ^ 2 + t₂ * u₁ ^ 2, hTadd _ (hTmul _ ht₁ _ (hTsq _)) _
          (hTmul _ ht₂ _ (hTsq _)), u₁ * u₂, by simp [hu₁, hu₂], ?_⟩
        simp only [map_add, map_mul, map_pow, ← h₁, ← h₂]
        ring
      mul_mem' := by
        rintro z₁ z₂ ⟨t₁, ht₁, u₁, hu₁, h₁⟩ ⟨t₂, ht₂, u₂, hu₂, h₂⟩
        refine ⟨t₁ * t₂, hTmul _ ht₁ _ ht₂, u₁ * u₂, by simp [hu₁, hu₂], ?_⟩
        simp only [map_mul, ← h₁, ← h₂]
        ring }
  have hP : P.IsPreordering :=
    { mem_of_isSquare := by
        rintro _ ⟨w, rfl⟩
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ 𝔭) w
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hb' : π b ≠ 0 := by
          simpa [π] using IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := k) hb
        refine ⟨a ^ 2, hTsq a, b, hb', ?_⟩
        simp only [π, RingHom.comp_apply, map_pow] at hb' ⊢
        field_simp
      neg_one_notMem := by
        rintro ⟨t, ht, u, hu, h⟩
        refine h𝔭 t ht u (fun hu' => hu ((hπ u).2 hu')) ((hπ _).1 ?_)
        rw [map_add, map_pow, ← h]
        ring }
  obtain ⟨o, ho, hnn⟩ := hP.exists_linearOrder
  exact ⟨o, ho, fun t ht => hnn _ ⟨t, ht, 1, by simp, by simp [π]⟩⟩

end POLY
