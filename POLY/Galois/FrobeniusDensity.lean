/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Prime densities over `ℚ` counted by rational primes

TauCeti measures the natural density of a set of primes of a number field `K` by the prime counts
`TauCeti.primeCount K S x` over the height-one primes of `𝓞 K` of norm at most `x`. Over `ℚ` the
height-one primes correspond to the rational primes through their norms
(`Rat.HeightOneSpectrum.primesEquiv`, `Rat.HeightOneSpectrum.absNorm_asIdeal`), so these
densities are limits of proportions of rational primes `p ≤ N`. This file also records the
bookkeeping that turns a sum over conjugacy classes into a count of group elements.

## Main results

* `POLY.primeCount_rat_setOf_absNorm`: prime counts over `𝓞 ℚ` as counts of rational primes.
* `POLY.tendsto_card_filter_div_of_hasNaturalDensity`: natural density over `ℚ` as a limit of
  proportions of rational primes.
* `POLY.sum_natCard_carrier_filter`: summing class sizes of a class function's level set.
-/

public section

open IsDedekindDomain Filter Topology
open scoped NumberField

namespace POLY

/-- Over `ℚ`, the primes of `𝓞 ℚ` correspond to rational primes through their absolute norms:
the number of primes whose norm satisfies `P` and is at most `N` is the number of `p ≤ N` with
`P p`, for a predicate `P` satisfied only by primes. -/
theorem primeCount_rat_setOf_absNorm (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ p, P p → p.Prime) (N : ℕ) :
    TauCeti.primeCount ℚ {𝔭 : HeightOneSpectrum (𝓞 ℚ) | P (Ideal.absNorm 𝔭.asIdeal)} N =
      ((Finset.range (N + 1)).filter P).card := by
  classical
  rw [TauCeti.primeCount_eq_card]
  congr 1
  refine Finset.card_nbij (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal) ?_ ?_ ?_
  · intro 𝔭 h𝔭
    rw [Finset.coe_filter, Set.mem_ofPred_eq, TauCeti.mem_normLE_natCast] at h𝔭
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le h𝔭.1, h𝔭.2⟩
  · intro 𝔭 _ 𝔮 _ h
    simp only [Rat.HeightOneSpectrum.absNorm_asIdeal] at h
    refine (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext ?_)
    exact h
  · intro p hp
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hp
    set 𝔭 := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hP p hp.2⟩
    have h𝔭 : Ideal.absNorm 𝔭.asIdeal = p := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hP p hp.2⟩)
    refine ⟨𝔭, ?_, h𝔭⟩
    rw [Finset.coe_filter, Set.mem_ofPred_eq, TauCeti.mem_normLE_natCast, Set.mem_ofPred_eq, h𝔭]
    exact ⟨Nat.le_of_lt_succ hp.1, hp.2⟩

/-- **Natural density over `ℚ` in terms of rational primes.** If the primes of `𝓞 ℚ` whose norm
satisfies `P` have natural density `δ`, then the proportion of the primes `p ≤ N` satisfying `P`
tends to `δ`. -/
theorem tendsto_card_filter_div_of_hasNaturalDensity (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ p, P p → p.Prime) {δ : ℝ}
    (h : NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | P (Ideal.absNorm 𝔭.asIdeal)} δ) :
    Tendsto (fun N : ℕ ↦ (((Finset.range (N + 1)).filter P).card : ℝ) /
      ((Finset.range (N + 1)).filter Nat.Prime).card) atTop (𝓝 δ) := by
  have huniv : (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) =
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal).Prime} := by
    ext 𝔭
    simp only [Set.mem_univ, Set.mem_ofPred_eq, Rat.HeightOneSpectrum.absNorm_asIdeal, true_iff]
    exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭
  rw [NumberField.Set.hasNaturalDensity_def, huniv] at h
  refine (h.comp tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
  simp only [Function.comp_apply]
  rw [primeCount_rat_setOf_absNorm P hP, primeCount_rat_setOf_absNorm Nat.Prime fun _ h ↦ h]

/-- Summing the sizes of the conjugacy classes on which a class function takes the value `b`
counts the elements where it takes the value `b`. -/
theorem sum_natCard_carrier_filter {G β : Type*} [Group G] [Finite G] [Fintype (ConjClasses G)]
    (φ : G → β) (hφ : ∀ g h, IsConj g h → φ g = φ h) (b : β) [DecidablePred fun C :
      ConjClasses G ↦ φ C.out = b] :
    ∑ C ∈ Finset.univ.filter (fun C : ConjClasses G ↦ φ C.out = b), Nat.card C.carrier =
      Nat.card {g : G // φ g = b} := by
  classical
  have := Fintype.ofFinite G
  have hmem : ∀ (C : ConjClasses G) (g : G), g ∈ C.carrier ↔ ConjClasses.mk g = C := fun C g ↦
    ConjClasses.mem_carrier_iff_mk_eq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hU : Finset.univ.filter (fun g ↦ φ g = b) =
      (Finset.univ.filter (fun C : ConjClasses G ↦ φ C.out = b)).biUnion
        (fun C ↦ Finset.univ.filter (fun g ↦ ConjClasses.mk g = C)) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      exists_eq_right']
    rw [hφ g _ (ConjClasses.mk_eq_mk_iff_isConj.1 (Quotient.out_eq _).symm)]
  rw [hU, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Nat.card_eq_card_toFinset]
    congr 1
    ext g
    rw [Set.mem_toFinset, hmem, Finset.mem_filter]
    exact (and_iff_right (Finset.mem_univ g)).symm
  · intro C _ D _ hCD
    refine Finset.disjoint_left.2 fun g hg hg' ↦ hCD ?_
    simp only [Finset.mem_filter] at hg hg'
    exact hg.2.symm.trans hg'.2

end POLY
