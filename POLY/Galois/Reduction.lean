/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RingTheory.Polynomial.FactorDegrees

/-!
# Galois groups over finite fields and reduction modulo a prime

* Over a finite field `𝔽_q`, the Galois group of a separable polynomial whose irreducible
  factors have degrees `d₁, …, dᵣ` is cyclic of order `lcm(d₁, …, dᵣ)`. Mathlib proves that the
  Frobenius generates the Galois group of a finite extension of finite fields, and TauCeti
  proves that it permutes the roots with cycle type `(d₁, …, dᵣ)`
  (`TauCeti.FiniteField.fullCycleType_eq_map_natDegree_normalizedFactors`); this file states the
  order.
* (**Dedekind**) If `f ∈ ℤ[x]` is monic and its reduction `f̄` modulo a prime `p` is separable,
  then, under a suitable bijection between the roots of `f̄` and those of `f`,
  `Gal(f̄/𝔽_p)` is a subgroup of `Gal(f/ℚ)`. TauCeti proves that `Gal(f/ℚ)` contains an element
  of cycle type the factor degrees of `f̄`
  (`TauCeti.NumberField.exists_gal_fullCycleType_eq_factorizationType`).
* (**Frobenius density theorem**) If `f ∈ ℤ[x]` is monic and separable over `ℚ`, then for each
  multiset `λ` of degrees, the proportion of primes `p ≤ N` for which `f̄` is separable with
  factor degrees `λ` tends to the proportion of elements of `Gal(f/ℚ)` whose cycle type on the
  roots, fixed points included, is `λ`. It follows from TauCeti's Chebotarev density theorem
  for splitting types (`NumberField.Chebotarev.hasNaturalDensity_setOf_map_inertiaDeg_eq`) and
  Dedekind's theorem.

Factor degrees are TauCeti's `Polynomial.factorDegrees f p`, the degrees of the monic irreducible
factors of `f mod p` with multiplicity, and cycle types are TauCeti's
`Equiv.Perm.fullCycleType`, which counts fixed points as cycles of length `1`. The Galois group
acts on the roots in the splitting field through `Polynomial.Gal.galActionHom`.

## Main results

* `POLY.Polynomial.natCard_gal_eq_lcm_of_finite`: `|Gal(f/𝔽_q)| = lcm(d₁, …, dᵣ)`.
* `POLY.Polynomial.exists_injective_gal_reduction`: Dedekind's theorem, subgroup form.
* `POLY.Polynomial.tendsto_card_primes_factorDegrees`: the Frobenius density theorem.

## References

* S. Lang, *Algebra*, revised 3rd ed., Springer GTM 211 (2002), Chapter V, Theorem 5.4,
  p. 246, and Chapter VI, §2, Example 7, p. 274, with Chapter VII, Theorem 2.9, p. 345.
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 5.4.5, p. 217, and p. 218.
* M. Pohst and H. Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University Press
  (1989), Proposition (9.40), p. 128, and p. 130.
-/

public section

open Polynomial UniqueFactorizationMonoid Filter Topology

namespace POLY

namespace Polynomial

/-- A polynomial splits in its splitting field; this makes the action of the Galois group on the
roots in the splitting field available. -/
local instance {F : Type*} [Field F] (f : F[X]) :
    Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
  ⟨SplittingField.splits f⟩

open scoped Classical in
/-- **The order of the Galois group over a finite field.** If `f` is a separable polynomial over a
finite field whose monic irreducible factors have degrees `d₁, …, dᵣ`, then the Galois group of
`f` has order `lcm(d₁, …, dᵣ)` (Lang, Chapter V, Theorem 5.4, p. 246; Prasolov,
Theorem 5.4.5, p. 217). For constant `f` both sides are `1`. -/
theorem natCard_gal_eq_lcm_of_finite {F : Type*} [Field F] [Finite F] {f : F[X]}
    (hf : f.Separable) :
    Nat.card f.Gal = ((normalizedFactors f).map natDegree).lcm := by
  sorry

/-- **Dedekind's theorem, subgroup form.** Let `f ∈ ℤ[x]` be monic and `p` a prime such that the
reduction `f̄` of `f` modulo `p` is separable. Then there are a bijection `e` from the roots of
`f̄` (in its splitting field over `𝔽_p`) onto the roots of `f` (in its splitting field over `ℚ`)
and an injective homomorphism `ι : Gal(f̄/𝔽_p) → Gal(f/ℚ)` such that `e` transports the action of
`g` on the roots of `f̄` to the action of `ι g` on the roots of `f` (Lang, Chapter VII,
Theorem 2.9, p. 345; Prasolov, Theorem 5.4.5, p. 217). -/
theorem exists_injective_gal_reduction {f : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    (hsep : (f.map (Int.castRingHom (ZMod p))).Separable) :
    ∃ (e : (f.map (Int.castRingHom (ZMod p))).rootSet
          (f.map (Int.castRingHom (ZMod p))).SplittingField ≃
        (f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField)
      (ι : (f.map (Int.castRingHom (ZMod p))).Gal →* (f.map (Int.castRingHom ℚ)).Gal),
      Function.Injective ι ∧ ∀ g,
        Gal.galActionHom _ (f.map (Int.castRingHom ℚ)).SplittingField (ι g) =
          e.permCongr
            (Gal.galActionHom _ (f.map (Int.castRingHom (ZMod p))).SplittingField g) := by
  sorry

open scoped Classical in
/-- **The Frobenius density theorem.** Let `f ∈ ℤ[x]` be monic and separable over `ℚ`, and let
`λ` be a multiset of degrees. The proportion of primes `p ≤ N` for which `f mod p` is separable
with factor degrees `λ` tends, as `N → ∞`, to the proportion of elements of `Gal(f/ℚ)` whose
cycle type on the roots of `f`, fixed points included, is `λ` (Prasolov, p. 218;
Pohst–Zassenhaus, p. 130). -/
theorem tendsto_card_primes_factorDegrees {f : ℤ[X]} (hf : f.Monic)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (lam : Multiset ℕ) :
    Tendsto (fun N : ℕ ↦
        (((Finset.range (N + 1)).filter fun p ↦ ∃ hp : p.Prime,
            haveI := Fact.mk hp
            (f.map (Int.castRingHom (ZMod p))).Separable ∧ f.factorDegrees p = lam).card : ℝ) /
          ((Finset.range (N + 1)).filter Nat.Prime).card)
      atTop
      (𝓝 ((Nat.card {g : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom _ (f.map (Int.castRingHom ℚ)).SplittingField g).fullCycleType =
            lam} : ℝ) /
        Nat.card (f.map (Int.castRingHom ℚ)).Gal)) := by
  sorry

end Polynomial

end POLY
