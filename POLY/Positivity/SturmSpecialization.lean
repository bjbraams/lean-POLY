/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.List.SignVariations
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.RingTheory.Localization.Integral
import TauCeti.Algebra.Polynomial.Sturm.Infinity
import TauCeti.Algebra.Polynomial.Sturm.Tarski

/-!
# Specialization of Sturm sequences

Let `D` be a domain and `F ∈ D[x]` a nonzero polynomial. The Sturm sequence of `F` over the
fraction field of `D`, with its denominators cleared by positive (square) factors, is a finite
list `P₀, …, Pₘ` of polynomials over `D` together with finitely many nonzero elements of `D`
(the leading coefficients of the `Pᵢ` and the cleared denominators). For every ring
homomorphism `ψ : D → E` into an ordered real closed field `E` that does not kill these
elements, the images `ψ(Pᵢ)` form a signed remainder sequence for `ψ(F)`, so the number of
distinct roots of `ψ(F)` in `E` is the difference of the sign variations of the leading
coefficients `ψ(lc Pᵢ)` at `-∞` and at `+∞`
(`POLY.Polynomial.exists_card_roots_map_eq_signVariations`). In particular this number only
depends on the signs of `ψ` at finitely many elements of `D`.

This is the specialization argument in Lang's proof of the Artin–Lang homomorphism theorem: the
coefficients of the Sturm sequence of `f(x, Y)` over `R(x)` are rational functions of `x`, and
their signs are preserved under a suitable substitution `x ↦ a`.

The root count over `E` is TauCeti's Sturm–Tarski theorem
`TauCeti.Sturm.sum_sign_univ` for positively scaled signed remainder sequences.

## References

* S. Lang, *Algebra*, revised third edition, Chapter XI, §3, proof of Theorem 3.1, pp. 459–460.
-/

public section

open Polynomial TauCeti.Sturm

namespace POLY.Polynomial

universe w

variable {D : Type*} [CommRing D] [IsDomain D]

local notation "K" => FractionRing D

/-- Every polynomial over the fraction field becomes a polynomial over `D` after multiplication by
the square of a nonzero element of `D`. -/
private theorem exists_map_eq_C_sq_mul (s : K[X]) :
    ∃ e : D, e ≠ 0 ∧ ∃ P : D[X], P.map (algebraMap D K) = C (algebraMap D K e ^ 2) * s := by
  obtain ⟨b, hb, hP⟩ := IsLocalization.integerNormalization_spec (S := K) (nonZeroDivisors D) s
  refine ⟨b, nonZeroDivisors.ne_zero hb,
    C b * IsLocalization.integerNormalization (nonZeroDivisors D) s, ?_⟩
  rw [Polynomial.map_mul, hP, map_C, Algebra.smul_def, Polynomial.algebraMap_apply, C_pow]
  ring

/-- `P` is the polynomial `s` multiplied by the square of an element of `G`. -/
private def Rel (G : List D) (P : D[X]) (s : K[X]) : Prop :=
  ∃ e ∈ G, P.map (algebraMap D K) = C (algebraMap D K e ^ 2) * s

omit [IsDomain D] in
private theorem Rel.mono {G G' : List D} (h : G ⊆ G') {P : D[X]} {s : K[X]} (hr : Rel G P s) :
    Rel G' P s := by
  obtain ⟨e, he, hP⟩ := hr
  exact ⟨e, h he, hP⟩

omit [IsDomain D] in
private theorem mapFrac_injective : Function.Injective (Polynomial.map (algebraMap D K)) :=
  _root_.Polynomial.map_injective _ (IsFractionRing.injective D K)

omit [IsDomain D] in
private theorem map_ne_zero_of_leadingCoeff {E : Type*} [Field E] (ψ : D →+* E) {P : D[X]}
    (h : ψ P.leadingCoeff ≠ 0) : P.map ψ ≠ 0 := by
  intro h0
  rw [← leadingCoeff_map_of_leadingCoeff_ne_zero ψ h, h0, leadingCoeff_zero] at h
  exact h rfl

omit [IsDomain D] in
private theorem sq_pos_map {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (ψ : D →+* E) {e : D} (he : ψ e ≠ 0) : 0 < ψ (e ^ 2) := by
  rw [map_pow]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 he))

/-- The cleared Sturm sequence: for `p, q` over the fraction field there are polynomials over `D`,
entrywise positive square multiples of the Sturm sequence of `p` and `q`, which specialize to a
signed remainder sequence under every homomorphism that does not kill finitely many nonzero
elements of `D`. -/
private theorem exists_cleared (p q : K[X]) [DecidableEq K] :
    ∃ (Ps : List D[X]) (G : List D), (∀ g ∈ G, g ≠ 0) ∧ (∀ P ∈ Ps, P.leadingCoeff ∈ G) ∧
      List.Forall₂ (Rel G) Ps (sturmSeq p q) ∧
      ∀ (E : Type w) [Field E] [LinearOrder E] [IsStrictOrderedRing E] (ψ : D →+* E),
        (∀ g ∈ G, ψ g ≠ 0) → IsSignedRemainderSeq (Ps.map (Polynomial.map ψ)) := by
  induction p, q using sturmSeq.induct with
  | case1 q =>
    refine ⟨[], [], by simp, by simp, by simp, fun E _ _ _ ψ _ => ⟨by simp, by simp, by simp⟩⟩
  | case2 p q hp ih =>
    obtain ⟨Ps, G, hG0, hlc, hrel, hseq⟩ := ih
    obtain ⟨e, he, P, hP⟩ := exists_map_eq_C_sq_mul p
    have hP0 : P ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hP
      exact hP.elim (fun h => he (by simpa using h)) hp
    rw [sturmSeq_cons hp]
    by_cases hq : q = 0
    · subst hq
      rw [sturmSeq_zero_left, List.forall₂_nil_right_iff] at hrel
      subst hrel
      rw [sturmSeq_zero_left]
      refine ⟨[P], [P.leadingCoeff, e], ?_, by simp, ?_, fun E _ _ _ ψ hψ => ?_⟩
      · simp [he, hP0]
      · exact List.Forall₂.cons ⟨e, by simp, hP⟩ List.Forall₂.nil
      · exact IsSignedRemainderSeq.singleton
          (map_ne_zero_of_leadingCoeff ψ (hψ _ (by simp)))
    rw [sturmSeq_cons hq] at hrel ⊢
    obtain ⟨Q, Ps', ⟨eQ, heQ, hQ⟩, hrel', rfl⟩ := List.forall₂_cons_right_iff.1 hrel
    by_cases hr : -p % q = 0
    · -- the sequence is `[p, q]` with `q ∣ p`
      rw [hr, sturmSeq_zero_left, List.forall₂_nil_right_iff] at hrel'
      subst hrel'
      rw [hr, sturmSeq_zero_left]
      obtain ⟨w, hw⟩ : q ∣ p := dvd_neg.1 (EuclideanDomain.mod_eq_zero.1 hr)
      obtain ⟨f, hf, W, hW⟩ := exists_map_eq_C_sq_mul w
      have key : C (eQ ^ 2 * f ^ 2) * P = Q * (C (e ^ 2) * W) := by
        apply mapFrac_injective
        simp only [Polynomial.map_mul, map_C, map_mul, map_pow, hP, hQ, hW, hw,
          Polynomial.map_pow]
        ring
      refine ⟨[P, Q], P.leadingCoeff :: e :: f :: G, ?_, ?_, ?_, fun E _ _ _ ψ hψ => ?_⟩
      · simp only [List.mem_cons]
        rintro g (rfl | rfl | rfl | hg)
        exacts [leadingCoeff_ne_zero.2 hP0, he, hf, hG0 g hg]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro R (rfl | rfl)
        · simp
        · simp [hlc R (by simp)]
      · exact List.Forall₂.cons ⟨e, by simp, hP⟩
          (List.Forall₂.cons ⟨eQ, by simp [heQ], hQ⟩ List.Forall₂.nil)
      · have hc : ψ (eQ ^ 2 * f ^ 2) ≠ 0 := by
          simp [hψ eQ (by simp [heQ]), hψ f (by simp)]
        refine IsSignedRemainderSeq.pair (map_ne_zero_of_leadingCoeff ψ (hψ _ (by simp))) ?_
        have h2 := congrArg (Polynomial.map ψ) key
        simp only [Polynomial.map_mul, map_C] at h2
        exact (isUnit_C.2 (Ne.isUnit hc)).dvd_mul_left.1 ⟨_, h2⟩
    · -- the sequence is `p :: q :: r :: …` with `p = u q - r`
      rw [sturmSeq_cons hr] at hrel' ⊢
      obtain ⟨R', Ps'', ⟨eR, heR, hR⟩, hrel'', rfl⟩ := List.forall₂_cons_right_iff.1 hrel'
      obtain ⟨f, hf, U, hU⟩ := exists_map_eq_C_sq_mul (-(-p / q))
      have hdiv := EuclideanDomain.div_add_mod (-p) q
      have key : C ((eQ * eR * f) ^ 2) * P =
          C (e ^ 2 * eR ^ 2) * U * Q - C ((e * eQ * f) ^ 2) * R' := by
        apply mapFrac_injective
        simp only [Polynomial.map_mul, Polynomial.map_sub, map_C, map_mul, map_pow, hP, hQ, hR,
          hU, Polynomial.map_pow]
        linear_combination (C (algebraMap D K e) ^ 2 * C (algebraMap D K eQ) ^ 2 *
          C (algebraMap D K eR) ^ 2 * C (algebraMap D K f) ^ 2) * hdiv
      refine ⟨P :: Q :: R' :: Ps'', P.leadingCoeff :: e :: f :: G, ?_, ?_, ?_,
        fun E _ _ _ ψ hψ => ?_⟩
      · simp only [List.mem_cons]
        rintro g (rfl | rfl | rfl | hg)
        exacts [leadingCoeff_ne_zero.2 hP0, he, hf, hG0 g hg]
      · intro R hR
        rcases List.mem_cons.1 hR with rfl | hR
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hlc R hR)))
      · have hsub : G ⊆ P.leadingCoeff :: e :: f :: G := fun g hg => by simp [hg]
        exact List.Forall₂.cons ⟨e, by simp, hP⟩ (List.Forall₂.cons ⟨eQ, hsub heQ, hQ⟩
          (List.Forall₂.cons ⟨eR, hsub heR, hR⟩ (hrel''.imp fun _ _ h => h.mono hsub)))
      · have hG : ∀ g ∈ G, ψ g ≠ 0 := fun g hg => hψ g (by simp [hg])
        have hψe : ψ e ≠ 0 := hψ e (by simp)
        have hψf : ψ f ≠ 0 := hψ f (by simp)
        have hψQ := hG eQ heQ
        have hψR := hG eR heR
        refine IsSignedRemainderSeq.cons (map_ne_zero_of_leadingCoeff ψ (hψ _ (by simp))) ?_
          (hseq E ψ hG)
        refine IsRemainder.of_identity (ψ ((eQ * eR * f) ^ 2)) (ψ ((e * eQ * f) ^ 2))
          (C (ψ (e ^ 2 * eR ^ 2)) * U.map ψ) (sq_pos_map ψ (by simp [*]))
          (sq_pos_map ψ (by simp [*])) ?_
        have h2 := congrArg (Polynomial.map ψ) key
        simpa only [Polynomial.map_mul, Polynomial.map_sub, map_C] using h2

/-- **Specialization of the Sturm count.** For a nonzero polynomial `F` over a domain `D` there
are polynomials `P₀, …, Pₘ` over `D` and finitely many nonzero elements of `D`, among them the
leading coefficients of the `Pᵢ`, such that for every homomorphism `ψ : D → E` into an ordered
real closed field that does not kill these elements, the number of distinct roots of `ψ(F)` in
`E` is `V(-∞) - V(+∞)`, the difference of the sign variations of the sequences
`ψ(lc Pᵢ) · (-1)^(deg Pᵢ)` and `ψ(lc Pᵢ)` (Lang, *Algebra*, Chapter XI, §3, pp. 459–460). -/
theorem exists_card_roots_map_eq_signVariations (F : D[X]) (hF : F ≠ 0) :
    ∃ (Ps : List D[X]) (G : List D), (∀ g ∈ G, g ≠ 0) ∧ (∀ P ∈ Ps, P.leadingCoeff ∈ G) ∧
      ∀ (E : Type w) [Field E] [LinearOrder E] [IsStrictOrderedRing E] [IsRealClosed E]
        (ψ : D →+* E), (∀ g ∈ G, ψ g ≠ 0) →
        ((F.map ψ).roots.toFinset.card : ℤ) =
          (List.signVariations (Ps.map fun P => ψ P.leadingCoeff * (-1) ^ P.natDegree) : ℤ) -
            List.signVariations (Ps.map fun P => ψ P.leadingCoeff) := by
  classical
  set p : K[X] := F.map (algebraMap D K)
  have hp : p ≠ 0 := fun h => hF (mapFrac_injective (by rw [Polynomial.map_zero]; exact h))
  obtain ⟨Ps, G, hG0, hlc, hrel, hseq⟩ := exists_cleared.{w} p (derivative p)
  refine ⟨Ps, G, hG0, hlc, fun E _ _ _ _ ψ hψ => ?_⟩
  rw [sturmSeq_cons hp] at hrel
  obtain ⟨P₀, Ps', ⟨e₀, he₀, hP₀⟩, hrel', rfl⟩ := List.forall₂_cons_right_iff.1 hrel
  have hP₀' : P₀ = C (e₀ ^ 2) * F := mapFrac_injective (by simp [hP₀, p])
  have hS := hseq E ψ hψ
  have hψe₀ : ψ e₀ ≠ 0 := hψ e₀ he₀
  -- the Tarski seed for the query `1`
  have hseed : IsTarskiSeed (P₀.map ψ) 1 ((Ps'.map (Polynomial.map ψ)).head?.getD 0) := by
    by_cases hq : derivative p = 0
    · rw [hq, sturmSeq_zero_left, List.forall₂_nil_right_iff] at hrel'
      subst hrel'
      have hd : derivative F = 0 :=
        mapFrac_injective (by rw [← derivative_map, Polynomial.map_zero]; exact hq)
      refine IsTarskiSeed.of_identity 1 1 0 one_pos one_pos ?_
      simp [hP₀', derivative_map, hd]
    · rw [sturmSeq_cons hq] at hrel'
      obtain ⟨P₁, Ps'', ⟨e₁, he₁, hP₁⟩, -, rfl⟩ := List.forall₂_cons_right_iff.1 hrel'
      have hP₁' : P₁ = C (e₁ ^ 2) * derivative F :=
        mapFrac_injective (by simp [hP₁, p, derivative_map])
      refine IsTarskiSeed.of_identity (ψ (e₁ ^ 2)) (ψ (e₀ ^ 2)) 0 (sq_pos_map ψ (hψ e₁ he₁))
        (sq_pos_map ψ hψe₀) ?_
      simp only [List.map_cons, List.head?_cons, Option.getD_some, hP₀', hP₁',
        Polynomial.map_mul, map_C, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_map, one_mul]
      ring
  have hsum := sum_sign_univ (f := 1) (by simpa using hS) hseed
  have hroots : (P₀.map ψ).roots = (F.map ψ).roots := by
    rw [hP₀', Polynomial.map_mul, map_C]
    exact roots_C_mul _ (by simpa using hψe₀)
  simp only [eval_one, sign_one, SignType.coe_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    hroots] at hsum
  rw [← hsum, signVariationsAtBot_def, signVariationsAtTop_def, ← List.map_cons, List.map_map,
    List.map_map]
  have hne (P) (hP : P ∈ P₀ :: Ps') : ψ P.leadingCoeff ≠ 0 := hψ _ (hlc P hP)
  congr 3
  · refine List.map_congr_left fun P hP => ?_
    simp [leadingCoeff_map_of_leadingCoeff_ne_zero ψ (hne P hP),
      natDegree_map_of_leadingCoeff_ne_zero ψ (hne P hP)]
  · refine List.map_congr_left fun P hP => ?_
    simp [leadingCoeff_map_of_leadingCoeff_ne_zero ψ (hne P hP)]

end POLY.Polynomial
