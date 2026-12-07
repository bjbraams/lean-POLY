/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Algebra.Polynomial.Sturm.Infinity
public import TauCeti.Algebra.Polynomial.Sturm.OneSided
public import TauCeti.Data.List.SignVariations

import TauCeti.FieldTheory.RealClosure.Basic

/-!
# Descartes' rule of signs and the Budan–Fourier theorem

Mathlib's `Polynomial.roots_countP_pos_le_signVariations` is the inequality
`pos(f) ≤ Var(f)` of Descartes' rule of signs, where `Var(f) = f.signVariations` is the number
of sign variations of the coefficients of `f` and `pos(f) = f.roots.countP (0 < ·)` is the
number of positive roots counted with multiplicity. This file states the parity part of the
rule, its consequences for `Var(f) ∈ {0, 1}`, and the equality for polynomials all of whose
roots are real (synopsis item 7.3), and the Budan–Fourier theorem (synopsis item 7.4), which
counts the roots in a half-open interval `(a, b]` by the drop of the sign variations of the
sequence of derivatives `Der(f) = (f, f', …, f⁽ⁿ⁾)`.

The inequalities and the exact cases (all roots in the coefficient field) hold over every
ordered field; the parity statements and the consequences of `Var(f) = 1` need a real closed
field. For `f = x² - 2` over `ℚ`, `Var(f) = 1` and the sequence `(x² - 2, 2x, 2)` has one sign
variation at `0` and none at `2`, while `f` has no root in `ℚ`.

Sign variations of a list of polynomials at a point, at `+∞` and at `-∞` are TauCeti's
`TauCeti.Sturm.signVariationsAt`, `TauCeti.Sturm.signVariationsAtTop` and
`TauCeti.Sturm.signVariationsAtBot`; at `±∞` they are computed from the leading coefficients
and the parities of the degrees. The hypothesis that all roots of `f ∈ R[x]` in `R[i]` lie in
`R` is expressed as `Multiset.card f.roots = f.natDegree`.

## Main definitions

* `POLY.Polynomial.fourierSequence f`: the list `[f, f', …, f⁽ⁿ⁾]`, `n = natDegree f`.

## Main results

* `POLY.Polynomial.exists_signVariations_eq_countP_pos_add_two_mul`: `Var(f) - pos(f)` is a
  nonnegative even number.
* `POLY.Polynomial.countP_pos_roots_eq_one_of_signVariations_eq_one` and
  `POLY.Polynomial.existsUnique_pos_root_of_signVariations_eq_one`: one sign variation forces
  exactly one positive root, which is simple.
* `POLY.Polynomial.signVariations_eq_countP_pos_of_card_roots_eq_natDegree`: equality
  `Var(f) = pos(f)` when all roots are real.
* `POLY.Polynomial.budan_fourier_le` and its variants at `±∞`: over an ordered field, the
  number of roots in `(a, b]` is at most `Var(Der f; a) - Var(Der f; b)`, with equality when all
  roots lie in the field (`POLY.Polynomial.budan_fourier_of_card_roots_eq_natDegree`).
* `POLY.Polynomial.budan_fourier` and its variants at `±∞`: over a real closed field,
  `Var(Der f; a) - Var(Der f; b)` is the number of roots in `(a, b]` plus a nonnegative even
  number.

## Proofs

The exact case of Descartes' rule over an ordered domain combines Mathlib's inequality
`pos(f) ≤ Var(f)` for `f(x)` and `f(-x)` with the bound `Var(f(x)) + Var(f(-x)) ≤ deg f - m`,
`m` the multiplicity of the root `0` (`signVariations_add_signVariations_comp_neg_X_le`).

The Budan–Fourier theorem is proved as in Basu–Pollack–Roy, Lemma 2.36 and the proof of
Theorem 2.35, pp. 45–46. By induction on the degree, using `Der(f) = f :: Der(f')`, the
variations of `Der(f)` immediately to the right of any `c` equal those at `c`
(`signVariationsRight_fourierSequence`), and immediately to the left of `c` they exceed those
at `c` by the multiplicity of `c` as a root of `f` plus a nonnegative even number
(`exists_signVariationsLeft_fourierSequence`). The one-sided variations are TauCeti's
`TauCeti.Sturm.signVariationsRight` and `TauCeti.Sturm.signVariationsLeft`, computed from the
one-sided signs `Polynomial.derivSignRight` and `Polynomial.derivSignLeft`. Between consecutive
roots of the derivatives the variations are constant (TauCeti's
`TauCeti.Sturm.signVariationsAt_const`), and the theorem follows by induction on the number of
such roots in the interval. Descartes' rule is the case `a = 0` on `(0, +∞)`. Over an ordered
field `K` the inequalities follow by passing to a real closure of `K` (TauCeti's
`TauCeti.RealClosure.exists_realClosure`): the roots of `f` in `K` are among those in the real
closure, and the order embedding keeps the sign variations of the Fourier sequence. The exact
cases use the bound `Var(Der f; -∞) ≤ deg f`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, Notation 2.32 and
  Theorem 2.33, p. 44, Notation 2.34 and Theorem 2.35, pp. 44–45, Remark 2.38, p. 47.
* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 5.5 and its Complement, p. 197,
  Proposition 5.7, p. 199.
-/

public section

open Polynomial TauCeti.Sturm

namespace POLY

namespace Polynomial

variable {R : Type*}

section DescartesExact

section OrderedDomain

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Erasing the leading term of a polynomial with at least two terms keeps its trailing
degree. -/
theorem natTrailingDegree_eraseLead {P : R[X]} (h : P.eraseLead ≠ 0) :
    P.eraseLead.natTrailingDegree = P.natTrailingDegree := by
  have hlt : P.natTrailingDegree < P.natDegree := by
    obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 h)
    have hjd := lt_natDegree_of_mem_eraseLead_support hj
    rw [mem_support_iff, eraseLead_coeff_of_ne _ hjd.ne] at hj
    exact (natTrailingDegree_le_of_ne_zero hj).trans_lt hjd
  refine le_antisymm (natTrailingDegree_le_of_ne_zero ?_) (le_natTrailingDegree h fun m hm => ?_)
  · rw [eraseLead_coeff_of_ne _ hlt.ne]
    exact mt trailingCoeff_eq_zero.1 (by rintro rfl; simp at hlt)
  · rw [eraseLead_coeff_of_ne _ (hm.trans hlt).ne]
    exact coeff_eq_zero_of_lt_natTrailingDegree hm

/-- `P(-x)` has the degree of `P`. -/
theorem natDegree_comp_neg_X (P : R[X]) : (P.comp (-X)).natDegree = P.natDegree := by
  rw [natDegree_comp]
  simp

/-- The leading coefficient of `P(-x)` is `(-1)ⁿ` times that of `P`, `n = natDegree P`. -/
theorem leadingCoeff_comp_neg_X (P : R[X]) :
    (P.comp (-X)).leadingCoeff = (-1) ^ P.natDegree * P.leadingCoeff := by
  rw [leadingCoeff_comp (by simp)]
  simp [mul_comm]

/-- Erasing the leading term commutes with `x ↦ -x`. -/
theorem eraseLead_comp_neg_X (P : R[X]) : (P.comp (-X)).eraseLead = P.eraseLead.comp (-X) := by
  rw [← self_sub_monomial_natDegree_leadingCoeff, ← self_sub_monomial_natDegree_leadingCoeff,
    sub_comp, natDegree_comp_neg_X, leadingCoeff_comp_neg_X, ← C_mul_X_pow_eq_monomial,
    ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp]
  simp only [neg_pow (X : R[X]), C_mul, map_pow, map_neg, map_one]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- `P(-x) = 0` if and only if `P = 0`. -/
theorem comp_neg_X_eq_zero_iff {P : R[X]} : P.comp (-X) = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have := congrArg (fun Q => Q.comp (-X)) h
  simpa [comp_neg_X_comp_neg_X] using this

/-- The sign variations of `P(x)` and of `P(-x)` together do not exceed the difference between
the degree and the trailing degree of `P`. -/
theorem signVariations_add_signVariations_comp_neg_X_le (P : R[X]) :
    P.signVariations + (P.comp (-X)).signVariations + P.natTrailingDegree ≤ P.natDegree := by
  induction h : P.support.card generalizing P with
  | zero =>
    rw [Finset.card_eq_zero, support_eq_empty] at h
    simp [h]
  | succ n ih =>
    have hP : P ≠ 0 := by rintro rfl; simp at h
    have hP' : P.comp (-X) ≠ 0 := mt comp_neg_X_eq_zero_iff.1 hP
    rw [signVariations_eq_eraseLead_add_ite hP, signVariations_eq_eraseLead_add_ite hP',
      eraseLead_comp_neg_X, leadingCoeff_comp_neg_X, leadingCoeff_comp_neg_X]
    by_cases hE : P.eraseLead = 0
    · have hm : P.natTrailingDegree = P.natDegree := by
        have := eraseLead_add_C_mul_X_pow P
        rw [hE, zero_add] at this
        rw [← this, natTrailingDegree_mul_X_pow (by simpa using hP), natDegree_C_mul_X_pow _ _
          (by simpa using hP)]
        simp
      simp [hE, hm, hP]
    · have hcard : P.eraseLead.support.card = n := by
        have := card_support_eraseLead_add_one hP
        omega
      have ih' := ih P.eraseLead hcard
      rw [natTrailingDegree_eraseLead hE] at ih'
      have hlt := eraseLead_natDegree_lt_or_eraseLead_eq_zero P
      simp only [hE, or_false] at hlt
      have hs : SignType.sign P.leadingCoeff ≠ 0 := by simpa using hP
      have hs' : SignType.sign P.eraseLead.leadingCoeff ≠ 0 := by simpa using hE
      simp only [sign_mul, sign_pow, Left.sign_neg, sign_one]
      revert hs hs'
      generalize SignType.sign P.leadingCoeff = s
      generalize SignType.sign P.eraseLead.leadingCoeff = t
      intro hs hs'
      obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' P.natDegree <;>
        obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' P.eraseLead.natDegree <;>
        rw [ha, hb] <;> rw [ha] at hlt <;> rw [hb] at hlt ih' <;>
        cases s <;> cases t <;>
        simp (config := { decide := true }) [pow_succ, pow_mul] at hs hs' ⊢ <;>
        omega

omit [IsStrictOrderedRing R] in
/-- A multiset in an ordered ring splits into its positive, negative and zero elements. -/
theorem card_eq_countP_pos_add_countP_neg_add_count (s : Multiset R) :
    Multiset.card s = s.countP (0 < ·) + s.countP (· < 0) + s.count 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.card_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx, hx.ne', not_lt.2 hx.le]
      omega
    · simp
      omega
    · simp [hx, hx.ne, not_lt.2 hx.le]
      omega

/-- **Descartes' rule of signs, exact case.** If all roots of `f` are real, that is, `f` has
`natDegree f` roots in `R` counted with multiplicity, then the number of sign variations of the
coefficients of `f` equals the number of positive roots of `f` counted with multiplicity
(Mignotte, Proposition 5.7, p. 199; Basu–Pollack–Roy, Remark 2.38, p. 47). This holds over
every ordered integral domain. -/
theorem signVariations_eq_countP_pos_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) :
    f.signVariations = f.roots.countP (0 < ·) := by
  have h1 := f.roots_countP_pos_le_signVariations
  have h2 := (f.comp (-X)).roots_countP_pos_le_signVariations
  rw [roots_comp_neg_X, Multiset.countP_map] at h2
  have h3 := signVariations_add_signVariations_comp_neg_X_le f
  have h4 := card_eq_countP_pos_add_countP_neg_add_count f.roots
  rw [count_roots, rootMultiplicity_eq_natTrailingDegree', ← Multiset.countP_eq_card_filter] at *
  simp only [Left.neg_pos_iff] at h2
  omega

/-- If the coefficients of `f` have no sign variation, `f` has no positive root (Mignotte,
Complement to Theorem 5.5, p. 197). This follows from Mathlib's
`Polynomial.roots_countP_pos_le_signVariations`. -/
theorem countP_pos_roots_eq_zero_of_signVariations_eq_zero {f : R[X]}
    (hf : f.signVariations = 0) : f.roots.countP (0 < ·) = 0 := by
  have := f.roots_countP_pos_le_signVariations
  omega

end OrderedDomain

end DescartesExact

section OrderEmbedding

variable [CommRing R] [LinearOrder R] {S : Type*} [CommRing S] [LinearOrder S]

/-- A strictly monotone ring homomorphism keeps the sign variations of the coefficients. -/
theorem signVariations_map {φ : R →+* S} (hφ : StrictMono φ) (f : R[X]) :
    (f.map φ).signVariations = f.signVariations := by
  by_cases hf : f = 0
  · simp [hf]
  have h : (f.map φ).coeffList = f.coeffList.map φ := by
    rw [coeffList_of_ne_zero ((Polynomial.map_ne_zero_iff hφ.injective).2 hf),
      coeffList_of_ne_zero hf, natDegree_map_eq_of_injective hφ.injective, List.map_map]
    simp [Function.comp_def]
  rw [Polynomial.signVariations, Polynomial.signVariations, h,
    List.signVariations_map fun x => hφ.sign_comp x]

omit [LinearOrder R] [LinearOrder S] in
/-- Under an injective ring homomorphism of domains, the roots of `f` satisfying `p ∘ φ` are
among the roots of `f.map φ` satisfying `p`, counted with multiplicity. -/
theorem countP_roots_le_countP_roots_map [IsDomain R] [IsDomain S] (p : S → Prop)
    [DecidablePred p] {φ : R →+* S} (hφ : Function.Injective φ) (f : R[X]) :
    f.roots.countP (fun x => p (φ x)) ≤ (f.map φ).roots.countP p := by
  rw [Multiset.countP_eq_card_filter, ← Multiset.countP_map]
  exact Multiset.countP_le_of_le _ (map_roots_le_of_injective f hφ)

end OrderEmbedding

section BudanFourier

section Semiring

variable [Semiring R]

/-- The *Fourier sequence* `Der(f) = [f, f', f'', …, f⁽ⁿ⁾]` of a polynomial `f` of degree `n`,
the list of its successive derivatives up to order `natDegree f`. -/
noncomputable def fourierSequence (f : R[X]) : List R[X] :=
  (List.range (f.natDegree + 1)).map fun i => derivative^[i] f

theorem fourierSequence_def (f : R[X]) :
    fourierSequence f = (List.range (f.natDegree + 1)).map fun i => derivative^[i] f :=
  (rfl)

@[simp]
theorem length_fourierSequence (f : R[X]) : (fourierSequence f).length = f.natDegree + 1 := by
  simp [fourierSequence]

/-- The Fourier sequence starts with `f`. -/
theorem fourierSequence_eq_cons (f : R[X]) :
    fourierSequence f = f :: (List.range f.natDegree).map fun i => derivative^[i + 1] f := by
  rw [fourierSequence_def, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- The Fourier sequence commutes with an injective ring homomorphism. -/
theorem fourierSequence_map {S : Type*} [Semiring S] {φ : R →+* S} (hφ : Function.Injective φ)
    (f : R[X]) : fourierSequence (f.map φ) = (fourierSequence f).map (Polynomial.map φ) := by
  rw [fourierSequence_def, fourierSequence_def, natDegree_map_eq_of_injective hφ, List.map_map]
  exact List.map_congr_left fun i _ => iterate_derivative_map f φ i

end Semiring

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The Fourier sequence of a constant is a singleton. -/
theorem fourierSequence_of_natDegree_eq_zero {f : R[X]} (hf : f.natDegree = 0) :
    fourierSequence f = [f] := by
  simp [fourierSequence_eq_cons, hf]

/-- In characteristic zero, `Der(f) = f :: Der(f')` for nonconstant `f`. -/
theorem fourierSequence_of_natDegree_ne_zero {f : R[X]} (hf : f.natDegree ≠ 0) :
    fourierSequence f = f :: fourierSequence (derivative f) := by
  rw [fourierSequence_eq_cons, fourierSequence_def, natDegree_derivative,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hf)]
  simp [Function.iterate_succ_apply]

/-- A nonconstant polynomial over an ordered field has nonzero derivative. -/
theorem derivative_ne_zero_of_natDegree_ne_zero {f : R[X]} (hf : f.natDegree ≠ 0) :
    derivative f ≠ 0 := fun h => hf (derivative_eq_zero.1 h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The first nonzero sign of a list of one-sided signs headed by `ψ f` is `ψ f`. -/
theorem firstSign_map_fourierSequence (f : R[X]) (ψ : R[X] → SignType)
    (hψ : ψ f = 0 → f = 0) (h0 : ψ 0 = 0) :
    List.firstSign ((fourierSequence f).map ψ) = ψ f := by
  rw [fourierSequence_eq_cons, List.map_cons]
  by_cases hf : ψ f = 0
  · obtain rfl := hψ hf
    simp [hf]
  · rw [List.firstSign_cons_of_ne_zero _ hf]
    cases h : ψ f <;> simp_all

/-- The first nonzero value of `Der(f)` at `c` has the sign of `f` immediately to the right
of `c`. -/
theorem firstSign_map_eval_fourierSequence (f : R[X]) (c : R) :
    List.firstSign ((fourierSequence f).map (eval c)) = f.derivSignRight c := by
  induction h : f.natDegree generalizing f with
  | zero =>
    rw [fourierSequence_of_natDegree_eq_zero h, eq_C_of_natDegree_eq_zero h]
    simp [List.firstSign_singleton]
  | succ n ih =>
    rw [fourierSequence_of_natDegree_ne_zero (by omega), List.map_cons]
    by_cases hc : f.eval c = 0
    · rw [hc, List.firstSign_zero_cons, ih _ (by rw [natDegree_derivative, h]; simp),
        derivSignRight_derivative_of_isRoot hc]
    · rw [List.firstSign_cons_of_ne_zero _ hc, derivSignRight_eq_sign_eval _ hc]

/-- The first nonzero right-hand sign of `Der(f)` at `c` is that of `f`. -/
theorem firstSign_map_derivSignRight_fourierSequence (f : R[X]) (c : R) :
    List.firstSign ((fourierSequence f).map (·.derivSignRight c)) = f.derivSignRight c :=
  firstSign_map_fourierSequence f _ (derivSignRight_eq_zero_iff f c).1 (derivSignRight_zero c)

/-- The first nonzero left-hand sign of `Der(f)` at `c` is that of `f`. -/
theorem firstSign_map_derivSignLeft_fourierSequence (f : R[X]) (c : R) :
    List.firstSign ((fourierSequence f).map (·.derivSignLeft c)) = f.derivSignLeft c :=
  firstSign_map_fourierSequence f _ (derivSignLeft_eq_zero_iff f c).1 (derivSignLeft_zero c)

/-- The square of a sign is never `-1`. -/
theorem signType_mul_self_ne_neg_one (s : SignType) : s * s ≠ -1 := by
  cases s <;> decide

/-- The sign of a sign is itself. -/
@[simp]
theorem sign_signType (s : SignType) : SignType.sign s = s := by
  cases s <;> rfl

/-- **Budan–Fourier, local form, right side.** Immediately to the right of any point `c`, the
signs of `Der(f)` have as many variations as at `c` (Basu–Pollack–Roy, Lemma 2.36 b), p. 45). -/
theorem signVariationsRight_fourierSequence (f : R[X]) (c : R) :
    signVariationsRight (fourierSequence f) c = signVariationsAt (fourierSequence f) c := by
  induction h : f.natDegree generalizing f with
  | zero => simp [fourierSequence_of_natDegree_eq_zero h]
  | succ n ih =>
    have hd : (derivative f).natDegree = n := by rw [natDegree_derivative, h]; simp
    rw [fourierSequence_of_natDegree_ne_zero (by omega), signVariationsRight_def,
      signVariationsAt_def, List.map_cons, List.map_cons, List.signVariations_cons,
      List.signVariations_cons, firstSign_map_derivSignRight_fourierSequence,
      firstSign_map_eval_fourierSequence, ← signVariationsRight_def, ← signVariationsAt_def,
      ih _ hd, sign_signType]
    by_cases hc : f.eval c = 0
    · rw [derivSignRight_derivative_of_isRoot hc, hc]
      simp [signType_mul_self_ne_neg_one]
    · rw [derivSignRight_eq_sign_eval _ hc]

/-- **Budan–Fourier, local form, left side.** Immediately to the left of any point `c`, the
signs of `Der(f)` have as many variations as at `c` plus the multiplicity of `c` as a root of
`f` plus a nonnegative even number (Basu–Pollack–Roy, Lemma 2.36 a), p. 45). -/
theorem exists_signVariationsLeft_fourierSequence (f : R[X]) (c : R) :
    ∃ k : ℕ, signVariationsLeft (fourierSequence f) c =
      signVariationsAt (fourierSequence f) c + f.rootMultiplicity c + 2 * k := by
  induction h : f.natDegree generalizing f with
  | zero =>
    refine ⟨0, ?_⟩
    rw [fourierSequence_of_natDegree_eq_zero h, eq_C_of_natDegree_eq_zero h]
    simp [rootMultiplicity_C]
  | succ n ih =>
    have hd : (derivative f).natDegree = n := by rw [natDegree_derivative, h]; simp
    have hf : f ≠ 0 := by rintro rfl; simp at h
    have hf' := derivative_ne_zero_of_natDegree_ne_zero (f := f) (by omega)
    obtain ⟨k, hk⟩ := ih _ hd
    rw [fourierSequence_of_natDegree_ne_zero (by omega), signVariationsLeft_def,
      signVariationsAt_def, List.map_cons, List.map_cons, List.signVariations_cons,
      List.signVariations_cons, firstSign_map_derivSignLeft_fourierSequence,
      firstSign_map_eval_fourierSequence, ← signVariationsLeft_def, ← signVariationsAt_def, hk,
      sign_signType]
    by_cases hc : f.eval c = 0
    · have hm := derivative_rootMultiplicity_of_root (p := f) hc
      have hm1 : 1 ≤ f.rootMultiplicity c := (rootMultiplicity_pos hf).2 hc
      have hs : f.derivSignLeft c ≠ 0 := by rwa [ne_eq, derivSignLeft_eq_zero_iff]
      refine ⟨k, ?_⟩
      rw [derivSignLeft_derivative_of_isRoot hc, hc, hm, mul_neg]
      have : f.derivSignLeft c * f.derivSignLeft c = 1 := by
        revert hs; cases f.derivSignLeft c <;> decide
      simp only [this, sign_zero, zero_mul, ite_true, show ¬((0 : SignType) = -1) by decide,
        ite_false]
      omega
    · rw [derivSignLeft_eq_sign_eval _ hc, rootMultiplicity_eq_zero hc,
        derivSignLeft_def (derivative f)]
      have hs : SignType.sign (f.eval c) ≠ 0 := by rwa [ne_eq, sign_eq_zero_iff]
      have ht : (derivative f).derivSignRight c ≠ 0 := by
        rwa [ne_eq, derivSignRight_eq_zero_iff]
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' ((derivative f).rootMultiplicity c)
      · refine ⟨k + m, ?_⟩
        rw [hm, pow_mul]
        simp only [neg_one_sq, one_pow, one_mul]
        split <;> omega
      · rw [hm, pow_succ, pow_mul]
        simp only [neg_one_sq, one_pow, one_mul, neg_one_mul, mul_neg]
        have hst : SignType.sign (f.eval c) * (derivative f).derivSignRight c = -1 ∨
            SignType.sign (f.eval c) * (derivative f).derivSignRight c = 1 := by
          revert hs ht
          cases SignType.sign (f.eval c) <;> cases (derivative f).derivSignRight c <;> decide
        rcases hst with hst | hst <;> rw [hst]
        · exact ⟨k + m, by simp; omega⟩
        · exact ⟨k + m + 1, by simp; omega⟩

/-- Every entry of the Fourier sequence of a nonzero polynomial is nonzero. -/
theorem ne_zero_of_mem_fourierSequence {f : R[X]} (hf : f ≠ 0) {q : R[X]}
    (hq : q ∈ fourierSequence f) : q ≠ 0 := by
  rw [fourierSequence_def, List.mem_map] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  intro h0
  have := congrArg (fun p : R[X] => p.coeff (f.natDegree - i)) h0
  simp only [coeff_iterate_derivative, Nat.sub_add_cancel hi, coeff_zero] at this
  rw [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at this
  rcases this with h | h
  · exact absurd h (Nat.descFactorial_pos.2 hi).ne'
  · exact hf (leadingCoeff_eq_zero.1 h)

omit [Field R] [IsStrictOrderedRing R] in
/-- The number of roots in `(a, b]` is additive in the interval. -/
theorem countP_Ioc_add (s : Multiset R) {a c b : R} (hac : a ≤ c) (hcb : c ≤ b) :
    s.countP (fun x => a < x ∧ x ≤ b) =
      s.countP (fun x => a < x ∧ x ≤ c) + s.countP (fun x => c < x ∧ x ≤ b) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.countP_cons, ih]
    rcases le_or_gt x c with hx | hx
    · have h1 : (a < x ∧ x ≤ b) ↔ (a < x ∧ x ≤ c) :=
        ⟨fun h => ⟨h.1, hx⟩, fun h => ⟨h.1, hx.trans hcb⟩⟩
      have h2 : ¬ (c < x ∧ x ≤ b) := fun h => (not_lt.2 hx) h.1
      simp only [h1, h2, ite_false]
      omega
    · have h1 : (a < x ∧ x ≤ b) ↔ (c < x ∧ x ≤ b) :=
        ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨hac.trans_lt hx, h.2⟩⟩
      have h2 : ¬ (a < x ∧ x ≤ c) := fun h => (not_le.2 hx) h.2
      simp only [h1, h2, ite_false]
      omega

/-- A list has fewer sign variations than entries. -/
theorem _root_.List.signVariations_le_length_sub_one {α : Type*} [Zero α] [LinearOrder α]
    (l : List α) : l.signVariations ≤ l.length - 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.signVariations_cons]
    rcases l with _ | ⟨b, l⟩
    · simp
    · simp only [List.length_cons] at ih ⊢
      split <;> omega

omit [Field R] [IsStrictOrderedRing R] in
/-- The number of roots greater than `a` splits at `b ≥ a`. -/
theorem countP_Ioi_eq_add (s : Multiset R) {a b : R} (hab : a ≤ b) :
    s.countP (a < ·) = s.countP (fun x => a < x ∧ x ≤ b) + s.countP (b < ·) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.countP_cons, ih]
    rcases le_or_gt x b with hx | hx
    · have h1 : (a < x ∧ x ≤ b) ↔ a < x := ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
      simp only [h1, not_lt.2 hx, ite_false]
      omega
    · simp only [hx, hab.trans_lt hx, true_and, not_le.2 hx, ite_false, ite_true]
      omega

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The coefficient of `x^{n-i}` in `f⁽ⁱ⁾` is `n!/(n-i)!` times the leading coefficient. -/
theorem coeff_iterate_derivative_natDegree_sub (f : R[X]) {i : ℕ} (hi : i ≤ f.natDegree) :
    (derivative^[i] f).coeff (f.natDegree - i) = f.natDegree.descFactorial i • f.leadingCoeff := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hi, leadingCoeff]

/-- For `i ≤ natDegree f`, the leading coefficient of `f⁽ⁱ⁾` is `n!/(n-i)!` times that of
`f`. -/
theorem leadingCoeff_iterate_derivative (f : R[X]) {i : ℕ} (hi : i ≤ f.natDegree) :
    (derivative^[i] f).leadingCoeff = f.natDegree.descFactorial i • f.leadingCoeff := by
  by_cases hf : f = 0
  · simp [hf]
  have hc := coeff_iterate_derivative_natDegree_sub f hi
  have hne : (derivative^[i] f).coeff (f.natDegree - i) ≠ 0 := by
    rw [hc, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hi).ne')
      (leadingCoeff_ne_zero.2 hf)
  have hd : (derivative^[i] f).natDegree = f.natDegree - i :=
    le_antisymm (natDegree_iterate_derivative f i) (le_natDegree_of_ne_zero hne)
  rw [leadingCoeff, hd, hc]

/-- A list of entries of one sign has no sign variation. -/
theorem _root_.List.signVariations_eq_zero_of_forall_sign_eq {α : Type*} [Zero α]
    [LinearOrder α] {l : List α} {s : SignType} (h : ∀ x ∈ l, SignType.sign x = s) :
    l.signVariations = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.signVariations_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    have ha := h a List.mem_cons_self
    rcases l with _ | ⟨b, l⟩
    · simp
    · by_cases hb : b = 0
      · subst hb
        have : s = 0 := by rw [← h 0 (by simp)]; simp
        simp [this] at ha
        simp [ha]
      · rw [List.firstSign_cons_of_ne_zero _ hb, h b (by simp), ha]
        cases s <;> decide

/-- At `+∞` the Fourier sequence has no sign variation: all derivatives have leading
coefficients of the sign of the leading coefficient of `f`. -/
theorem signVariationsAtTop_fourierSequence (f : R[X]) :
    signVariationsAtTop (fourierSequence f) = 0 := by
  rw [signVariationsAtTop_def]
  refine List.signVariations_eq_zero_of_forall_sign_eq (s := SignType.sign f.leadingCoeff) ?_
  intro x hx
  rw [fourierSequence_def, List.map_map, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  rw [Function.comp_apply, leadingCoeff_iterate_derivative f hi, nsmul_eq_mul, sign_mul,
    sign_pos (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hi)), one_mul]

/-- At `0` the signs of the Fourier sequence are the signs of the coefficients of `f`, in
increasing degree, so their variations are the variations of the coefficients. -/
theorem signVariationsAt_fourierSequence_zero (f : R[X]) :
    signVariationsAt (fourierSequence f) 0 = f.signVariations := by
  by_cases hf : f = 0
  · simp [hf, fourierSequence_of_natDegree_eq_zero natDegree_zero]
  rw [Polynomial.signVariations, coeffList_of_ne_zero hf, List.map_reverse,
    List.signVariations_reverse, signVariationsAt_def, fourierSequence_def, List.map_map]
  apply List.signVariations_congr
  simp only [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, sign_mul,
    sign_pos (Nat.cast_pos.2 (Nat.factorial_pos i)), one_mul]

end OrderedField

section RealClosed

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Budan–Fourier on an interval free of roots of the derivatives.** -/
theorem budan_fourier_of_forall_eval_ne_zero {f : R[X]} {a b : R} (hab : a < b)
    (h : ∀ x ∈ Set.Ioo a b, ∀ q ∈ fourierSequence f, q.eval x ≠ 0) :
    ∃ k : ℕ, signVariationsAt (fourierSequence f) a =
      signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) +
        2 * k := by
  obtain ⟨u, hau, hu⟩ := exists_signVariationsRight (fourierSequence f) a
  obtain ⟨l, hlb, hl⟩ := exists_signVariationsLeft (fourierSequence f) b
  obtain ⟨k, hk⟩ := exists_signVariationsLeft_fourierSequence f b
  obtain ⟨x, hx⟩ := exists_between (lt_min hau hab)
  obtain ⟨y, hy⟩ := exists_between (max_lt hlb hab)
  have hxy : signVariationsAt (fourierSequence f) x = signVariationsAt (fourierSequence f) y := by
    have hmem : ∀ z, min x y ≤ z → z ≤ max x y → z ∈ Set.Ioo a b := fun z h1 h2 =>
      ⟨lt_of_lt_of_le (lt_min hx.1 (lt_of_le_of_lt (le_max_right _ _) hy.1)) h1,
        lt_of_le_of_lt h2 (max_lt (lt_of_lt_of_le hx.2 (min_le_right _ _)) hy.2)⟩
    rcases le_total x y with hle | hle
    · exact signVariationsAt_const _ hle fun q hq z hz =>
        h z (hmem z ((min_le_left _ _).trans hz.1) (hz.2.trans (le_max_right _ _))) q hq
    · exact (signVariationsAt_const _ hle fun q hq z hz =>
        h z (hmem z ((min_le_right _ _).trans hz.1) (hz.2.trans (le_max_left _ _))) q hq).symm
  have hN : f.roots.countP (fun x => a < x ∧ x ≤ b) = f.rootMultiplicity b := by
    by_cases hf : f = 0
    · simp [hf]
    rw [← count_roots]
    refine Multiset.countP_congr rfl fun z hz => ?_
    simp only [eq_iff_iff]
    refine ⟨fun hz' => ?_, fun hz' => ⟨hz' ▸ hab, hz'.ge⟩⟩
    by_contra hzb
    have hroot := (mem_roots hf).1 hz
    exact h z ⟨hz'.1, lt_of_le_of_ne hz'.2 (Ne.symm hzb)⟩ f (by simp [fourierSequence_eq_cons])
      hroot
  refine ⟨k, ?_⟩
  rw [← signVariationsRight_fourierSequence, ← hu x ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩,
    hxy, hl y ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2⟩, hk, hN]

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- The Fourier sequence has at most `natDegree f` sign variations at `-∞`. -/
theorem signVariationsAtBot_fourierSequence_le (f : R[X]) :
    signVariationsAtBot (fourierSequence f) ≤ f.natDegree := by
  rw [signVariationsAtBot_def]
  refine (List.signVariations_le_length_sub_one _).trans ?_
  simp


/-- **Budan–Fourier theorem.** Let `a ≤ b` in a real closed field. The number of sign
variations of `Der(f) = (f, f', …, f⁽ⁿ⁾)` at `a` exceeds that at `b` by the number of roots of
`f` in `(a, b]`, counted with multiplicity, plus a nonnegative even number (Basu–Pollack–Roy,
Theorem 2.35, pp. 44–45, for `a < b`). No hypothesis on `f(a)`, `f(b)` is needed; for `f = 0`
both counts vanish, and for `a = b` the interval is empty and the even number is `0`. -/
theorem budan_fourier (f : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ k : ℕ, signVariationsAt (fourierSequence f) a =
      signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) +
        2 * k := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨0, by
      rw [Multiset.countP_eq_zero.2 fun _ _ hx => (hx.1.trans_le hx.2).false, add_zero,
        mul_zero, add_zero]⟩
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf, fourierSequence_of_natDegree_eq_zero natDegree_zero]⟩
  set P := (fourierSequence f).prod
  have hP : P ≠ 0 := List.prod_ne_zero fun h => ne_zero_of_mem_fourierSequence hf h rfl
  have hev : ∀ x, ∀ q ∈ fourierSequence f, q.eval x = 0 → x ∈ P.roots.toFinset := by
    intro x q hq h0
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_list_prod, List.prod_eq_zero_iff]
    exact List.mem_map.2 ⟨q, hq, h0⟩
  suffices H : ∀ n (a b : R), a < b →
      (P.roots.toFinset.filter fun x => a < x ∧ x < b).card = n →
      ∃ k : ℕ, signVariationsAt (fourierSequence f) a =
        signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) +
          2 * k from H _ a b hab rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab hn
  by_cases hc : ∃ c ∈ P.roots.toFinset, a < c ∧ c < b
  · obtain ⟨c, hcS, hac, hcb⟩ := hc
    have hlt₁ : (P.roots.toFinset.filter fun x => a < x ∧ x < c).card < n := by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨c, ?_, ?_⟩)
      · exact Finset.monotone_filter_right _ fun x _ hx => ⟨hx.1, hx.2.trans hcb⟩
      · exact Finset.mem_filter.2 ⟨hcS, hac, hcb⟩
      · simp
    have hlt₂ : (P.roots.toFinset.filter fun x => c < x ∧ x < b).card < n := by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨c, ?_, ?_⟩)
      · exact Finset.monotone_filter_right _ fun x _ hx => ⟨hac.trans hx.1, hx.2⟩
      · exact Finset.mem_filter.2 ⟨hcS, hac, hcb⟩
      · simp
    obtain ⟨k₁, h₁⟩ := ih _ hlt₁ a c hac rfl
    obtain ⟨k₂, h₂⟩ := ih _ hlt₂ c b hcb rfl
    exact ⟨k₁ + k₂, by rw [countP_Ioc_add _ hac.le hcb.le]; omega⟩
  · exact budan_fourier_of_forall_eval_ne_zero hab fun x hx q hq h0 =>
      hc ⟨x, hev x q hq h0, hx.1, hx.2⟩

/-- **Budan–Fourier theorem on `(a, +∞)`.** The variations of `Der(f)` at `a` exceed those at
`+∞`, computed from the leading coefficients, by the number of roots of `f` greater than `a`
plus a nonnegative even number (Basu–Pollack–Roy, Theorem 2.35, pp. 44–45). With `a = 0` this
is Descartes' rule of signs. -/
theorem budan_fourier_atTop (f : R[X]) (a : R) :
    ∃ k : ℕ, signVariationsAt (fourierSequence f) a =
      signVariationsAtTop (fourierSequence f) + f.roots.countP (a < ·) + 2 * k := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf, fourierSequence_of_natDegree_eq_zero natDegree_zero]⟩
  obtain ⟨B, hB, hroots⟩ := exists_atTop (fourierSequence f) fun _ hq =>
    ne_zero_of_mem_fourierSequence hf hq
  have hb : a < max a B + 1 := by linarith [le_max_left a B]
  obtain ⟨k, hk⟩ := budan_fourier f hb.le
  refine ⟨k, ?_⟩
  rw [hk, hB _ (by linarith [le_max_right a B])]
  congr 2
  refine Multiset.countP_congr rfl fun x hx => ?_
  have := hroots f (by simp [fourierSequence_eq_cons]) x ((mem_roots hf).1 hx)
  simp only [eq_iff_iff, and_iff_left_iff_imp]
  intro
  linarith [le_max_right a B]

/-- **Budan–Fourier theorem on `(-∞, b]`.** The variations of `Der(f)` at `-∞`, computed from
the leading coefficients and the parities of the degrees, exceed those at `b` by the number of
roots of `f` at most `b` plus a nonnegative even number (Basu–Pollack–Roy, Theorem 2.35,
pp. 44–45). -/
theorem budan_fourier_atBot (f : R[X]) (b : R) :
    ∃ k : ℕ, signVariationsAtBot (fourierSequence f) =
      signVariationsAt (fourierSequence f) b + f.roots.countP (· ≤ b) + 2 * k := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf, fourierSequence_of_natDegree_eq_zero natDegree_zero]⟩
  obtain ⟨B, hB, hroots⟩ := exists_atBot (fourierSequence f) fun _ hq =>
    ne_zero_of_mem_fourierSequence hf hq
  have ha : min b B - 1 < b := by linarith [min_le_left b B]
  obtain ⟨k, hk⟩ := budan_fourier f ha.le
  refine ⟨k, ?_⟩
  rw [← hB (min b B - 1) (by linarith [min_le_right b B]), hk]
  congr 2
  refine Multiset.countP_congr rfl fun x hx => ?_
  have := hroots f (by simp [fourierSequence_eq_cons]) x ((mem_roots hf).1 hx)
  simp only [eq_iff_iff, and_iff_right_iff_imp]
  intro
  linarith [min_le_right b B]

/-- **Budan–Fourier theorem on the whole line.** The variations of `Der(f)` at `-∞` exceed those
at `+∞` by the number of roots of `f` in `R` plus a nonnegative even number
(Basu–Pollack–Roy, Theorem 2.35, pp. 44–45). -/
theorem budan_fourier_atBot_atTop (f : R[X]) :
    ∃ k : ℕ, signVariationsAtBot (fourierSequence f) =
      signVariationsAtTop (fourierSequence f) + Multiset.card f.roots + 2 * k := by
  obtain ⟨k₁, h₁⟩ := budan_fourier_atBot f 0
  obtain ⟨k₂, h₂⟩ := budan_fourier_atTop f 0
  refine ⟨k₁ + k₂, ?_⟩
  rw [Multiset.card_eq_countP_add_countP (· ≤ (0 : R))]
  simp only [not_le] at *
  omega

end RealClosed

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! The inequality parts of the Budan–Fourier theorem hold over every ordered field: the roots
of `f` in `R` are among its roots in a real closure of `R` (TauCeti's
`TauCeti.RealClosure.exists_realClosure`), and the order embedding keeps the sign variations
of the Fourier sequence. Their parity parts need real closedness: for `f = x² - 2` over `ℚ` the
sequence `(x² - 2, 2x, 2)` has one sign variation at `0`, none at `2`, and `f` has no root in
`(0, 2] ∩ ℚ`. -/

/-- **Budan–Fourier inequality.** Let `a ≤ b` in an ordered field. The number of roots of `f`
in `(a, b]`, counted with multiplicity, is at most the drop of the sign variations of
`Der(f) = (f, f', …, f⁽ⁿ⁾)` from `a` to `b` (Basu–Pollack–Roy, Theorem 2.35, pp. 44–45). -/
theorem budan_fourier_le (f : R[X]) {a b : R} (hab : a ≤ b) :
    signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) ≤
      signVariationsAt (fourierSequence f) a := by
  obtain ⟨Rc, _, _, _, _, φ, hφ, -⟩ := TauCeti.RealClosure.exists_realClosure R
  obtain ⟨k, hk⟩ := budan_fourier (f.map φ) (hφ.monotone hab)
  rw [fourierSequence_map hφ.injective, signVariationsAt_map _ _ hφ,
    signVariationsAt_map _ _ hφ] at hk
  have h := countP_roots_le_countP_roots_map (fun y => φ a < y ∧ y ≤ φ b) hφ.injective f
  simp only [hφ.lt_iff_lt, hφ.le_iff_le] at h
  omega

/-- **Budan–Fourier inequality on `(a, +∞)`.** Over an ordered field, the number of roots of
`f` greater than `a` is at most the drop of the sign variations of `Der(f)` from `a` to `+∞`
(Basu–Pollack–Roy, Theorem 2.35, pp. 44–45). -/
theorem budan_fourier_atTop_le (f : R[X]) (a : R) :
    signVariationsAtTop (fourierSequence f) + f.roots.countP (a < ·) ≤
      signVariationsAt (fourierSequence f) a := by
  obtain ⟨Rc, _, _, _, _, φ, hφ, -⟩ := TauCeti.RealClosure.exists_realClosure R
  obtain ⟨k, hk⟩ := budan_fourier_atTop (f.map φ) (φ a)
  rw [fourierSequence_map hφ.injective, signVariationsAt_map _ _ hφ,
    signVariationsAtTop_map _ _ hφ] at hk
  have h := countP_roots_le_countP_roots_map (fun y : Rc => φ a < y) hφ.injective f
  simp only [hφ.lt_iff_lt] at h
  omega

/-- **Budan–Fourier inequality on `(-∞, b]`.** Over an ordered field, the number of roots of
`f` at most `b` is at most the drop of the sign variations of `Der(f)` from `-∞` to `b`
(Basu–Pollack–Roy, Theorem 2.35, pp. 44–45). -/
theorem budan_fourier_atBot_le (f : R[X]) (b : R) :
    signVariationsAt (fourierSequence f) b + f.roots.countP (· ≤ b) ≤
      signVariationsAtBot (fourierSequence f) := by
  obtain ⟨Rc, _, _, _, _, φ, hφ, -⟩ := TauCeti.RealClosure.exists_realClosure R
  obtain ⟨k, hk⟩ := budan_fourier_atBot (f.map φ) (φ b)
  rw [fourierSequence_map hφ.injective, signVariationsAt_map _ _ hφ,
    signVariationsAtBot_map _ _ hφ] at hk
  have h := countP_roots_le_countP_roots_map (fun y : Rc => y ≤ φ b) hφ.injective f
  simp only [hφ.le_iff_le] at h
  omega

/-- **Budan–Fourier inequality on the whole line.** Over an ordered field, the number of roots
of `f` is at most the drop of the sign variations of `Der(f)` from `-∞` to `+∞`
(Basu–Pollack–Roy, Theorem 2.35, pp. 44–45). -/
theorem budan_fourier_atBot_atTop_le (f : R[X]) :
    signVariationsAtTop (fourierSequence f) + Multiset.card f.roots ≤
      signVariationsAtBot (fourierSequence f) := by
  have h₁ := budan_fourier_atBot_le f 0
  have h₂ := budan_fourier_atTop_le f 0
  rw [Multiset.card_eq_countP_add_countP (· ≤ (0 : R))]
  simp only [not_le] at *
  omega

/-- **Budan–Fourier theorem on the whole line, exact case.** If all roots of `f` lie in the
ordered field `R`, the variations of `Der(f)` at `-∞` exceed those at `+∞` by exactly the
number of roots (Basu–Pollack–Roy, Remark 2.38, p. 47). -/
theorem budan_fourier_atBot_atTop_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) :
    signVariationsAtBot (fourierSequence f) =
      signVariationsAtTop (fourierSequence f) + Multiset.card f.roots := by
  have := budan_fourier_atBot_atTop_le f
  have := signVariationsAtBot_fourierSequence_le f
  omega

/-- **Budan–Fourier theorem, exact case.** If all roots of `f` lie in the ordered field `R`,
the drop of the sign variations of `Der(f)` from `a` to `b`, for `a ≤ b`, is exactly the number
of roots in `(a, b]` (Basu–Pollack–Roy, Remark 2.38, p. 47). -/
theorem budan_fourier_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) {a b : R} (hab : a ≤ b) :
    signVariationsAt (fourierSequence f) a =
      signVariationsAt (fourierSequence f) b + f.roots.countP (fun x => a < x ∧ x ≤ b) := by
  have h₁ := budan_fourier_atBot_le f a
  have h₂ := budan_fourier_le f hab
  have h₃ := budan_fourier_atTop_le f b
  have hc := Multiset.card_eq_countP_add_countP (· ≤ a) f.roots
  have hs := countP_Ioi_eq_add f.roots hab
  simp only [not_le] at hc
  have := signVariationsAtBot_fourierSequence_le f
  omega

/-- **Budan–Fourier theorem on `(a, +∞)`, exact case.** The roots of `f` all lie in the
ordered field `R` (Basu–Pollack–Roy, Remark 2.38, p. 47). -/
theorem budan_fourier_atTop_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) (a : R) :
    signVariationsAt (fourierSequence f) a =
      signVariationsAtTop (fourierSequence f) + f.roots.countP (a < ·) := by
  have h₁ := budan_fourier_atBot_le f a
  have h₃ := budan_fourier_atTop_le f a
  have hc := Multiset.card_eq_countP_add_countP (· ≤ a) f.roots
  simp only [not_le] at hc
  have := signVariationsAtBot_fourierSequence_le f
  omega

/-- **Budan–Fourier theorem on `(-∞, b]`, exact case.** The roots of `f` all lie in the
ordered field `R` (Basu–Pollack–Roy, Remark 2.38, p. 47). -/
theorem budan_fourier_atBot_of_card_roots_eq_natDegree (f : R[X])
    (hf : Multiset.card f.roots = f.natDegree) (b : R) :
    signVariationsAtBot (fourierSequence f) =
      signVariationsAt (fourierSequence f) b + f.roots.countP (· ≤ b) := by
  have h₁ := budan_fourier_atBot_le f b
  have h₃ := budan_fourier_atTop_le f b
  have hc := Multiset.card_eq_countP_add_countP (· ≤ b) f.roots
  simp only [not_le] at hc
  have := signVariationsAtBot_fourierSequence_le f
  omega

end OrderedField

end BudanFourier

section Descartes

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Descartes' rule of signs.** Over a real closed field, the number `Var(f)` of sign
variations of the coefficients of `f` is the number `pos(f)` of positive roots of `f`, counted
with multiplicity, plus a nonnegative even number (Basu–Pollack–Roy, Theorem 2.33, p. 44;
Mignotte, Theorem 5.5, p. 197). For `f = 0` both sides vanish. -/
theorem exists_signVariations_eq_countP_pos_add_two_mul (f : R[X]) :
    ∃ k : ℕ, f.signVariations = f.roots.countP (0 < ·) + 2 * k := by
  obtain ⟨k, hk⟩ := budan_fourier_atTop f 0
  rw [signVariationsAt_fourierSequence_zero, signVariationsAtTop_fourierSequence, zero_add] at hk
  exact ⟨k, hk⟩

/-- The difference `Var(f) - pos(f)` is even (Basu–Pollack–Roy, Theorem 2.33, p. 44). -/
theorem even_signVariations_sub_countP_pos (f : R[X]) :
    Even (f.signVariations - f.roots.countP (0 < ·)) := by
  obtain ⟨k, hk⟩ := exists_signVariations_eq_countP_pos_add_two_mul f
  exact ⟨k, by omega⟩

/-- If the coefficients of `f` have exactly one sign variation, `f` has exactly one positive
root counted with multiplicity (Mignotte, Complement to Theorem 5.5, p. 197). -/
theorem countP_pos_roots_eq_one_of_signVariations_eq_one {f : R[X]}
    (hf : f.signVariations = 1) : f.roots.countP (0 < ·) = 1 := by
  obtain ⟨k, hk⟩ := exists_signVariations_eq_countP_pos_add_two_mul f
  have := f.roots_countP_pos_le_signVariations
  omega

/-- If the coefficients of `f` have exactly one sign variation, `f` has a unique positive root,
and this root is simple (Mignotte, Complement to Theorem 5.5, p. 197). -/
theorem existsUnique_pos_root_of_signVariations_eq_one {f : R[X]}
    (hf : f.signVariations = 1) :
    ∃ x, 0 < x ∧ f.IsRoot x ∧ f.rootMultiplicity x = 1 ∧
      ∀ y, 0 < y → f.IsRoot y → y = x := by
  have h1 := countP_pos_roots_eq_one_of_signVariations_eq_one hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at h1
  obtain ⟨x, hx⟩ := h1
  have hxm : x ∈ f.roots.filter (0 < ·) := by simp [hx]
  rw [Multiset.mem_filter] at hxm
  refine ⟨x, hxm.2, (mem_roots hf0).1 hxm.1, ?_, fun y hy hry => ?_⟩
  · rw [← count_roots, ← Multiset.count_filter_of_pos (p := (0 < ·)) hxm.2, hx]
    simp
  · have : y ∈ f.roots.filter (0 < ·) := Multiset.mem_filter.2 ⟨(mem_roots hf0).2 hry, hy⟩
    rw [hx] at this
    simpa using this

end Descartes

end Polynomial

end POLY
