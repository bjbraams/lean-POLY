/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Homogenizing a monomial order

Let `m` be a monomial order on `F[x₁, …, xₙ]`. The order `m.liftSucc` on `F[x₀, x₁, …, xₙ]`
compares the exponents of `x₁, …, xₙ` by `m` and breaks ties by the exponent of `x₀`. On
homogeneous polynomials it is compatible with dehomogenization `x₀ = 1`: the leading monomial of
the dehomogenization of a nonzero homogeneous polynomial `p` is obtained from the leading monomial
of `p` by deleting the exponent of `x₀` (`POLY.MonomialOrder.degree_dehomogenize_zero`). Since all
monomials of a homogeneous polynomial have the same degree, `m.liftSucc` agrees on them with the
order that compares total degree first, the extension used by Dubé and Mayr–Ritscher.

## Main definitions

* `POLY.MonomialOrder.liftSucc`: the monomial order on `n + 1` variables comparing the last `n`
  exponents by `m`, then the first exponent.

## Main results

* `POLY.MonomialOrder.liftSucc_le_iff`: the comparison in `m.liftSucc`.
* `POLY.MonomialOrder.degree_dehomogenize_zero`: leading monomials and dehomogenization.

This file uses `TauCeti.dehomogenize` and its coefficient formula from TauCeti.

## References

* Y. Liang, *Degree bounds for Gröbner bases of modules*, arXiv:1905.07517 (2020), §2.5.
-/

public section

namespace POLY

namespace MonomialOrder

open _root_.MvPolynomial Finsupp
open scoped _root_.MonomialOrder

variable {n : ℕ}

/-- The tail of a sum of exponents. -/
theorem tail_add (a b : Fin (n + 1) →₀ ℕ) : tail (a + b) = tail a + tail b := by
  ext i
  simp [tail_apply]

/-- The tail of the zero exponent. -/
theorem tail_zero : tail (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  ext i
  simp [tail_apply]

/-- The additive embedding of exponents into `m.syn ×ₗ ℕ` underlying `liftSucc m`. -/
@[expose] noncomputable def liftSuccHom (m : _root_.MonomialOrder (Fin n)) :
    (Fin (n + 1) →₀ ℕ) →+ (m.syn ×ₗ ℕ) where
  toFun a := toLex (m.toSyn (tail a), a 0)
  map_zero' := by simp [tail_zero]
  map_add' a b := by simp [tail_add, ← toLex_add]

/-- The value of `liftSuccHom m`. -/
theorem liftSuccHom_apply (m : _root_.MonomialOrder (Fin n)) (a : Fin (n + 1) →₀ ℕ) :
    liftSuccHom m a = toLex (m.toSyn (tail a), a 0) :=
  rfl

/-- Compare the exponents of `x₁, …, xₙ` by `m`, then the exponent of `x₀`. -/
@[expose] noncomputable def liftSucc (m : _root_.MonomialOrder (Fin n)) :
    _root_.MonomialOrder (Fin (n + 1)) where
  syn := AddMonoidHom.mrange (liftSuccHom m)
  isOrderedAddMonoid_syn :=
    { add_le_add_left := fun a b h c ↦ add_le_add_left (α := m.syn ×ₗ ℕ) h c.val }
  toSyn := AddEquiv.ofLeftInverse' (liftSuccHom m)
    (g := fun x ↦ cons (ofLex x).2 (m.toSyn.symm (ofLex x).1))
    (fun a ↦ by simp [liftSuccHom_apply, cons_tail])
  toSyn_monotone := by
    intro a b hab
    apply Prod.Lex.le_iff.2
    have ht : tail a ≤ tail b := fun i ↦ by simpa [tail_apply] using hab i.succ
    rcases lt_or_eq_of_le (m.toSyn_monotone ht) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hab 0⟩

/-- The weak comparison in `m.liftSucc`. -/
theorem liftSucc_le_iff (m : _root_.MonomialOrder (Fin n)) {a b : Fin (n + 1) →₀ ℕ} :
    a ≼[liftSucc m] b ↔ tail a ≺[m] tail b ∨ tail a = tail b ∧ a 0 ≤ b 0 := by
  rw [← m.toSyn.injective.eq_iff]
  exact Prod.Lex.le_iff

/-- Dehomogenizing a monomial at the coordinate `x₀` takes the tail of its exponent. -/
theorem equivFunOnFinite_symm_comp_succAbove_zero (s : Fin (n + 1) →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm (s ∘ (0 : Fin (n + 1)).succAbove) = tail s := by
  ext i
  simp [tail_apply]

/-- The degree of `cons y u` is `y` plus the degree of `u`. -/
theorem degree_cons (y : ℕ) (u : Fin n →₀ ℕ) : (cons y u).degree = y + u.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

/-- **Leading monomials and dehomogenization.** For a nonzero homogeneous polynomial `p`, the
leading monomial of its dehomogenization `x₀ = 1` for `m` is the leading monomial of `p` for
`liftSucc m` with the exponent of `x₀` deleted. -/
theorem degree_dehomogenize_zero {F : Type*} [Field F] (m : _root_.MonomialOrder (Fin n))
    {p : MvPolynomial (Fin (n + 1)) F} {e : ℕ} (hp : p.IsHomogeneous e) (hp0 : p ≠ 0) :
    m.degree (TauCeti.dehomogenize 0 p) = tail ((liftSucc m).degree p) := by
  set D := (liftSucc m).degree p
  have hD : D ∈ p.support := (liftSucc m).degree_mem_support hp0
  have hdeg (s) (hs : s ∈ p.support) : s.degree = e := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.1 hs)
  have hcoeff (s) (hs : s.degree = e) : (TauCeti.dehomogenize 0 p).coeff (tail s) = p.coeff s := by
    rw [← equivFunOnFinite_symm_comp_succAbove_zero]
    exact TauCeti.coeff_dehomogenize_of_isHomogeneous hp 0 hs
  have hDmem : tail D ∈ (TauCeti.dehomogenize 0 p).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff D (hdeg D hD)]
    exact MvPolynomial.mem_support_iff.1 hD
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun u hu ↦ ?_) (m.le_degree hDmem))
  have hue : u.degree ≤ e :=
    (le_totalDegree hu).trans ((TauCeti.totalDegree_dehomogenize_le 0 p).trans hp.totalDegree_le)
  set s := cons (e - u.degree) u
  have hs : s.degree = e := by rw [degree_cons]; omega
  have hsu : tail s = u := tail_cons _ _
  have hsp : s ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, ← hcoeff s hs, hsu]
    exact MvPolynomial.mem_support_iff.1 hu
  rcases (liftSucc_le_iff m).1 ((liftSucc m).le_degree hsp) with h | ⟨h, -⟩
  · rw [← hsu]
    exact h.le
  · rw [← hsu, h]

section Ideal

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {F : Type*} [Field F]

/-- The homogeneous polynomials of degree at most `d` in `F[x₀, …, xₙ]` whose dehomogenization
`x₀ = 1` lies in `S`. -/
def homogenizedSet (S : Set (MvPolynomial (Fin n) F)) (d : ℕ) :
    Set (MvPolynomial (Fin (n + 1)) F) :=
  {q | (∃ e ≤ d, q.IsHomogeneous e) ∧ TauCeti.dehomogenize 0 q ∈ S}

/-- Membership in `homogenizedSet S d`. -/
theorem mem_homogenizedSet {S : Set (MvPolynomial (Fin n) F)} {d : ℕ}
    {q : MvPolynomial (Fin (n + 1)) F} :
    q ∈ homogenizedSet S d ↔ (∃ e ≤ d, q.IsHomogeneous e) ∧ TauCeti.dehomogenize 0 q ∈ S :=
  Iff.rfl

/-- The dehomogenization of the ideal generated by `homogenizedSet S d` lies in the ideal
generated by `S`. -/
theorem dehomogenize_mem_span {S : Set (MvPolynomial (Fin n) F)} {d : ℕ}
    {P : MvPolynomial (Fin (n + 1)) F} (hP : P ∈ Ideal.span (homogenizedSet S d)) :
    TauCeti.dehomogenize 0 P ∈ Ideal.span S := by
  have h := Ideal.mem_map_of_mem (TauCeti.dehomogenize (R := F) 0) hP
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨q, hq, rfl⟩
  exact hq.2

/-- Every element of the ideal generated by polynomials `S` of degree at most `d` is the
dehomogenization of a homogeneous element of the ideal generated by `homogenizedSet S d`. -/
theorem exists_isHomogeneous_mem_span_dehomogenize_eq {S : Set (MvPolynomial (Fin n) F)}
    {d : ℕ} (hS : ∀ b ∈ S, b.totalDegree ≤ d) {f : MvPolynomial (Fin n) F}
    (hf : f ∈ Ideal.span S) :
    ∃ N, ∃ H ∈ Ideal.span (homogenizedSet S d), H.IsHomogeneous N ∧
      TauCeti.dehomogenize 0 H = f := by
  classical
  have hom (p : MvPolynomial (Fin n) F) : ∃ q : MvPolynomial (Fin (n + 1)) F,
      q.IsHomogeneous p.totalDegree ∧ TauCeti.dehomogenize 0 q = p :=
    TauCeti.exists_isHomogeneous_dehomogenize_eq 0 le_rfl
  choose h hh hdh using hom
  obtain ⟨T, hTS, hfT⟩ := Submodule.mem_span_finite_of_mem_span hf
  obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 hfT
  set N := T.sup fun a ↦ (c a).totalDegree + a.totalDegree
  refine ⟨N, ∑ a ∈ T, X 0 ^ (N - ((c a).totalDegree + a.totalDegree)) * h (c a) * h a,
    Ideal.sum_mem _ fun a ha ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_),
    IsHomogeneous.sum _ _ _ fun a ha ↦ ?_, ?_⟩
  · exact ⟨⟨_, hS a (hTS ha), hh a⟩, (hdh a).symm ▸ hTS ha⟩
  · have hle : (c a).totalDegree + a.totalDegree ≤ N :=
      Finset.le_sup (f := fun a ↦ (c a).totalDegree + a.totalDegree) ha
    have := ((isHomogeneous_X_pow (0 : Fin (n + 1))
      (N - ((c a).totalDegree + a.totalDegree))).mul (hh (c a))).mul (hh a)
    convert this using 1
    omega
  · simp only [map_sum, map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
      one_pow, one_mul, hdh, smul_eq_mul]

/-- **Gröbner bases of bounded degree from the homogeneous case** (Liang, Lemma 9). Suppose that
for the order `liftSucc m` the reduced Gröbner basis of every ideal generated by homogeneous
polynomials of degree at most `d` in `F[x₀, …, xₙ]` has total degree at most `B`. Then for every
ideal `I` of `F[x₁, …, xₙ]` generated by polynomials of degree at most `d`, the leading monomial
of every nonzero element of `I` is divisible by the leading monomial of a nonzero element of `I`
of total degree at most `B`. -/
theorem exists_degree_le_degree_totalDegree_le_of_isHomogeneous
    (m : _root_.MonomialOrder (Fin n)) {d B : ℕ}
    (hB : ∀ S' : Set (MvPolynomial (Fin (n + 1)) F), (∀ q ∈ S', ∃ e ≤ d, q.IsHomogeneous e) →
      ∀ G, (liftSucc m).IsReducedGroebnerBasis G (Ideal.span S') → ∀ g ∈ G, g.totalDegree ≤ B)
    {S : Set (MvPolynomial (Fin n) F)} (hS : ∀ b ∈ S, b.totalDegree ≤ d)
    {f : MvPolynomial (Fin n) F} (hf : f ∈ Ideal.span S) (hf0 : f ≠ 0) :
    ∃ g ∈ Ideal.span S, g ≠ 0 ∧ g.totalDegree ≤ B ∧ m.degree g ≤ m.degree f := by
  classical
  set J := Ideal.span (homogenizedSet S d)
  obtain ⟨N, H, hHJ, hH, rfl⟩ := exists_isHomogeneous_mem_span_dehomogenize_eq hS hf
  have hH0 : H ≠ 0 := by rintro rfl; exact hf0 (map_zero _)
  obtain ⟨G, hG⟩ := (liftSucc m).exists_isReducedGroebnerBasis J
  obtain ⟨g, hg, hg0, hle⟩ := hG.isGroebnerBasis.exists_degree_le_degree hHJ hH0
  have hJ : J.IsHomogeneous (weightedHomogeneousSubmodule F (1 : Fin (n + 1) → ℕ)) := by
    refine Ideal.homogeneous_span _ _ fun q hq ↦ ?_
    obtain ⟨⟨e, -, he⟩, -⟩ := mem_homogenizedSet.1 hq
    exact ⟨e, (mem_weightedHomogeneousSubmodule _ _ _ _).2 he⟩
  have hgh : g.IsHomogeneous _ := hG.isWeightedHomogeneous hJ hg
  refine ⟨TauCeti.dehomogenize 0 g, dehomogenize_mem_span (hG.isGroebnerBasis.subset hg),
    TauCeti.dehomogenize_ne_zero_of_isHomogeneous 0 hgh hg0,
    (TauCeti.totalDegree_dehomogenize_le 0 g).trans
      (hB _ (fun q hq ↦ (mem_homogenizedSet.1 hq).1) G hG g hg), ?_⟩
  rw [degree_dehomogenize_zero m hgh hg0, degree_dehomogenize_zero m hH hH0]
  intro i
  simpa [tail_apply] using hle i.succ

end Ideal

end MonomialOrder

end POLY
