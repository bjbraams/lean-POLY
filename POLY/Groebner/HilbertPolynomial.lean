/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import POLY.Groebner.MonomialCount
import Mathlib.Algebra.MvPolynomial.Variables
import POLY.Groebner.KrullDimension
import POLY.Groebner.MonomialGrowth
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# The Hilbert polynomial of a homogeneous ideal

Let `F` be a field, `S = F[x₀, …, xₙ]` and `I ⊆ S` a homogeneous ideal. The Hilbert function
`HF_I(s) = dim_F (S/I)_s` agrees for all large `s` with a polynomial `HP_I ∈ ℚ[s]` of degree at
most `n`, the Hilbert polynomial. If `F` is algebraically closed, then the projective zero set
`V(I) ⊆ ℙⁿ(F)` is empty exactly when `HP_I = 0`, and otherwise `deg HP_I = dim V(I)`
(synopsis item 12.8).

The degree-`s` part `(S/I)_s` is the image in `S/I` of the space of forms of degree `s`; for a
homogeneous ideal this is the graded piece of the quotient. The dimension of the projective
variety `V(I)` is one less than the Krull dimension of the coordinate ring of its affine cone
`{x ∈ Fⁿ⁺¹ | f(x) = 0 for f ∈ I}`, and the dimension statement is expressed through that
coordinate ring. A homogeneous ideal is `Ideal.IsHomogeneous` for Mathlib's grading of `S` by
total degree, `MvPolynomial.gradedAlgebra`.

TauCeti proves that `I` and its ideal of leading terms have the same Hilbert function, for every
monomial order (`MonomialOrder.finrank_map_weightedHomogeneousSubmodule_span_leadingTerm`), and
that `HF_I(s)` is the number of standard monomials of degree `s`
(`MonomialOrder.finrank_map_weightedHomogeneousSubmodule`). With a finite Gröbner basis
(TauCeti's `MonomialOrder.exists_finset_isGroebnerBasis`) these are the monomials of degree `s`
divisible by none of finitely many leading monomials, and their number is eventually a
polynomial of degree at most `n` (`POLY.Finsupp.exists_avoidCount_eq_eval`). The statement on
the empty variety follows from the projective weak Nullstellensatz: `V(I) = ∅` exactly when a
power of every variable lies in `I`, which holds exactly when `I` contains all forms of large
degree.

## Main definitions

* `POLY.MvPolynomial.hilbertFunction I s`: the dimension of the degree-`s` part of `S/I`.
* `POLY.MvPolynomial.IsHilbertPolynomial I P`: `HF_I(s) = P(s)` for all large `s`.
* `POLY.MvPolynomial.projectiveZeroLocus I`: the common zeros of `I` in projective space.

## Main results

* `POLY.MvPolynomial.exists_hilbertFunction_eq_avoidCount`: the Hilbert function counts the
  monomials outside a monomial ideal.
* `POLY.MvPolynomial.projectiveZeroLocus_eq_empty_iff`: the projective weak Nullstellensatz.
* `POLY.MvPolynomial.IsHilbertPolynomial.unique`: the Hilbert polynomial is unique.
* `POLY.MvPolynomial.exists_isHilbertPolynomial`: existence, with degree at most `n`.
* `POLY.MvPolynomial.IsHilbertPolynomial.eq_zero_iff`: `V(I) = ∅` if and only if `HP_I = 0`.
* `POLY.MvPolynomial.IsHilbertPolynomial.ringKrullDim_eq`: for `V(I) ≠ ∅`, the affine cone of
  `V(I)` has dimension `deg HP_I + 1`, that is, `dim V(I) = deg HP_I`.

## References

* D. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, §9.3, Proposition 9,
  p. 492, Definition 10 and Theorem 11, p. 493.
* V. V. Prasolov, *Polynomials*, Theorem 6.1.6, p. 225.
-/

public section

open Filter Finset
open scoped LinearAlgebra.Projectivization

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

attribute [local instance] _root_.MvPolynomial.gradedAlgebra

variable {σ F : Type*} [Field F]

/-- The Hilbert function of an ideal `I` of `F[xᵢ : i ∈ σ]`: `s ↦ dim_F (S/I)_s`, the dimension
of the image in `S/I` of the forms of degree `s`. It is `0` where this image is
infinite-dimensional, which does not happen for finitely many variables. -/
noncomputable def hilbertFunction (I : Ideal (MvPolynomial σ F)) (s : ℕ) : ℕ :=
  Module.finrank F ((homogeneousSubmodule σ F s).map (Ideal.Quotient.mkₐ F I).toLinearMap)

/-- The defining formula of the Hilbert function. -/
theorem hilbertFunction_def (I : Ideal (MvPolynomial σ F)) (s : ℕ) :
    hilbertFunction I s =
      Module.finrank F ((homogeneousSubmodule σ F s).map (Ideal.Quotient.mkₐ F I).toLinearMap) := by
  rw [hilbertFunction]

/-- The Hilbert function of the unit ideal vanishes: the quotient is the zero ring. -/
@[simp]
theorem hilbertFunction_top (s : ℕ) : hilbertFunction (⊤ : Ideal (MvPolynomial σ F)) s = 0 := by
  rw [hilbertFunction_def]
  have : Subsingleton (MvPolynomial σ F ⧸ (⊤ : Ideal (MvPolynomial σ F))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-- `P ∈ ℚ[X]` is a Hilbert polynomial of `I` if `HF_I(s) = P(s)` for all sufficiently large
`s`. -/
def IsHilbertPolynomial (I : Ideal (MvPolynomial σ F)) (P : Polynomial ℚ) : Prop :=
  ∀ᶠ s in atTop, (hilbertFunction I s : ℚ) = P.eval (s : ℚ)

/-- Unfolding lemma for `IsHilbertPolynomial`. -/
theorem isHilbertPolynomial_iff {I : Ideal (MvPolynomial σ F)} {P : Polynomial ℚ} :
    IsHilbertPolynomial I P ↔ ∀ᶠ s in atTop, (hilbertFunction I s : ℚ) = P.eval (s : ℚ) :=
  Iff.rfl

/-- A Hilbert polynomial is unique: two polynomials that agree with the Hilbert function for all
large arguments agree at infinitely many points. -/
theorem IsHilbertPolynomial.unique {I : Ideal (MvPolynomial σ F)} {P Q : Polynomial ℚ}
    (hP : IsHilbertPolynomial I P) (hQ : IsHilbertPolynomial I Q) : P = Q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hP.and hQ)
  refine Polynomial.eq_of_infinite_eval_eq P Q ?_
  refine Set.infinite_of_injective_forall_mem (f := fun s : ℕ ↦ ((s + N : ℕ) : ℚ))
    (fun a b h ↦ by simpa using h) fun s ↦ ?_
  obtain ⟨h₁, h₂⟩ := hN (s + N) (Nat.le_add_left N s)
  simp only [Set.mem_ofPred_eq, ← h₁, ← h₂]

/-- The projective zero set of an ideal `I ⊆ F[xᵢ : i ∈ σ]`: the points of the projective space
`ℙ(F^σ)` whose representatives are common zeros of `I`. For a homogeneous ideal the condition
does not depend on the representative. -/
def projectiveZeroLocus (I : Ideal (MvPolynomial σ F)) : Set (ℙ F (σ → F)) :=
  {p | ∀ f ∈ I, eval p.rep f = 0}

/-- Membership in the projective zero set. -/
theorem mem_projectiveZeroLocus {I : Ideal (MvPolynomial σ F)} {p : ℙ F (σ → F)} :
    p ∈ projectiveZeroLocus I ↔ ∀ f ∈ I, eval p.rep f = 0 :=
  Iff.rfl

/-- For a homogeneous ideal of a polynomial ring in finitely many variables, there is a finite
set `A` of exponents such that the Hilbert function counts the monomials of degree `s` divisible
by no `xᵃ`, `a ∈ A`: the leading monomials of a finite Gröbner basis, for any monomial order. Every
nonzero member of the ideal has a leading monomial divisible by some `xᵃ`. -/
theorem exists_hilbertFunction_eq_avoidCount_and_exists_le [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) :
    ∃ A : Finset (σ →₀ ℕ), (∀ s, hilbertFunction I s = Finsupp.avoidCount A s) ∧
      ∀ p ∈ I, p ≠ 0 → ∃ a ∈ A, a ≤ m.degree p := by
  classical
  obtain ⟨G, hG⟩ := m.exists_finset_isGroebnerBasis I
  refine ⟨{g ∈ G | g ≠ 0}.image m.degree, fun s ↦ ?_, fun p hp hp0 ↦ ?_⟩
  · rw [hilbertFunction_def, ← weightedHomogeneousSubmodule_one,
      MonomialOrder.finrank_map_weightedHomogeneousSubmodule m hI s, Finsupp.avoidCount_def,
      ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    refine congrArg (fun S : Set (σ →₀ ℕ) ↦ Nat.card S) ?_
    ext c
    have hw : (_root_.Finsupp.weight 1) c = c.degree := by
      rw [_root_.Finsupp.degree_eq_weight_one, Pi.one_def]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, coe_filter, mem_filter,
      Finsupp.mem_univ_finsuppAntidiag, hG.mem_standardMonomials_iff, hw, mem_image,
      forall_exists_index, and_imp, Finset.mem_coe]
    exact ⟨fun h ↦ ⟨h.2, fun _ g hg hg0 hga ↦ hga ▸ h.1 g hg hg0⟩,
      fun h ↦ ⟨fun g hg hg0 ↦ h.2 _ g hg hg0 rfl, h.1⟩⟩
  · obtain ⟨g, hg, hg0, hgp⟩ := hG.exists_degree_le_degree hp hp0
    exact ⟨m.degree g, mem_image_of_mem _ (mem_filter.2 ⟨hg, hg0⟩), hgp⟩

/-- For a homogeneous ideal of a polynomial ring in finitely many variables, there is a finite
set `A` of exponents such that the Hilbert function counts the monomials of degree `s` divisible
by no `xᵃ`, `a ∈ A`: the leading monomials of a finite Gröbner basis, for any monomial order. -/
theorem exists_hilbertFunction_eq_avoidCount [Fintype σ] [DecidableEq σ] (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ F)} (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) :
    ∃ A : Finset (σ →₀ ℕ), ∀ s, hilbertFunction I s = Finsupp.avoidCount A s :=
  (exists_hilbertFunction_eq_avoidCount_and_exists_le m hI).imp fun _ h ↦ h.1

/-- If the Hilbert function of an ideal of `F[xᵢ : i ∈ σ]`, for finitely many variables, vanishes
at `s`, then every form of degree `s` lies in the ideal. -/
theorem mem_of_hilbertFunction_eq_zero [Finite σ] {I : Ideal (MvPolynomial σ F)} {s : ℕ}
    (hs : hilbertFunction I s = 0) {f : MvPolynomial σ F} (hf : f.IsHomogeneous s) : f ∈ I := by
  rw [hilbertFunction_def, Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at hs
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hs _ (Submodule.mem_map_of_mem hf))

/-- If every form of degree `s` lies in the ideal, the Hilbert function vanishes at `s`. -/
theorem hilbertFunction_eq_zero_of_forall_mem {I : Ideal (MvPolynomial σ F)} {s : ℕ}
    (h : ∀ f : MvPolynomial σ F, f.IsHomogeneous s → f ∈ I) : hilbertFunction I s = 0 := by
  have hbot : (homogeneousSubmodule σ F s).map (Ideal.Quotient.mkₐ F I).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨f, hf, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h f hf)
  rw [hilbertFunction_def, hbot]
  exact finrank_bot F _

/-- The common zeros in `F^σ` of a homogeneous ideal are stable under scaling. -/
theorem smul_mem_zeroLocus {I : Ideal (MvPolynomial σ F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) {x : σ → F} (hx : x ∈ zeroLocus F I)
    (a : F) : a • x ∈ zeroLocus F I := by
  intro f hf
  rw [← sum_homogeneousComponent f, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [(homogeneousComponent_isHomogeneous d f).aeval_smul_of_algebra,
    hx _ (homogeneousComponent_mem_of_mem hI hf d), smul_zero]

/-- A nonzero common zero in `F^σ` of a homogeneous ideal represents a projective zero. -/
theorem mk_mem_projectiveZeroLocus {I : Ideal (MvPolynomial σ F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) {x : σ → F} (hx0 : x ≠ 0)
    (hx : x ∈ zeroLocus F I) : Projectivization.mk F x hx0 ∈ projectiveZeroLocus I := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F x hx0
  intro f hf
  rw [← ha, Units.smul_def, ← coe_aeval_eq_eval]
  exact smul_mem_zeroLocus hI hx _ f hf

/-- **The projective weak Nullstellensatz.** Over an algebraically closed field, a homogeneous
ideal in finitely many variables has no projective zero exactly when a power of every variable
lies in it. -/
theorem projectiveZeroLocus_eq_empty_iff [IsAlgClosed F] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} (hI : I.IsHomogeneous (homogeneousSubmodule σ F)) :
    projectiveZeroLocus I = ∅ ↔ ∀ i, X i ∈ I.radical := by
  refine ⟨fun h i ↦ ?_, fun h ↦ Set.eq_empty_of_forall_notMem fun p hp ↦ ?_⟩
  · rw [← vanishingIdeal_zeroLocus_eq_radical (K := F), mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_X]
    by_contra hxi
    have hx0 : x ≠ 0 := fun h0 ↦ hxi (by simp [h0])
    exact (Set.eq_empty_iff_forall_notMem.mp h) _ (mk_mem_projectiveZeroLocus hI hx0 hx)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp p.rep_ne_zero
    obtain ⟨k, hk⟩ := h i
    have := hp _ hk
    rw [map_pow, eval_X] at this
    exact pow_ne_zero k hi this

/-- If a power `xᵢ ^ kᵢ` of every variable lies in `I`, then so does every form of degree at
least `∑ kᵢ`. -/
theorem mem_of_X_pow_mem [Fintype σ] [Nonempty σ] {I : Ideal (MvPolynomial σ F)} {k : σ → ℕ}
    (hk : ∀ i, X i ^ k i ∈ I) {s : ℕ} (hs : ∑ i, k i ≤ s) {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous s) : f ∈ I := by
  have hle : Ideal.span ((fun c ↦ monomial c (1 : F)) '' Set.range fun i ↦ Finsupp.single i (k i))
      ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa only [SetLike.mem_coe, X_pow_eq_monomial] using hk i
  refine hle (mem_ideal_span_monomial_image.mpr fun c hc ↦ ?_)
  by_contra! hlt
  have hc' : ∀ i, c i < k i := fun i ↦ by
    simpa [Finsupp.single_le_iff] using hlt _ ⟨i, rfl⟩
  have hdeg : c.degree = s := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hf (mem_support_iff.mp hc)
  rw [Finsupp.degree_eq_sum] at hdeg
  exact absurd (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hc' i) (by omega)

variable {n : ℕ}

/-- **Existence of the Hilbert polynomial.** For a homogeneous ideal `I` of
`F[x₀, …, xₙ]`, the Hilbert function agrees for all large `s` with a polynomial of degree at
most `n`. Cox–Little–O'Shea, §9.3, Definition 10, p. 493 (with Proposition 9, p. 492);
Prasolov, Theorem 6.1.6, p. 225. -/
theorem exists_isHilbertPolynomial {I : Ideal (MvPolynomial (Fin (n + 1)) F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) F)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧ IsHilbertPolynomial I P := by
  obtain ⟨A, hA⟩ := exists_hilbertFunction_eq_avoidCount MonomialOrder.lex hI
  obtain ⟨P, hPn, hP⟩ := Finsupp.exists_avoidCount_eq_eval (Fintype.card_fin (n + 1)) A
  exact ⟨P, hPn, hP.mono fun s hs ↦ by rw [hA, hs]⟩

/-- **The empty projective variety.** Over an algebraically closed field, a homogeneous ideal
of `F[x₀, …, xₙ]` has no projective zero exactly when its Hilbert polynomial is zero.
Cox–Little–O'Shea, §9.3, Theorem 11, p. 493. -/
theorem IsHilbertPolynomial.eq_zero_iff [IsAlgClosed F]
    {I : Ideal (MvPolynomial (Fin (n + 1)) F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) F)) {P : Polynomial ℚ}
    (hP : IsHilbertPolynomial I P) :
    projectiveZeroLocus I = ∅ ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · choose k hk using (projectiveZeroLocus_eq_empty_iff hI).mp h
    refine hP.unique (eventually_atTop.mpr ⟨∑ i, k i, fun s hs ↦ ?_⟩)
    rw [hilbertFunction_eq_zero_of_forall_mem fun f hf ↦ mem_of_X_pow_mem hk hs hf]
    simp
  · subst h
    obtain ⟨s, hs⟩ := hP.exists
    have hs0 : hilbertFunction I s = 0 := by
      rw [Polynomial.eval_zero] at hs
      exact_mod_cast hs
    refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp p.rep_ne_zero
    have := hp _ (mem_of_hilbertFunction_eq_zero hs0 (isHomogeneous_X_pow i s))
    rw [map_pow, eval_X] at this
    exact pow_ne_zero s hi this


/-- **Lower bound for the Hilbert function.** If no nonzero member of `I` involves only the
variables in `T`, then the monomials of degree `s` in these variables are linearly independent
modulo `I`, so the Hilbert function in degree `s` is at least their number. -/
theorem card_finsuppAntidiag_le_hilbertFunction [Finite σ] [DecidableEq σ]
    {I : Ideal (MvPolynomial σ F)} {T : Finset σ}
    (hT : ∀ p : MvPolynomial σ F, p ∈ I → (p.vars : Set σ) ⊆ T → p = 0) (s : ℕ) :
    #(T.finsuppAntidiag s) ≤ hilbertFunction I s := by
  classical
  set mk := Ideal.Quotient.mkₐ F I
  set W := (homogeneousSubmodule σ F s).map mk.toLinearMap
  have hmem (c : T.finsuppAntidiag s) : mk (monomial (c : σ →₀ ℕ) 1) ∈ W := by
    refine Submodule.mem_map_of_mem (isHomogeneous_monomial _ ?_)
    exact (mem_finsuppAntidiag'.1 c.2).1
  let v : T.finsuppAntidiag s → W := fun c ↦ ⟨_, hmem c⟩
  have hv : LinearIndependent F v := by
    refine Fintype.linearIndependent_iff.2 fun a ha c ↦ ?_
    set p := ∑ c : T.finsuppAntidiag s, monomial (c : σ →₀ ℕ) (a c)
    have hp : p ∈ I := by
      have h := congrArg Subtype.val ha
      simp only [v, Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at h
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk F, ← h, map_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
    have hvars : (p.vars : Set σ) ⊆ T := by
      intro i hi
      obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).1 (Finset.mem_coe.1 hi)
      obtain ⟨c, -, hc⟩ := mem_biUnion.1 (support_sum hd)
      have hcd := support_monomial_subset hc
      rw [Finset.mem_singleton] at hcd
      subst hcd
      exact (mem_finsuppAntidiag.1 c.2).2 hid
    have h0 := congrArg (fun q : MvPolynomial σ F ↦ q.coeff (c : σ →₀ ℕ)) (hT p hp hvars)
    simp only [p, coeff_sum, coeff_monomial, ← Subtype.ext_iff] at h0
    simpa using h0
  rw [hilbertFunction_def]
  simpa using hv.fintype_card_le_finrank

/-- If `J` is a proper ideal, no nonzero member of `J` is a constant. -/
theorem eq_zero_of_vars_subset_empty {J : Ideal (MvPolynomial σ F)} (hJ : J ≠ ⊤)
    {p : MvPolynomial σ F} (hp : p ∈ J) (hpT : (p.vars : Set σ) ⊆ ((∅ : Finset σ) : Set σ)) :
    p = 0 := by
  rw [Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty, vars_eq_empty_iff_eq_C] at hpT
  by_contra hp0
  have hc : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hpT, h, C_0])
  exact hJ (Ideal.eq_top_of_isUnit_mem _ hp (hpT ▸ (IsUnit.mk0 _ hc).map C))

open scoped Classical in
/-- **Dimension and independent variables.** The Krull dimension of `F[x] ⧸ J`, for a proper
ideal `J`, is the largest number of variables of a set `T` such that no nonzero member of `J`
involves only the variables in `T`. -/
theorem ringKrullDim_quotient_eq_sup [Fintype σ] [DecidableEq σ] {J : Ideal (MvPolynomial σ F)}
    (hJ : J ≠ ⊤) :
    ringKrullDim (MvPolynomial σ F ⧸ J) = ((univ.filter fun T : Finset σ ↦
      ∀ p : MvPolynomial σ F, p ∈ J → (p.vars : Set σ) ⊆ T → p = 0).sup card : ℕ) := by
  classical
  set mk := Ideal.Quotient.mkₐ F J
  have hx : Algebra.adjoin F (Set.range fun i ↦ mk (X i)) = ⊤ := by
    have h : (fun i ↦ mk (X i)) = mk ∘ X := rfl
    rw [h, Set.range_comp, ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top,
      (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective _ _)]
  refine le_antisymm (POLY.ringKrullDim_le_of_forall_algebraicIndependent hx fun T hT ↦ ?_) ?_
  · rw [POLY.algebraicIndependent_mk_X_iff] at hT
    rw [Nat.card_eq_card_toFinset]
    refine le_sup (f := card) (mem_filter.2 ⟨mem_univ _, fun p hp hpT ↦ hT p hp ?_⟩)
    rwa [Set.coe_toFinset] at hpT
  · set 𝒯 := univ.filter fun T : Finset σ ↦
      ∀ p : MvPolynomial σ F, p ∈ J → (p.vars : Set σ) ⊆ T → p = 0
    have hempty : ∅ ∈ 𝒯 :=
      mem_filter.2 ⟨mem_univ _, fun p hp hpT ↦ eq_zero_of_vars_subset_empty hJ hp hpT⟩
    obtain ⟨T, hT, hTD⟩ := exists_mem_eq_sup 𝒯 ⟨∅, hempty⟩ card
    have := POLY.natCard_le_ringKrullDim_of_algebraicIndependent
      ((POLY.algebraicIndependent_mk_X_iff J (T : Set σ)).2 (mem_filter.1 hT).2)
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset, ← hTD] at this

/-- **The dimension theorem.** Over an algebraically closed field, if the projective zero set
`V(I)` of a homogeneous ideal `I` of `F[x₀, …, xₙ]` is nonempty, then the coordinate ring of the
affine cone of `V(I)` has Krull dimension `deg HP_I + 1`; that is, `dim V(I) = deg HP_I`.
Cox–Little–O'Shea, §9.3, Theorem 11, p. 493. -/
theorem IsHilbertPolynomial.ringKrullDim_eq [IsAlgClosed F]
    {I : Ideal (MvPolynomial (Fin (n + 1)) F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) F)) {P : Polynomial ℚ}
    (hP : IsHilbertPolynomial I P) (hV : (projectiveZeroLocus I).Nonempty) :
    ringKrullDim (MvPolynomial (Fin (n + 1)) F ⧸ vanishingIdeal F (zeroLocus F I)) =
      (P.natDegree + 1 : ℕ) := by
  classical
  set J := vanishingIdeal F (zeroLocus F I)
  have hJrad : J = I.radical := vanishingIdeal_zeroLocus_eq_radical I
  have hIJ : I ≤ J := hJrad ▸ Ideal.le_radical
  have hJ : J ≠ ⊤ := by
    obtain ⟨p, hp⟩ := hV
    intro htop
    have h1 := (mem_vanishingIdeal_iff.1 (htop ▸ Submodule.mem_top : (1 : MvPolynomial _ F) ∈ J))
      p.rep fun f hf ↦ by simpa [coe_aeval_eq_eval] using hp f hf
    simp at h1
  rw [ringKrullDim_quotient_eq_sup hJ]
  set 𝒯 := univ.filter fun T : Finset (Fin (n + 1)) ↦
    ∀ p : MvPolynomial (Fin (n + 1)) F, p ∈ J → (p.vars : Set (Fin (n + 1))) ⊆ T → p = 0
  set D := 𝒯.sup card
  obtain ⟨T₀, hT₀, hT₀D⟩ := exists_mem_eq_sup 𝒯
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun p hp hpT ↦ eq_zero_of_vars_subset_empty hJ hp hpT⟩⟩ card
  -- Upper bound: the Hilbert function counts monomials outside a monomial ideal whose
  -- independent sets of variables have at most `D` elements.
  obtain ⟨A, hA, hAI⟩ := exists_hilbertFunction_eq_avoidCount_and_exists_le MonomialOrder.lex hI
  have hD (T : Finset (Fin (n + 1))) (hT : ∀ a ∈ A, ¬ a.support ⊆ T) : #T ≤ D := by
    refine le_sup (f := card) (mem_filter.2 ⟨mem_univ _, fun p hpJ hpT ↦ by_contra fun hp0 ↦ ?_⟩)
    rw [hJrad] at hpJ
    obtain ⟨k, hk⟩ := hpJ
    obtain ⟨a, ha, hale⟩ := hAI _ hk (pow_ne_zero k hp0)
    refine hT a ha fun i hi ↦ hpT (vars_pow p k ((mem_vars_iff_mem_support i).2
      ⟨_, MonomialOrder.lex.degree_mem_support (pow_ne_zero k hp0), ?_⟩))
    rw [_root_.Finsupp.mem_support_iff] at hi ⊢
    have := hale i
    omega
  obtain ⟨K, s₀, hK⟩ := Finsupp.exists_avoidCount_le A hD
  have hchoose (s : ℕ) (hD1 : 1 ≤ D) :
      (D + s - 1).choose s = (s + (D - 1) - 0).choose (D - 1) := by
    have h : s + (D - 1) = D + s - 1 := by omega
    rw [Nat.sub_zero, h]
    exact Nat.choose_symm_of_eq_add (by omega)
  have hD1 : 1 ≤ D := by
    by_contra h0
    refine (IsHilbertPolynomial.eq_zero_iff hI hP).not.1 hV.ne_empty
      (hP.unique (eventually_atTop.2 ⟨s₀ + 1, fun s hs ↦ ?_⟩))
    have := hK s (by omega)
    have hD0 : D = 0 := by omega
    rw [hD0, zero_add, Nat.choose_eq_zero_of_lt (by omega), mul_zero,
      ← hA] at this
    simp [Nat.le_zero.1 this]
  have hup : P.natDegree ≤ D - 1 := by
    refine (Polynomial.natDegree_le_of_eventually_le
      (Q := Polynomial.C (K : ℚ) * Polynomial.preHilbertPoly ℚ (D - 1) 0) ?_ ?_).trans
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_preHilbertPoly ℚ _ _).le)
    · filter_upwards [hP] with s hs
      rw [← hs]
      positivity
    · filter_upwards [hP, eventually_ge_atTop s₀] with s hs hs'
      rw [← hs, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.preHilbertPoly_eq_choose_add_sub ℚ _ (Nat.zero_le _), hA, ← hchoose s hD1]
      exact_mod_cast hK s hs'
  have hlow : D - 1 ≤ P.natDegree := by
    have := Polynomial.natDegree_le_of_eventually_le
      (P := Polynomial.preHilbertPoly ℚ (D - 1) 0) (Q := P) ?_ ?_
    · rwa [Polynomial.natDegree_preHilbertPoly] at this
    · refine Eventually.of_forall fun s ↦ ?_
      rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ _ (Nat.zero_le _)]
      positivity
    · filter_upwards [hP] with s hs
      rw [← hs, Polynomial.preHilbertPoly_eq_choose_add_sub ℚ _ (Nat.zero_le _), ← hchoose s hD1]
      have := card_finsuppAntidiag_le_hilbertFunction (I := I) (T := T₀)
        (fun p hp hpT ↦ (mem_filter.1 hT₀).2 p (hIJ hp) hpT) s
      rw [card_finsuppAntidiag_nat_eq_choose, ← hT₀D] at this
      exact_mod_cast this
  exact_mod_cast (by omega : D = P.natDegree + 1)

end MvPolynomial

end POLY
