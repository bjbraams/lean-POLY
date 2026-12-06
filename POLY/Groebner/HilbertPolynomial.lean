/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz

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
monomial order (`MonomialOrder.finrank_map_weightedHomogeneousSubmodule_span_leadingTerm`).

## Main definitions

* `POLY.MvPolynomial.hilbertFunction I s`: the dimension of the degree-`s` part of `S/I`.
* `POLY.MvPolynomial.IsHilbertPolynomial I P`: `HF_I(s) = P(s)` for all large `s`.
* `POLY.MvPolynomial.projectiveZeroLocus I`: the common zeros of `I` in projective space.

## Main results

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

open Filter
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

variable {n : ℕ}

/-- **Existence of the Hilbert polynomial.** For a homogeneous ideal `I` of
`F[x₀, …, xₙ]`, the Hilbert function agrees for all large `s` with a polynomial of degree at
most `n`. Cox–Little–O'Shea, §9.3, Definition 10, p. 493 (with Proposition 9, p. 492);
Prasolov, Theorem 6.1.6, p. 225. -/
theorem exists_isHilbertPolynomial {I : Ideal (MvPolynomial (Fin (n + 1)) F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) F)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧ IsHilbertPolynomial I P := by
  sorry

/-- **The empty projective variety.** Over an algebraically closed field, a homogeneous ideal
of `F[x₀, …, xₙ]` has no projective zero exactly when its Hilbert polynomial is zero.
Cox–Little–O'Shea, §9.3, Theorem 11, p. 493. -/
theorem IsHilbertPolynomial.eq_zero_iff [IsAlgClosed F]
    {I : Ideal (MvPolynomial (Fin (n + 1)) F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) F)) {P : Polynomial ℚ}
    (hP : IsHilbertPolynomial I P) :
    projectiveZeroLocus I = ∅ ↔ P = 0 := by
  sorry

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
  sorry

end MvPolynomial

end POLY
