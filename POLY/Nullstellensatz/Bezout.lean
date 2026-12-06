/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import POLY.Nullstellensatz.Multiplicity
import POLY.Nullstellensatz.Finiteness

/-!
# Bézout's theorem for `n` equations in `n` unknowns

Let `F` be an algebraically closed field and `f₁, …, fₙ ∈ F[x₁, …, xₙ]` of total degrees
`d₁, …, dₙ` whose leading forms (the homogeneous components of top degree) have no common zero
in `Fⁿ` other than `0`. Then `dim_F F[x]/⟨f₁, …, fₙ⟩ = d₁ ⋯ dₙ`, so the system has exactly
`d₁ ⋯ dₙ` solutions counted with multiplicity and at most `d₁ ⋯ dₙ` distinct ones (synopsis
item 13.7).

The source assumes `dᵢ ≥ 1`. The hypothesis is not needed: a nonzero constant `fᵢ` makes both
sides `0`, and `fᵢ = 0` has leading form `0`, when the remaining `n - 1` leading forms would
need to have only the trivial common zero, which is impossible over an algebraically closed
field. Multiplicities are those of `POLY.MvPolynomial.localMultiplicity`.

## Main results

* `POLY.MvPolynomial.bezout`: `F[x]/⟨f₁, …, fₙ⟩` is finite-dimensional of dimension `d₁ ⋯ dₙ`.
* `POLY.MvPolynomial.finsum_localMultiplicity_eq_prod_totalDegree`: the solutions counted with
  multiplicity number `d₁ ⋯ dₙ`.
* `POLY.MvPolynomial.encard_zeroLocus_le_prod_totalDegree`: there are at most `d₁ ⋯ dₙ`
  distinct solutions.

## References

* D. Cox, J. Little and D. O'Shea, *Using Algebraic Geometry*, Ch. 3, Theorem (5.5), p. 115.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable {F : Type*} [Field F] [IsAlgClosed F] {n : ℕ}

/-- **Bézout's theorem.** Over an algebraically closed field, if the leading forms of
`f₁, …, fₙ ∈ F[x₁, …, xₙ]` have no common zero other than `0`, then
`F[x]/⟨f₁, …, fₙ⟩` is finite-dimensional, of dimension the product of the total degrees of the
`fᵢ`. Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 3, Theorem (5.5), p. 115. -/
theorem bezout (f : Fin n → MvPolynomial (Fin n) F)
    (hf : ∀ x : Fin n → F,
      (∀ i, eval x (homogeneousComponent (f i).totalDegree (f i)) = 0) → x = 0) :
    Module.Finite F (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) ∧
      Module.finrank F (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) =
        ∏ i, (f i).totalDegree := by
  sorry

/-- Under the hypotheses of Bézout's theorem, the common zeros of `f₁, …, fₙ`, counted with
multiplicity, number `d₁ ⋯ dₙ`. Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 3,
Theorem (5.5), p. 115. -/
theorem finsum_localMultiplicity_eq_prod_totalDegree (f : Fin n → MvPolynomial (Fin n) F)
    (hf : ∀ x : Fin n → F,
      (∀ i, eval x (homogeneousComponent (f i).totalDegree (f i)) = 0) → x = 0) :
    ∑ᶠ p ∈ zeroLocus F (Ideal.span (Set.range f)),
        localMultiplicity (Ideal.span (Set.range f)) p = ∏ i, (f i).totalDegree := by
  obtain ⟨hfin, hdim⟩ := bezout f hf
  rw [← hdim, finrank_quotient_eq_finsum_localMultiplicity]

/-- Under the hypotheses of Bézout's theorem, `f₁, …, fₙ` have at most `d₁ ⋯ dₙ` common zeros.
Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 3, Theorem (5.5), p. 115. -/
theorem encard_zeroLocus_le_prod_totalDegree (f : Fin n → MvPolynomial (Fin n) F)
    (hf : ∀ x : Fin n → F,
      (∀ i, eval x (homogeneousComponent (f i).totalDegree (f i)) = 0) → x = 0) :
    (zeroLocus F (Ideal.span (Set.range f))).encard ≤ ∏ i, (f i).totalDegree := by
  obtain ⟨hfin, hdim⟩ := bezout f hf
  rw [← hdim]
  exact encard_zeroLocus_le_finrank F _

end MvPolynomial

end POLY
