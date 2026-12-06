/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

/-!
# The finiteness theorem for zero-dimensional ideals

Let `F` be a field, `I ⊆ F[x₁, …, xₙ]` an ideal, `m` a monomial order and `K` an algebraically
closed extension of `F`. The following are equivalent (synopsis item 13.4):

1. for each `i`, some power `xᵢ ^ kᵢ` lies in the ideal `⟨lt(I)⟩` of leading terms;
2. there are only finitely many standard monomials (exponents not divisible by a leading
   exponent of a nonzero member of `I`);
3. `F[x]/I` is finite-dimensional over `F`;
4. for each `i`, `I` contains a nonzero polynomial in `xᵢ` alone;
5. the zero set `V_K(I) ⊆ Kⁿ` is finite.

If they hold, then `#V_K(I) ≤ dim_F F[x]/I`, and if `F` is algebraically closed, then
`#V_F(I) = dim_F F[x]/I` exactly when `I` is radical. The sources state condition 5 for the
algebraic closure (or for `F` algebraically closed); it holds for every algebraically closed
extension, since `dim_F F[x]/I` does not change under extension of the field.

Cardinalities are `Set.encard`, so that an infinite zero set is not counted as `0`. TauCeti's
basis of `F[x]/I` by standard monomials (`MonomialOrder.IsGroebnerBasis.basisQuotient`) gives the
equivalence of 1, 2 and 3.

## Main results

* `POLY.MvPolynomial.tfae_finite_quotient`: the five conditions are equivalent.
* `POLY.MvPolynomial.encard_zeroLocus_le_finrank`: `#V_K(I) ≤ dim_F F[x]/I`.
* `POLY.MvPolynomial.encard_zeroLocus_eq_finrank_iff_isRadical`: equality over an algebraically
  closed field exactly for radical ideals.

## References

* D. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, §5.3, Theorem 6,
  p. 251, Proposition 7, p. 253, and Exercise 12, p. 257.
* T. Becker and V. Weispfenning, *Gröbner Bases*, Lemma 6.50, p. 272, and Theorem 6.54, p. 274.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable {σ F : Type*} [Field F] [Finite σ]

/-- **The finiteness theorem.** For an ideal `I` of `F[xᵢ : i ∈ σ]` with finitely many
variables, a monomial order `m` and an algebraically closed extension `K` of `F`, the following
are equivalent: every `xᵢ` has a power in the ideal of leading terms of `I`; the standard
monomials of `I` are finite in number; `F[x]/I` is finite-dimensional; for every `i`, `I`
contains a nonzero polynomial in `xᵢ` alone; `I` has finitely many zeros in `Kⁿ`.
Cox–Little–O'Shea, §5.3, Theorem 6, p. 251; Becker–Weispfenning, Lemma 6.50, p. 272, and
Theorem 6.54, p. 274. -/
theorem tfae_finite_quotient (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K]
    (m : _root_.MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :
    [∀ i, ∃ k : ℕ, monomial (Finsupp.single i k) (1 : F) ∈ Ideal.span (m.leadingTerm '' I),
      (m.standardMonomials I).Finite,
      Module.Finite F (MvPolynomial σ F ⧸ I),
      ∀ i, ∃ p : Polynomial F, p ≠ 0 ∧ Polynomial.aeval (X i) p ∈ I,
      (zeroLocus K I).Finite].TFAE := by
  sorry

/-- **Counting zeros of a zero-dimensional ideal.** If `F[x]/I` is finite-dimensional, then for
every algebraically closed extension `K` of `F` the number of zeros of `I` in `Kⁿ` is at most
`dim_F F[x]/I`. Cox–Little–O'Shea, §5.3, Proposition 7, p. 253. -/
theorem encard_zeroLocus_le_finrank (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K]
    (I : Ideal (MvPolynomial σ F)) [Module.Finite F (MvPolynomial σ F ⧸ I)] :
    (zeroLocus K I).encard ≤ Module.finrank F (MvPolynomial σ F ⧸ I) := by
  sorry

/-- **Equality for radical ideals.** Over an algebraically closed field, if `F[x]/I` is
finite-dimensional, then `I` has exactly `dim_F F[x]/I` zeros in `Fⁿ` if and only if `I` is a
radical ideal. Cox–Little–O'Shea, §5.3, Proposition 7, p. 253, and Exercise 12, p. 257. -/
theorem encard_zeroLocus_eq_finrank_iff_isRadical [IsAlgClosed F] (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] :
    (zeroLocus F I).encard = Module.finrank F (MvPolynomial σ F ⧸ I) ↔ I.IsRadical := by
  sorry

end MvPolynomial

end POLY
