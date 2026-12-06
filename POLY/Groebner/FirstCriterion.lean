/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

/-!
# Buchberger's first criterion

Let `k` be a field and fix a monomial order `m` on `k[xᵢ : i ∈ σ]`. If the leading monomials of
`g` and `h` are coprime, that is, their exponent vectors have infimum `0`, then the S-polynomial
`S(g, h)` reduces to `0` modulo `{g, h}`: `0` is a remainder of `S(g, h)` on division by
`{g, h}` (synopsis item 12.5). This is the criterion that lets Buchberger's algorithm skip such
pairs.

The S-polynomial is Mathlib's `MonomialOrder.sPolynomial`, which is `lc(g) lc(h)` times the
S-polynomial of the textbooks; over a field the two have the same remainders up to this unit.
Remainders are TauCeti's relation `MonomialOrder.IsRemainder`, which records a standard
representation and so does not depend on a particular division procedure. TauCeti proves
Buchberger's criterion `MonomialOrder.isGroebnerBasis_span_iff_isRemainder_sPolynomial_zero` and
the termination and correctness of S-polynomial completion; together with the result here they
justify the usual optimized form of the algorithm.

## Main results

* `POLY.MonomialOrder.isRemainder_sPolynomial_zero_of_inf_degree_eq_zero`: if
  `m.degree g ⊓ m.degree h = 0`, then `0` is a remainder of `m.sPolynomial g h` on division by
  `{g, h}`.

## References

* T. Becker and V. Weispfenning, *Gröbner Bases*, Lemma 5.66, p. 222.
* D. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, §2.6, Definition 4,
  pp. 84–85, and §2.6, Theorem 6, p. 86.
-/

public section

namespace POLY

namespace MonomialOrder

open MvPolynomial

variable {σ k : Type*} [Field k] (m : _root_.MonomialOrder σ)

/-- **Buchberger's first criterion.** Over a field, if the leading monomials of `g` and `h` are
coprime (the infimum of their exponent vectors is `0`), then `0` is a remainder of the
S-polynomial `S(g, h)` on division by `{g, h}`. When `g` or `h` is zero the S-polynomial is zero
and the statement is immediate. Becker–Weispfenning, Lemma 5.66, p. 222. -/
theorem isRemainder_sPolynomial_zero_of_inf_degree_eq_zero {g h : MvPolynomial σ k}
    (hgh : m.degree g ⊓ m.degree h = 0) :
    m.IsRemainder (m.sPolynomial g h) {g, h} 0 := by
  sorry

end MonomialOrder

end POLY
