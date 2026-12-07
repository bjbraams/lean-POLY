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

open scoped _root_.MonomialOrder

variable {σ R k : Type*} [Field k] (m : _root_.MonomialOrder σ)

/-- A standard representation `f = a g + b h` by two distinct divisors, in which neither product
`a g`, `b h` has larger degree than `f`, shows that `0` is a remainder of `f` on division by
`{g, h}`. -/
theorem isRemainder_pair_zero [CommRing R] [NoZeroDivisors R] {f g h a b : MvPolynomial σ R}
    (hgh : g ≠ h) (hf : f = a * g + b * h)
    (ha : m.withBotDegree (a * g) ≼'[m] m.withBotDegree f)
    (hb : m.withBotDegree (b * h) ≼'[m] m.withBotDegree f) :
    m.IsRemainder f {g, h} 0 := by
  classical
  refine _root_.MonomialOrder.isRemainder_iff.mpr
    ⟨⟨Finsupp.single ⟨g, by simp⟩ a + Finsupp.single ⟨h, by simp⟩ b, ?_, ?_⟩, by simp⟩
  · simp [Finsupp.linearCombination_single, hf]
  · rintro ⟨c, hc⟩
    rcases hc with rfl | rfl
    · simpa [Finsupp.single_apply, Subtype.ext_iff, hgh.symm, ← map_add, add_comm] using ha
    · simpa [Finsupp.single_apply, Subtype.ext_iff, hgh, ← map_add, add_comm] using hb

omit [Field k] in
/-- If `D ⊓ E = 0`, then `E - D = E`. -/
private theorem sub_eq_of_inf_eq_zero {D E : σ →₀ ℕ} (h : D ⊓ E = 0) : E - D = E := by
  ext i
  have := DFunLike.congr_fun h i
  simp only [Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply] at this
  simp only [Finsupp.tsub_apply]
  omega

/-- If the leading monomials of `g` and `h` are coprime, then
`S(g, h) = lt(h) g - lt(g) h = (lt(h) - h) g + (g - lt(g)) h`. -/
theorem sPolynomial_eq_of_inf_degree_eq_zero {g h : MvPolynomial σ k}
    (hgh : m.degree g ⊓ m.degree h = 0) :
    m.sPolynomial g h = (m.leadingTerm h - h) * g + (g - m.leadingTerm g) * h := by
  rw [_root_.MonomialOrder.sPolynomial, sub_eq_of_inf_eq_zero hgh,
    sub_eq_of_inf_eq_zero (inf_comm (m.degree g) _ ▸ hgh), _root_.MonomialOrder.leadingTerm,
    _root_.MonomialOrder.leadingTerm]
  ring

/-- If the leading monomials of `g` and `h` are coprime, then the products `a g` and
`(g - lt(g)) h`, when nonzero, have different degrees: equality would make `deg g` divide
`deg (g - lt(g))`, which is smaller. -/
theorem degree_mul_ne_of_inf_degree_eq_zero {g h a : MvPolynomial σ k}
    (hgh : m.degree g ⊓ m.degree h = 0) (hag : a * g ≠ 0) (hb : (g - m.leadingTerm g) * h ≠ 0) :
    m.degree (a * g) ≠ m.degree ((g - m.leadingTerm g) * h) := by
  have hb' := left_ne_zero_of_mul hb
  rw [m.degree_mul (left_ne_zero_of_mul hag) (right_ne_zero_of_mul hag),
    m.degree_mul hb' (right_ne_zero_of_mul hb)]
  intro heq
  have hle : m.degree g ≤ m.degree (g - m.leadingTerm g) := by
    intro i
    have h1 := DFunLike.congr_fun hgh i
    have h2 := DFunLike.congr_fun heq i
    simp only [Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add,
      Pi.add_apply] at h1 h2
    omega
  exact absurd (m.toSyn_monotone hle) (not_le.mpr
    (m.degree_sub_leadingTerm_lt_degree (m.degree_ne_zero_of_sub_leadingTerm_ne_zero hb')))

/-- **Buchberger's first criterion.** Over a field, if the leading monomials of `g` and `h` are
coprime (the infimum of their exponent vectors is `0`), then `0` is a remainder of the
S-polynomial `S(g, h)` on division by `{g, h}`. When `g` or `h` is zero the S-polynomial is zero
and the statement is immediate. Becker–Weispfenning, Lemma 5.66, p. 222. -/
theorem isRemainder_sPolynomial_zero_of_inf_degree_eq_zero {g h : MvPolynomial σ k}
    (hgh : m.degree g ⊓ m.degree h = 0) :
    m.IsRemainder (m.sPolynomial g h) {g, h} 0 := by
  rcases eq_or_ne g h with rfl | hne
  · simp [_root_.MonomialOrder.sPolynomial_self]
  rw [sPolynomial_eq_of_inf_degree_eq_zero m hgh]
  set a := m.leadingTerm h - h
  set b := g - m.leadingTerm g
  by_cases ha0 : a * g = 0
  · exact isRemainder_pair_zero m hne rfl (by simp [ha0]) (by simp [ha0])
  by_cases hb0 : b * h = 0
  · exact isRemainder_pair_zero m hne rfl (by simp [hb0]) (by simp [hb0])
  have hne' := degree_mul_ne_of_inf_degree_eq_zero m hgh ha0 hb0
  have hdeg := m.degree_add_of_ne hne'
  have hS0 : a * g + b * h ≠ 0 := by
    intro h0
    rw [add_eq_zero_iff_eq_neg] at h0
    exact hne' (by rw [h0, _root_.MonomialOrder.degree_neg])
  refine isRemainder_pair_zero m hne rfl ?_ ?_ <;>
    rw [m.withBotDegree_le_withBotDegree_iff_of_ne_zero _ hS0, hdeg]
  · exact le_sup_left
  · exact le_sup_right

end MonomialOrder

end POLY
