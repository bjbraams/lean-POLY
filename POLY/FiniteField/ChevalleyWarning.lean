/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Chevalley's theorem and Warning's second theorem

Let `K = 𝔽_q` and let `f₁, …, f_r` be polynomials in `n` variables over `K` with
`d = deg f₁ + ⋯ + deg f_r < n` (total degrees). Mathlib's `char_dvd_card_solutions_of_sum_lt`
is Warning's first theorem: the characteristic `p` divides the number `N` of common zeros. This
file adds Chevalley's corollary, Warning's second theorem `N ≥ q^{n-d}` when `N ≥ 1`, and the
sharpness of the hypothesis `d < n` (synopsis item 9.10).

The source assumes the `fᵢ` nonzero. The statements here do not need this: a zero polynomial
has total degree `0` and vanishes everywhere, so it changes neither `d` nor `N`.

## Main results

* `POLY.MvPolynomial.exists_ne_zero_forall_eval_eq_zero` (Chevalley): if all `fᵢ` vanish at
  `0`, they have a common zero other than `0`.
* `POLY.MvPolynomial.card_pow_le_card_solutions` (Warning's second theorem): if `N ≥ 1`, then
  `N ≥ q^{n-d}`.
* `POLY.MvPolynomial.exists_isHomogeneous_eval_eq_zero_iff`: for every `n ≥ 1` there is a form
  of degree `n` in `n` variables whose only zero is `0`, so `d < n` cannot be weakened to
  `d ≤ n`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 6.5 and Corollary 6.6, p. 272,
  Example 6.7, pp. 272–273, Theorem 6.8 and Corollary 6.9, p. 273, and Theorem 6.11, p. 274.
-/

public section

open MvPolynomial

namespace POLY

namespace MvPolynomial

variable {K σ ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype σ] [DecidableEq σ]

/-- **Chevalley's theorem**: let `f_i`, `i ∈ s`, be polynomials over a finite field in the
variables `σ` whose total degrees add up to less than the number of variables. If all `f_i`
vanish at `0`, they have a common zero other than `0`. See Lidl–Niederreiter,
*Finite Fields*, Corollaries 6.6 and 6.9, pp. 272–273. -/
theorem exists_ne_zero_forall_eval_eq_zero {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : ∑ i ∈ s, (f i).totalDegree < Fintype.card σ) (h0 : ∀ i ∈ s, eval 0 (f i) = 0) :
    ∃ x : σ → K, x ≠ 0 ∧ ∀ i ∈ s, eval x (f i) = 0 := by
  have hdvd := char_dvd_card_solutions_of_sum_lt (ringChar K) h
  have hp := (CharP.char_is_prime K (ringChar K)).two_le
  let z : {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := ⟨0, h0⟩
  have hpos : 0 < Fintype.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} :=
    Fintype.card_pos_iff.mpr ⟨z⟩
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card
    (lt_of_lt_of_le (by lia) ((Nat.le_of_dvd hpos hdvd).trans' hp)) z
  exact ⟨y.1, fun h ↦ hy (Subtype.ext h), y.2⟩

/-- **Warning's second theorem**: let `f_i`, `i ∈ s`, be polynomials over `𝔽_q` in `n` variables
with `d = ∑ deg f_i < n`. If they have a common zero, then the number `N` of their common zeros
satisfies `N ≥ q^{n-d}`. See Lidl–Niederreiter, *Finite Fields*, Theorem 6.11, p. 274. -/
theorem card_pow_le_card_solutions {s : Finset ι} {f : ι → MvPolynomial σ K}
    (h : ∑ i ∈ s, (f i).totalDegree < Fintype.card σ)
    (hN : Nonempty {x : σ → K // ∀ i ∈ s, eval x (f i) = 0}) :
    Fintype.card K ^ (Fintype.card σ - ∑ i ∈ s, (f i).totalDegree) ≤
      Fintype.card {x : σ → K // ∀ i ∈ s, eval x (f i) = 0} := by
  sorry

omit [DecidableEq K] in
/-- **Sharpness of `d < n`**: for every `n ≥ 1` there is a homogeneous polynomial of degree
`n` in `n` variables over `𝔽_q` (the norm form of `𝔽_{q^n}` over `𝔽_q` in a basis) whose only
zero is `0`. Its number of zeros is `1`, which the characteristic does not divide.
See Lidl–Niederreiter, *Finite Fields*, Example 6.7, pp. 272–273. -/
theorem exists_isHomogeneous_eval_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous n ∧ f.totalDegree = n ∧
      ∀ x : Fin n → K, eval x f = 0 ↔ x = 0 := by
  sorry

end MvPolynomial

end POLY
