/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Ring.RingNF

/-!
# Irreducibility of polynomials with small values

This file states three irreducibility theorems for integer polynomials that take small values
at many integers (synopsis item 5.6):

* (Pólya) if `f ∈ ℤ[x]` has degree `n ≥ 1` and `0 < |f(b)| < m! / 2ᵐ` at `n` distinct integers
  `b`, where `m = ⌈n/2⌉`, then `f` is irreducible over `ℚ`;
* (Schur) for a nonempty finite set `{a₁, …, aₙ}` of integers, `∏ (x - aᵢ) - 1` is irreducible
  over `ℚ`, and `∏ (x - aᵢ) + 1` is irreducible over `ℚ` except when the set is `{c, c + 2}` or
  four consecutive integers, in which cases it is the square of an integer polynomial;
* (Schur) the truncated exponential series `∑_{k ≤ n} xᵏ / k!` is irreducible over `ℚ` for
  `n ≥ 1`.

In Pólya's theorem the conclusion is irreducibility over `ℚ`, not in `ℤ[x]`:
`2 ((x - 1) ⋯ (x - 10) + 1)` satisfies the hypotheses. The value `⌈n/2⌉` is written
`(n + 1) / 2` in natural-number division.

## Main definitions

* `POLY.Polynomial.IsSchurExceptional`: the two exceptional shapes `{c, c + 2}` and
  `{c, c + 1, c + 2, c + 3}` of Schur's theorem.

## Main results

* `POLY.Polynomial.irreducible_of_card_abs_eval_lt`: Pólya's theorem.
* `POLY.Polynomial.irreducible_prod_X_sub_C_sub_one`: Schur's theorem for the sign `-1`.
* `POLY.Polynomial.irreducible_prod_X_sub_C_add_one_iff`: Schur's theorem for the sign `+1`.
* `POLY.Polynomial.IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq`: in the exceptional
  cases `∏ (x - aᵢ) + 1` is a square (proved).
* `POLY.Polynomial.irreducible_sum_X_pow_div_factorial`: Schur's theorem on the truncated
  exponential series.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.2.8, p. 58 (Pólya), the Example on
  p. 59, and Example 2.1.6, p. 51 (the truncated exponential series).
* G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, Springer (1976), Part VIII,
  Problem 118, p. 132 (solution p. 325), and Problems 121 and 122, p. 133 (solutions p. 326).
* M. Mignotte, D. Ştefănescu, *Polynomials: An Algorithmic Approach*, Springer (1999),
  Propositions 1.8.6, p. 62, and 1.8.7, p. 63.
-/

public section

open Polynomial Finset

namespace POLY

namespace Polynomial

/-- **Pólya's theorem**: let `f ∈ ℤ[x]` have degree `n ≥ 1` and put `m = ⌈n/2⌉`. If `f` takes
values with `0 < |f(b)| < m! / 2ᵐ` at `n` distinct integers `b`, then `f` is irreducible over
`ℚ`. Prasolov, Theorem 2.2.8, p. 58; Pólya–Szegő, Part VIII, Problem 118, p. 132. -/
theorem irreducible_of_card_abs_eval_lt {f : ℤ[X]} (hn : 0 < f.natDegree) {s : Finset ℤ}
    (hs : s.card = f.natDegree) (hs0 : ∀ b ∈ s, f.eval b ≠ 0)
    (hsm : ∀ b ∈ s, ((|f.eval b| : ℤ) : ℚ) <
      ((f.natDegree + 1) / 2).factorial / 2 ^ ((f.natDegree + 1) / 2)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  sorry

/-- **Schur's theorem, sign `-1`**: for a nonempty finite set `s` of integers, the polynomial
`∏_{a ∈ s} (x - a) - 1` is irreducible over `ℚ`. Pólya–Szegő, Part VIII, Problem 121, p. 133;
Mignotte–Ştefănescu, Proposition 1.8.6, p. 62. -/
theorem irreducible_prod_X_sub_C_sub_one {s : Finset ℤ} (hs : s.Nonempty) :
    Irreducible ((∏ a ∈ s, (X - C a) - 1 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  sorry

/-- The exceptional sets of Schur's theorem for the sign `+1`: a finite set of integers is
exceptional if it is `{c, c + 2}` or the four consecutive integers `{c, c + 1, c + 2, c + 3}`
for some integer `c`. -/
def IsSchurExceptional (s : Finset ℤ) : Prop :=
  (∃ c, s = {c, c + 2}) ∨ ∃ c, s = Icc c (c + 3)

/-- A set is exceptional for Schur's theorem iff it is `{c, c + 2}` or `[c, c + 3]`. -/
theorem isSchurExceptional_iff {s : Finset ℤ} :
    IsSchurExceptional s ↔ (∃ c, s = {c, c + 2}) ∨ ∃ c, s = Icc c (c + 3) :=
  Iff.rfl

/-- In the exceptional cases of Schur's theorem `∏_{a ∈ s} (x - a) + 1` is the square of an
integer polynomial: `(x - c)(x - c - 2) + 1 = (x - c - 1)²` and
`(x - c)(x - c - 1)(x - c - 2)(x - c - 3) + 1 = ((x - c)(x - c - 3) + 1)²`.
Pólya–Szegő, Part VIII, Problem 122, p. 133. -/
theorem IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq {s : Finset ℤ}
    (hs : IsSchurExceptional s) : ∃ g : ℤ[X], ∏ a ∈ s, (X - C a) + 1 = g ^ 2 := by
  rcases hs with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨X - C (c + 1), ?_⟩
    rw [prod_pair (by omega)]
    simp only [map_add, C_ofNat, C_1]
    ring
  · refine ⟨(X - C c) * (X - C (c + 3)) + 1, ?_⟩
    have hI : Icc c (c + 3) = {c, c + 1, c + 2, c + 3} := by
      ext x
      simp only [mem_Icc, mem_insert, mem_singleton]
      omega
    rw [hI, prod_insert (by simp), prod_insert (by simp), prod_pair (by omega)]
    simp only [map_add, C_ofNat, C_1]
    ring

/-- **Schur's theorem, sign `+1`**: for a nonempty finite set `s` of integers, the polynomial
`∏_{a ∈ s} (x - a) + 1` is irreducible over `ℚ` unless `s = {c, c + 2}` or `s` consists of four
consecutive integers; in those cases it is a square (see
`POLY.Polynomial.IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq`).
Pólya–Szegő, Part VIII, Problems 121 and 122, p. 133; Mignotte–Ştefănescu, Proposition 1.8.7,
p. 63. -/
theorem irreducible_prod_X_sub_C_add_one_iff {s : Finset ℤ} (hs : s.Nonempty) :
    Irreducible ((∏ a ∈ s, (X - C a) + 1 : ℤ[X]).map (Int.castRingHom ℚ)) ↔
      ¬ IsSchurExceptional s := by
  sorry

/-- **Schur's theorem on the truncated exponential series**: for `n ≥ 1` the polynomial
`∑_{k=0}^n xᵏ / k!` is irreducible over `ℚ`. Stated in Prasolov, Example 2.1.6, p. 51; the
complete proof (Schur 1929, Coleman 1987) uses Newton polygons at the primes up to `n`. -/
theorem irreducible_sum_X_pow_div_factorial {n : ℕ} (hn : 0 < n) :
    Irreducible (∑ k ∈ range (n + 1), C ((k.factorial : ℚ)⁻¹) * X ^ k) := by
  sorry

end Polynomial

end POLY
