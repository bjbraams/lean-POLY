/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson

/-!
# Dickson polynomials: explicit formula and composition law

For `a` in a commutative ring `R`, the Dickson polynomial `Dₙ(x, a)` of the first kind is
Mathlib's `Polynomial.dickson 1 a n`, defined by `D₀ = 2`, `D₁ = x` and
`Dₙ = x Dₙ₋₁ - a Dₙ₋₂`. This file states

* the explicit formula `Dₙ(x, a) = ∑_{i ≤ n/2} n/(n-i) · C(n-i, i) (-a)ⁱ x^{n-2i}` for `n ≥ 1`,
  whose coefficients `n/(n-i) · C(n-i, i)` are integers (`POLY.Polynomial.dicksonCoeff`);
* `Dₙ(x, 0) = xⁿ` for `n ≥ 1` and `Dₙ(2x, 1) = 2 Tₙ(x)`;
* the composition law `D_{mn}(x, a) = D_m(D_n(x, a), aⁿ)` for all `m, n`.

The composition law is the ingredient of the "if" direction of Ritt's second theorem.

## Main definitions

* `POLY.Polynomial.dicksonCoeff n i`: the integer `n/(n-i) · C(n-i, i)`.

## Main results

* `POLY.Polynomial.sub_mul_dicksonCoeff`: `(n - i) · dicksonCoeff n i = n · C(n-i, i)` for
  `2i ≤ n`.
* `POLY.Polynomial.dickson_one_eq_sum`: the explicit formula.
* `POLY.Polynomial.dickson_one_zero`: `Dₙ(x, 0) = xⁿ` for `n ≥ 1`.
* `POLY.Polynomial.dickson_one_one_comp_two_mul_X`: `Dₙ(2x, 1) = 2 Tₙ(x)`.
* `POLY.Polynomial.dickson_one_mul`: `D_{mn}(x, a) = D_m(D_n(x, a), aⁿ)`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Definition 3 and Corollary 1, p. 24.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press (1996),
  (7.6) and (7.7), p. 355, and (7.10), p. 359.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The coefficient `n/(n-i) · C(n-i, i)` of `(-a)ⁱ x^{n-2i}` in the Dickson polynomial
`Dₙ(x, a)`, computed as the natural number `n · C(n-i, i) / (n - i)`; the division is exact for
`2i ≤ n` and `n ≥ 1` (Lidl–Niederreiter, (7.6), p. 355). -/
def dicksonCoeff (n i : ℕ) : ℕ :=
  n * (n - i).choose i / (n - i)

/-- The defining formula of `dicksonCoeff`. -/
theorem dicksonCoeff_def (n i : ℕ) : dicksonCoeff n i = n * (n - i).choose i / (n - i) := by
  rw [dicksonCoeff]

/-- The leading coefficient of a Dickson polynomial is `1`: `dicksonCoeff n 0 = 1` for
`n ≥ 1`. -/
@[simp]
theorem dicksonCoeff_zero {n : ℕ} (hn : n ≠ 0) : dicksonCoeff n 0 = 1 := by
  simp [dicksonCoeff, Nat.div_self (Nat.pos_of_ne_zero hn)]

/-- The coefficient `n/(n-i) · C(n-i, i)` is an integer: `(n - i) · dicksonCoeff n i` equals
`n · C(n-i, i)` whenever `2i ≤ n` (Schinzel, Corollary 1, p. 24). -/
theorem sub_mul_dicksonCoeff {n i : ℕ} (hi : 2 * i ≤ n) :
    (n - i) * dicksonCoeff n i = n * (n - i).choose i := by
  rw [dicksonCoeff]
  rcases i with _ | i
  · rcases n with _ | n
    · simp
    · simp [Nat.div_self (Nat.succ_pos n)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + i + 2 := ⟨n - i - 2, by omega⟩
    have hm : m + i + 2 - (i + 1) = m + 1 := by omega
    rw [hm]
    apply Nat.mul_div_cancel'
    refine ⟨(m + 1).choose (i + 1) + m.choose i, ?_⟩
    have := Nat.add_one_mul_choose_eq m i
    rw [mul_add, this]
    ring

/-- **Explicit formula for Dickson polynomials.** For `n ≥ 1` and `a` in a commutative ring,
`Dₙ(x, a) = ∑_{i=0}^{⌊n/2⌋} n/(n-i) · C(n-i, i) (-a)ⁱ x^{n-2i}`
(Schinzel, Definition 3 and Corollary 1, p. 24; Lidl–Niederreiter, (7.6), p. 355). For `n = 0`
the formula fails: `D₀ = 2`. -/
theorem dickson_one_eq_sum (a : R) {n : ℕ} (hn : n ≠ 0) :
    dickson 1 a n =
      ∑ i ∈ Finset.range (n / 2 + 1), C ((dicksonCoeff n i : R) * (-a) ^ i) * X ^ (n - 2 * i) := by
  sorry

/-- `Dₙ(x, 0) = xⁿ` for `n ≥ 1`; for `n = 0` the value is `D₀ = 2`. -/
theorem dickson_one_zero {n : ℕ} (hn : n ≠ 0) : dickson 1 (0 : R) n = X ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ => simp
    | 2, _ => simp [pow_two]
    | n + 3, _ =>
      rw [dickson_add_two, ih (n + 2) (by omega) (by omega)]
      simp [pow_succ, mul_comm]

/-- `Dₙ(2x, 1) = 2 Tₙ(x)`, where `Tₙ` is the Chebyshev polynomial of the first kind
(Lidl–Niederreiter, (7.7), p. 355). -/
theorem dickson_one_one_comp_two_mul_X (n : ℕ) :
    (dickson 1 (1 : R) n).comp (2 * X) = 2 * Chebyshev.T R n := by
  rw [dickson_one_one_eq_chebyshev_C, Chebyshev.C_comp_two_mul_X]

/-- **Composition law of Dickson polynomials.** For every `a` in a commutative ring and all
`m, n`, `D_{mn}(x, a) = D_m(D_n(x, a), aⁿ)` (Lidl–Niederreiter, (7.10), p. 359). The degenerate
cases hold as well: `D₀ = 2` and `D_m(2, 1) = 2`. -/
theorem dickson_one_mul (a : R) (m n : ℕ) :
    dickson 1 a (m * n) = (dickson 1 (a ^ n) m).comp (dickson 1 a n) := by
  sorry

/-- For `a ∈ {0, 1}` and `m, n ≥ 1` the Dickson polynomials `D_m(x, a)` and `D_n(x, a)`
commute under composition. For `a = 0` the hypothesis `m, n ≥ 1` is needed:
`D₀(D₂(x, 0), 0) = 2` but `D₂(D₀(x, 0), 0) = 4`. -/
theorem dickson_one_comp_comm {a : R} (ha : a = 0 ∨ a = 1) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) :
    (dickson 1 a m).comp (dickson 1 a n) = (dickson 1 a n).comp (dickson 1 a m) := by
  have hn' : a ^ n = a := by rcases ha with rfl | rfl <;> simp [hn]
  have hm' : a ^ m = a := by rcases ha with rfl | rfl <;> simp [hm]
  calc (dickson 1 a m).comp (dickson 1 a n)
      = (dickson 1 (a ^ n) m).comp (dickson 1 a n) := by rw [hn']
    _ = dickson 1 a (n * m) := by rw [mul_comm, dickson_one_mul]
    _ = (dickson 1 a n).comp (dickson 1 a m) := by rw [dickson_one_mul, hm']

end Polynomial

end POLY
