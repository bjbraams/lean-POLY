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
* `POLY.Polynomial.dicksonCoeff_add_two`: the recursion `c(n+2, i+1) = c(n+1, i+1) + c(n, i)`.
* `POLY.Polynomial.dickson_one_eq_sum`: the explicit formula.
* `POLY.Polynomial.coeff_dickson_one_eq_zero_of_odd`: `Dₙ(x, a)` has the parity of `n`.
* `POLY.Polynomial.dickson_one_zero`: `Dₙ(x, 0) = xⁿ` for `n ≥ 1`.
* `POLY.Polynomial.dickson_one_one_comp_two_mul_X`: `Dₙ(2x, 1) = 2 Tₙ(x)`.
* `POLY.Polynomial.dickson_one_mul_dickson_add`: `Dₙ D_{n+j} = D_{2n+j} + aⁿ D_j`.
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

/-- `dicksonCoeff n i = 0` when `2i > n`, so the explicit formula may be summed over any range
containing `0, …, ⌊n/2⌋`. -/
theorem dicksonCoeff_eq_zero {n i : ℕ} (h : n < 2 * i) : dicksonCoeff n i = 0 := by
  rw [dicksonCoeff]
  rcases le_or_gt n i with hi | hi
  · simp [Nat.sub_eq_zero_of_le hi]
  · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero, Nat.zero_div]

/-- The Pascal-type recursion `c(n+2, i+1) = c(n+1, i+1) + c(n, i)` of the Dickson
coefficients, for `n ≥ 1`. -/
theorem dicksonCoeff_add_two {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    dicksonCoeff (n + 2) (i + 1) = dicksonCoeff (n + 1) (i + 1) + dicksonCoeff n i := by
  rcases lt_or_ge n (2 * i) with h | h
  · rw [dicksonCoeff_eq_zero (by omega), dicksonCoeff_eq_zero (by omega),
      dicksonCoeff_eq_zero h]
  obtain ⟨K, rfl⟩ : ∃ K, n = 2 * i + K := ⟨n - 2 * i, by omega⟩
  have hA := sub_mul_dicksonCoeff (n := 2 * i + K + 2) (i := i + 1) (by omega)
  have hD := sub_mul_dicksonCoeff (n := 2 * i + K) (i := i) (by omega)
  have hB : (i + K) * dicksonCoeff (2 * i + K + 1) (i + 1) =
      (2 * i + K + 1) * (i + K).choose (i + 1) := by
    rcases K with _ | K
    · rw [dicksonCoeff_eq_zero (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · have := sub_mul_dicksonCoeff (n := 2 * i + (K + 1) + 1) (i := i + 1) (by omega)
      rwa [show 2 * i + (K + 1) + 1 - (i + 1) = i + (K + 1) by omega] at this
  rw [show 2 * i + K + 2 - (i + 1) = i + K + 1 by omega] at hA
  rw [show 2 * i + K - i = i + K by omega] at hD
  have hP : (i + K + 1).choose (i + 1) = (i + K).choose i + (i + K).choose (i + 1) :=
    Nat.choose_succ_succ' _ _
  have hR := Nat.choose_succ_right_eq (i + K) i
  rw [show i + K - i = K by omega] at hR
  have hM : 0 < i + K := by omega
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hM (Nat.succ_pos (i + K))) ?_
  zify at hA hB hD hP hR ⊢
  linear_combination (i + K : ℤ) * hA - (i + K + 1 : ℤ) * hB - (i + K + 1 : ℤ) * hD
    + (i + K : ℤ) * (2 * i + K + 2) * hP - hR


/-- The sums of the explicit formula satisfy the Dickson recursion. -/
private theorem sum_dicksonCoeff_add_two (a : R) {m : ℕ} (hm : m ≠ 0) :
    ∑ i ∈ Finset.range (m + 2 + 1), C ((dicksonCoeff (m + 2) i : R) * (-a) ^ i) *
        X ^ (m + 2 - 2 * i) =
      X * ∑ i ∈ Finset.range (m + 1 + 1), C ((dicksonCoeff (m + 1) i : R) * (-a) ^ i) *
          X ^ (m + 1 - 2 * i) -
        C a * ∑ i ∈ Finset.range (m + 1), C ((dicksonCoeff m i : R) * (-a) ^ i) *
          X ^ (m - 2 * i) := by
  rw [Finset.sum_range_succ',
    Finset.sum_range_succ' (fun i ↦ C ((dicksonCoeff (m + 1) i : R) * (-a) ^ i) *
      X ^ (m + 1 - 2 * i))]
  simp only [dicksonCoeff_add_two hm, dicksonCoeff_zero (Nat.succ_ne_zero _), Nat.cast_add,
    add_mul, C_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1),
    dicksonCoeff_eq_zero (show m + 1 < 2 * (m + 1 + 1) by omega),
    dicksonCoeff_eq_zero (show m < 2 * (m + 1) by omega)]
  have h1 : ∀ i ∈ Finset.range (m + 1),
      C ((dicksonCoeff (m + 1) (i + 1) : R) * (-a) ^ (i + 1)) * X ^ (m + 2 - 2 * (i + 1)) =
        X * (C ((dicksonCoeff (m + 1) (i + 1) : R) * (-a) ^ (i + 1)) *
          X ^ (m + 1 - 2 * (i + 1))) := by
    intro i _
    by_cases hi : 2 * (i + 1) ≤ m + 1
    · rw [mul_left_comm, ← pow_succ']
      congr 2
      omega
    · simp [dicksonCoeff_eq_zero (show m + 1 < 2 * (i + 1) by omega)]
  have h2 : ∀ i ∈ Finset.range (m + 1),
      C ((dicksonCoeff m i : R) * (-a) ^ (i + 1)) * X ^ (m + 2 - 2 * (i + 1)) =
        -(C a * (C ((dicksonCoeff m i : R) * (-a) ^ i) * X ^ (m - 2 * i))) := by
    intro i _
    rw [show m + 2 - 2 * (i + 1) = m - 2 * i by omega, pow_succ]
    simp only [map_mul, map_neg]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp
  ring


/-- The explicit formula for Dickson polynomials, summed over `i ≤ n`; the terms with `2i > n`
vanish. -/
theorem dickson_one_eq_sum_range (a : R) {n : ℕ} (hn : n ≠ 0) :
    dickson 1 a n =
      ∑ i ∈ Finset.range (n + 1), C ((dicksonCoeff n i : R) * (-a) ^ i) * X ^ (n - 2 * i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ => simp [Finset.sum_range_succ, dicksonCoeff]
    | 2, _ => simp [Finset.sum_range_succ, dicksonCoeff]; ring
    | m + 3, _ =>
      rw [sum_dicksonCoeff_add_two a (m := m + 1) (by omega), dickson_add_two,
        ← ih (m + 2) (by omega) (by omega), ← ih (m + 1) (by omega) (by omega)]

/-- **Explicit formula for Dickson polynomials.** For `n ≥ 1` and `a` in a commutative ring,
`Dₙ(x, a) = ∑_{i=0}^{⌊n/2⌋} n/(n-i) · C(n-i, i) (-a)ⁱ x^{n-2i}`
(Schinzel, Definition 3 and Corollary 1, p. 24; Lidl–Niederreiter, (7.6), p. 355). For `n = 0`
the formula fails: `D₀ = 2`. -/
theorem dickson_one_eq_sum (a : R) {n : ℕ} (hn : n ≠ 0) :
    dickson 1 a n =
      ∑ i ∈ Finset.range (n / 2 + 1), C ((dicksonCoeff n i : R) * (-a) ^ i) * X ^ (n - 2 * i) := by
  rw [dickson_one_eq_sum_range a hn]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi ↦ ?_).symm
  simp only [Finset.mem_range, not_lt] at hi
  rw [dicksonCoeff_eq_zero (by omega)]
  simp

/-- **Parity of Dickson polynomials.** The coefficient of `xⁱ` in `Dₙ(x, a)` vanishes when
`n + i` is odd. -/
theorem coeff_dickson_one_eq_zero_of_odd (a : R) {n i : ℕ} (h : Odd (n + i)) :
    (dickson 1 a n).coeff i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dickson_zero]
    have : i ≠ 0 := by rintro rfl; simp at h
    simp [coeff_one, this]
  rw [dickson_one_eq_sum a hn.ne', finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [coeff_C_mul_X_pow, ite_eq_right]
  rintro rfl
  rw [Finset.mem_range] at hj
  obtain ⟨k, hk⟩ := h
  omega

/-- `Dₙ(x, a) - xⁿ` has degree at most `n - 2`, for `n ≥ 1`. -/
theorem natDegree_dickson_one_sub_X_pow_le (a : R) {n : ℕ} (hn : n ≠ 0) :
    (dickson 1 a n - X ^ n).natDegree ≤ n - 2 := by
  rw [dickson_one_eq_sum a hn, Finset.sum_range_succ', dicksonCoeff_zero hn]
  simp only [Nat.cast_one, pow_zero, mul_one, C_1, one_mul, mul_zero, Nat.sub_zero,
    add_sub_cancel_right]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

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

/-- The product formula `Dₙ · D_{n+j} = D_{2n+j} + aⁿ D_j` for Dickson polynomials. -/
theorem dickson_one_mul_dickson_add (a : R) (n j : ℕ) :
    dickson 1 a n * dickson 1 a (n + j) =
      dickson 1 a (2 * n + j) + C (a ^ n) * dickson 1 a j := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [dickson_zero, zero_add, pow_zero, map_one, mul_zero, one_mul]
      ring
    | 1 =>
      rw [show 2 * 1 + j = j + 2 by ring, dickson_add_two, dickson_one, add_comm 1 j]
      simp
    | n + 2 =>
      have h1 := ih (n + 1) (by omega) (j + 1)
      have h2 := ih n (by omega) (j + 2)
      have e1 := dickson_add_two 1 a (2 * n + j + 2)
      have e2 := dickson_add_two 1 a j
      rw [show n + 1 + (j + 1) = n + 2 + j by ring,
        show 2 * (n + 1) + (j + 1) = 2 * n + j + 3 by ring] at h1
      rw [show n + (j + 2) = n + 2 + j by ring, show 2 * n + (j + 2) = 2 * n + j + 2 by ring] at h2
      rw [dickson_add_two, show 2 * (n + 2) + j = 2 * n + j + 2 + 2 by ring, e1,
        show 2 * n + j + 2 + 1 = 2 * n + j + 3 by ring]
      simp only [map_pow, map_mul, pow_succ] at h1 h2 ⊢
      linear_combination X * h1 - C a * h2 - C a ^ n * C a * e2

/-- **Composition law of Dickson polynomials.** For every `a` in a commutative ring and all
`m, n`, `D_{mn}(x, a) = D_m(D_n(x, a), aⁿ)` (Lidl–Niederreiter, (7.10), p. 359). The degenerate
cases hold as well: `D₀ = 2` and `D_m(2, 1) = 2`. -/
theorem dickson_one_mul (a : R) (m n : ℕ) :
    dickson 1 a (m * n) = (dickson 1 (a ^ n) m).comp (dickson 1 a n) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [dickson_zero]
    | 1 => simp
    | m + 2 =>
      have h := dickson_one_mul_dickson_add a n (m * n)
      rw [show n + m * n = (m + 1) * n by ring, show 2 * n + m * n = (m + 2) * n by ring] at h
      rw [dickson_add_two, sub_comp, mul_comp, X_comp, mul_comp, C_comp, ← ih (m + 1) (by omega),
        ← ih m (by omega)]
      linear_combination -h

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
