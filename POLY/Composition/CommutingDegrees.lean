/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Degrees of iterates

Two integers `m, n ≥ 2` neither of which divides the other are multiplicatively independent:
`mᵃ ≠ nᵇ` for `a, b ≥ 1`. By Dirichlet's approximation theorem `log m / log n` is then
approximated by rationals from both sides, which gives exponents with `nᵇ < mᵃ < (3/2) nᵇ`. Then
`mᵃ / d` and `nᵇ / d`, `d = gcd(mᵃ, nᵇ)`, are coprime integers `p, q` with `3 ≤ q < p < 2q`.
This is Step 3 of the proof of Ritt's theorem on commuting polynomials by Dorfer and Woracek.

## Main results

* `POLY.Nat.pow_ne_pow_of_not_dvd`: multiplicative independence.
* `POLY.Nat.exists_pow_lt_pow_lt`: exponents with `nᵇ < mᵃ < (3/2) nᵇ`.
* `POLY.Nat.exists_pow_gcd`: the reduced degrees `3 ≤ q < p < 2q`.

## References

* G. Dorfer and H. Woracek, *Formal power series and some theorems of J. F. Ritt in arbitrary
  characteristic*, Monatsh. Math. 127 (1999), 277–293, proof of Theorem 5.1, Step 3.
-/

public section

namespace POLY

namespace Nat

/-- **Multiplicative independence.** If `m, n ≥ 1` and neither divides the other, then
`mᵃ ≠ nᵇ` for all `a` and all `b ≥ 1`. -/
theorem pow_ne_pow_of_not_dvd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : ¬m ∣ n)
    (hnm : ¬n ∣ m) {a b : ℕ} (hb : 1 ≤ b) : m ^ a ≠ n ^ b := by
  intro h
  have hf := congrArg _root_.Nat.factorization h
  rw [_root_.Nat.factorization_pow, _root_.Nat.factorization_pow] at hf
  rcases le_total b a with hab | hab
  · refine hmn ((_root_.Nat.factorization_le_iff_dvd (by omega) (by omega)).mp fun p ↦ ?_)
    have := congrArg (· p) hf
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    nlinarith
  · refine hnm ((_root_.Nat.factorization_le_iff_dvd (by omega) (by omega)).mp fun p ↦ ?_)
    have := congrArg (· p) hf
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    nlinarith

/- Independence of logarithms: `a log m ≠ b log n` for `a, b ≥ 1` when `mᵃ ≠ nᵇ`. -/
private theorem mul_log_ne_mul_log {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hind : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → m ^ a ≠ n ^ b) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℝ) * Real.log m ≠ b * Real.log n := by
  intro h
  rw [← Real.log_pow, ← Real.log_pow] at h
  have hpos : ∀ k : ℕ, 1 ≤ k → (0 : ℝ) < (k : ℝ) := fun k hk ↦ by exact_mod_cast hk
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos (hpos m hm) a))
    (Set.mem_Ioi.mpr (pow_pos (hpos n hn) b)) h
  exact hind a b ha hb (by exact_mod_cast this)

/-- **Exponents with nearby powers.** If `m, n ≥ 2` and `mᵃ ≠ nᵇ` for all `a, b ≥ 1`, then for
some `a, b ≥ 1`, `nᵇ < mᵃ` and `2 mᵃ < 3 nᵇ`. -/
theorem exists_pow_lt_pow_lt {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hind : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → m ^ a ≠ n ^ b) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n ^ b < m ^ a ∧ 2 * m ^ a < 3 * n ^ b := by
  set L := Real.log m
  set Λ := Real.log n
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hm)
  have hΛ : 0 < Λ := Real.log_pos (by exact_mod_cast hn)
  set c := Real.log (3 / 2)
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hind' := fun {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) ↦
    mul_log_ne_mul_log (by omega) (by omega) hind ha hb
  -- it suffices to find `a, b ≥ 1` with `0 < a L - b Λ < c`
  suffices H : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 0 < (a : ℝ) * L - b * Λ ∧ (a : ℝ) * L - b * Λ < c by
    obtain ⟨a, b, ha, hb, h0, h1⟩ := H
    have hm0 : (0 : ℝ) < (m : ℝ) ^ a := by positivity
    have hn0 : (0 : ℝ) < (n : ℝ) ^ b := by positivity
    have e : (a : ℝ) * L - b * Λ = Real.log ((m : ℝ) ^ a / (n : ℝ) ^ b) := by
      rw [Real.log_div hm0.ne' hn0.ne', Real.log_pow, Real.log_pow]
    rw [e] at h0 h1
    have h0' := (Real.log_pos_iff (div_pos hm0 hn0).le).mp h0
    have h1' := (Real.log_lt_log_iff (div_pos hm0 hn0) (by norm_num)).mp h1
    rw [one_lt_div hn0] at h0'
    rw [div_lt_iff₀ hn0] at h1'
    refine ⟨a, b, ha, hb, by exact_mod_cast h0', ?_⟩
    have : (2 : ℝ) * (m : ℝ) ^ a < 3 * (n : ℝ) ^ b := by linarith
    exact_mod_cast this
  set δ := min c L
  have hδ : 0 < δ := lt_min hc hL
  obtain ⟨N, hN⟩ := exists_nat_gt (Λ / δ)
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (L / Λ) (n := N + 1)
    (by omega)
  set x₀ := (k : ℝ) * L - j * Λ
  have hx₀ : |x₀| < δ := by
    have e : x₀ = Λ * ((k : ℝ) * (L / Λ) - j) := by
      simp only [x₀]; field_simp
    rw [e, abs_mul, abs_of_pos hΛ]
    calc Λ * |(k : ℝ) * (L / Λ) - j| ≤ Λ * (1 / ((N + 1 : ℕ) + 1)) :=
          mul_le_mul_of_nonneg_left hjk hΛ.le
      _ < δ := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ] at hN
        push_cast
        nlinarith
  have hk1 : 1 ≤ k.toNat := by omega
  have hj1 : 1 ≤ j.toNat := by
    by_contra hj
    have hj0 : (j : ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
    have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : L ≤ x₀ := by simp only [x₀]; nlinarith
    have := (abs_lt.mp hx₀).2
    have := min_le_right c L
    linarith
  have hkc : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  have hjc : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hx₀ne : x₀ ≠ 0 := by
    intro h0
    apply hind' hk1 hj1
    rw [hkc, hjc]
    simp only [x₀] at h0
    linarith
  rcases lt_or_gt_of_ne hx₀ne with hneg | hpos
  · -- `x₀ < 0`: subtract `t (-x₀)` from `log m`
    set y := -x₀
    have hy : 0 < y := by simp only [y]; linarith
    have hyδ : y < δ := by have := (abs_lt.mp hx₀).1; simp only [y]; linarith
    set t := ⌊L / y⌋₊
    have hyL : y < L := hyδ.trans_le (min_le_right c L)
    have ht1 : 1 ≤ t := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hy, one_mul]; exact hyL.le)
    have htle : (t : ℝ) * y ≤ L := by
      have := Nat.floor_le (div_pos hL hy).le
      rwa [le_div_iff₀ hy] at this
    have hlt : L < ((t : ℝ) + 1) * y := by
      have := Nat.lt_floor_add_one (L / y)
      rwa [div_lt_iff₀ hy] at this
    refine ⟨1 + t * k.toNat, t * j.toNat, by omega, Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
    · have hne := hind' (a := 1 + t * k.toNat) (b := t * j.toNat) (by omega)
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
      push_cast at hne ⊢
      rw [hkc, hjc] at hne ⊢
      have e : (1 + (t : ℝ) * k) * L - t * j * Λ = L - t * y := by simp only [y, x₀]; ring
      rw [e]
      refine lt_of_le_of_ne (by linarith) fun h0 ↦ hne ?_
      linarith
    · push_cast
      rw [hkc, hjc]
      have e : (1 + (t : ℝ) * k) * L - t * j * Λ = L - t * y := by simp only [y, x₀]; ring
      rw [e]
      have := min_le_left c L
      linarith
  · refine ⟨k.toNat, j.toNat, hk1, hj1, ?_, ?_⟩
    · rw [hkc, hjc]; exact hpos
    · rw [hkc, hjc]
      have := (abs_lt.mp hx₀).2
      have := min_le_left c L
      linarith

/-- **Reduced degrees.** If `N < M`, `2 M < 3 N` and `d = gcd(M, N)`, then `M = d p`, `N = d q`
with `p, q` coprime and `3 ≤ q < p < 2q`. -/
theorem exists_pow_gcd {M N : ℕ} (hN : 1 ≤ N) (hNM : N < M) (hMN : 2 * M < 3 * N) :
    ∃ p q : ℕ, M = Nat.gcd M N * p ∧ N = Nat.gcd M N * q ∧ Nat.Coprime p q ∧ 3 ≤ q ∧ q < p ∧
      p < 2 * q := by
  have hd : 0 < Nat.gcd M N := Nat.gcd_pos_of_pos_right _ hN
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left M N
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right M N
  have hp' : M / Nat.gcd M N = p := by
    nth_rewrite 1 [hp]; exact Nat.mul_div_cancel_left _ hd
  have hq' : N / Nat.gcd M N = q := by
    nth_rewrite 1 [hq]; exact Nat.mul_div_cancel_left _ hd
  refine ⟨p, q, hp, hq, hp' ▸ hq' ▸ Nat.coprime_div_gcd_div_gcd hd, ?_⟩
  generalize Nat.gcd M N = d at hp hq hd
  subst hp hq
  have h1 : q < p := Nat.lt_of_mul_lt_mul_left hNM
  have h2 : 2 * p < 3 * q := by nlinarith
  omega

end Nat

end POLY
