/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Chebyshev

/-!
# The analytic half of Dobrowolski's bound

In the Cantor–Straus proof of Dobrowolski's theorem, a confluent Vandermonde determinant built
from the conjugates `αᵢ` of an algebraic integer of degree `d` and from their `p`-th powers,
`p ∈ Q`, gives for every multiplicity `k ≥ 1` and every finite set `Q` of primes the inequality

`2 d k ∑_{p ∈ Q} log p ≤ d (2k² + |Q|) log n + 2 n (k + ∑_{p ∈ Q} p) L`,  `n = d (k + |Q|)`,

with `L = log M(α)`. This file shows that these inequalities force
`L ≥ c (log log d / log d)³` for an absolute constant `c > 0` once `d` is large.

With `m = log d`, `ℓ = log m` and `u = m / ℓ`, take `k = ⌈96 u⌉`, `N = 32 k ⌈m⌉` and for `Q` the
primes in `(√N, N]`. Chebyshev's bounds give `∑_{p ∈ Q} log p ≥ N / 4` and
`|Q| log N ≤ 6 N`, while `∑_{p ∈ Q} p ≤ N |Q|` and `log n ≤ 2 m`. The left side is then at least
`k N / 4 ≍ u² m`, and the factor of `L` is `O(u⁵ m)`, so `L ≥ c u⁻³`.

## Main results

* `POLY.Polynomial.exists_dobrowolski_analytic`: the statement above.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, proof of Theorem 2.5,
  pp. 21–22.
* D. C. Cantor, E. G. Straus, *On a conjecture of D. H. Lehmer*, Acta Arith. 42 (1982).
-/

public section

open Finset

namespace POLY

namespace Polynomial

/-- The primes `p` with `⌊√N⌋ < p ≤ N`. -/
def primeWindow (N : ℕ) : Finset ℕ := (Nat.primesLE N).filter (Nat.sqrt N < ·)

/-- Membership in `primeWindow N`. -/
theorem mem_primeWindow {N p : ℕ} :
    p ∈ primeWindow N ↔ (p ≤ N ∧ p.Prime) ∧ Nat.sqrt N < p := by
  rw [primeWindow, mem_filter, Nat.mem_primesLE]

/-- The sum of `log p` over `primeWindow N` is at least `θ(N) - θ(⌊√N⌋)`. -/
theorem theta_sub_le_sum_log_primeWindow (N : ℕ) :
    Chebyshev.theta (N : ℝ) - Chebyshev.theta (Nat.sqrt N : ℝ) ≤
      ∑ p ∈ primeWindow N, Real.log p := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_filter_add_sum_filter_not (Nat.primesLE N) (Nat.sqrt N < ·)]
  have : ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ Nat.sqrt N < p), Real.log p ≤
      ∑ p ∈ Nat.primesLE (Nat.sqrt N), Real.log p := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ Real.log_natCast_nonneg p
    intro p hp
    rw [mem_filter, Nat.mem_primesLE] at hp
    rw [Nat.mem_primesLE]
    exact ⟨not_lt.mp hp.2, hp.1.2⟩
  rw [primeWindow]
  linarith

/-- For `N ≥ 40⁴`, the primes in `(√N, N]` satisfy `∑ log p ≥ N / 4`. -/
theorem quarter_le_sum_log_primeWindow {N : ℕ} (hN : 2560000 ≤ N) :
    (N : ℝ) / 4 ≤ ∑ p ∈ primeWindow N, Real.log p := by
  have hN' : (2560000 : ℝ) ≤ N := by exact_mod_cast hN
  have ht0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hr0 : 0 ≤ √(√(N : ℝ)) := Real.sqrt_nonneg _
  have htN : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (by positivity)
  have hrt : √(√(N : ℝ)) ^ 2 = √(N : ℝ) := Real.sq_sqrt ht0
  set t := √(N : ℝ)
  set r := √t
  have hr4 : r ^ 4 = N := by rw [← htN, ← hrt]; ring
  have hr40 : 40 ≤ r :=
    le_of_pow_le_pow_left₀ (n := 4) four_ne_zero hr0 (by rw [hr4]; linarith)
  have hlogN : Real.log N ≤ 4 * r := by
    rw [← hr4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (x := r) (by linarith)
    push_cast
    linarith
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this
    linarith
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have hlogN1 : Real.log (N + 1) ≤ 1 + 4 * r := by
    have h1 : Real.log (N + 1) ≤ Real.log (2 * N) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith
  have hθ := Chebyshev.theta_ge N
  have hs : (Nat.sqrt N : ℝ) ≤ t := Real.nat_sqrt_le_real_sqrt
  have hθs := Chebyshev.theta_le_log4_mul_x (x := (Nat.sqrt N : ℝ)) (by positivity)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (x := 4) (by norm_num)
    linarith
  have hθs' : Chebyshev.theta (Nat.sqrt N : ℝ) ≤ 3 * r ^ 2 := by
    rw [hrt]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num), Nat.cast_nonneg (α := ℝ) N.sqrt]
  have hmain := theta_sub_le_sum_log_primeWindow N
  have h2 : 2 * t * Real.log N ≤ 2 * r ^ 2 * (4 * r) := by
    rw [hrt]
    exact mul_le_mul_of_nonneg_left hlogN (by positivity)
  have hNlog : (N : ℝ) / 2 ≤ N * Real.log 2 := by nlinarith
  have hpoly : 1 + 4 * r + 8 * r ^ 3 + 3 * r ^ 2 ≤ r ^ 4 / 4 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) hr40 3, pow_le_pow_left₀ (by norm_num) hr40 2]
  linarith

/-- The primes in `(√N, N]` satisfy `|Q| log N ≤ 6 N`. -/
theorem card_mul_log_le_primeWindow (N : ℕ) :
    ((primeWindow N).card : ℝ) * Real.log N ≤ 6 * N := by
  have h1 : ((primeWindow N).card : ℝ) * Real.log N ≤
      ∑ p ∈ primeWindow N, 2 * Real.log p := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    rw [mem_primeWindow] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast hp.1.2.one_lt.le))
    have hNp : (N : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sqrt_lt'.mp hp.2).le
    have := Real.log_le_log (by exact_mod_cast h) hNp
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have h2 : ∑ p ∈ primeWindow N, Real.log p ≤ Chebyshev.theta (N : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun p _ _ ↦ Real.log_natCast_nonneg p
  have h3 := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (x := 4) (by norm_num)
    linarith
  rw [← mul_sum] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- The primes in `(√N, N]` satisfy `∑ p ≤ N |Q|`. -/
theorem sum_le_mul_card_primeWindow (N : ℕ) :
    ∑ p ∈ primeWindow N, (p : ℝ) ≤ N * (primeWindow N).card := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp ↦ by exact_mod_cast (mem_primeWindow.mp hp).1.1

/-- Size bound for the parameters of the Cantor–Straus argument: `k + |Q| ≤ 40000 u²`. -/
theorem add_le_of_dobrowolski_params {m u k N S : ℝ} (hu : 1 ≤ u) (hm : 1 ≤ m)
    (hk2 : k ≤ 97 * u) (hN2 : N ≤ 64 * k * m) (hS : S * m ≤ 6 * N * u) :
    S ≤ 37248 * u ^ 2 ∧ k + S ≤ 40000 * u ^ 2 := by
  have hS1 : S ≤ 384 * k * u := by nlinarith
  have hS2 : S ≤ 37248 * u ^ 2 := by nlinarith
  exact ⟨hS2, by nlinarith⟩

/-- The real-variable core of the analytic argument: with `u = log d / log log d`,
`m = log d`, `L = log M`, and parameters `k ≍ u`, `N ≍ k m`, a prime set with
`∑ log p ≥ N / 4`, `|Q| m ≤ 6 N u` and `∑ p ≤ N |Q|`, the Cantor–Straus inequality gives
`L u³ ≥ 10⁻⁹`. -/
theorem le_mul_pow_of_dobrowolski {m u k N S A P L : ℝ} (hu : 1 ≤ u) (hm : 1 ≤ m)
    (hk1 : 96 * u ≤ k) (hk2 : k ≤ 97 * u) (hN1 : 32 * k * m ≤ N) (hN2 : N ≤ 64 * k * m)
    (hA : N / 4 ≤ A) (hS0 : 0 ≤ S) (hS : S * m ≤ 6 * N * u) (hP : P ≤ N * S) (hL : 0 ≤ L)
    (h : 2 * k * A ≤ (2 * k ^ 2 + S) * (2 * m) + 2 * (k + S) * (k + P) * L) :
    1 / 10 ^ 9 ≤ L * u ^ 3 := by
  have hk0 : 0 ≤ k := by linarith
  have hN0 : 0 ≤ N := by nlinarith
  obtain ⟨hS2, hKS⟩ := add_le_of_dobrowolski_params hu hm hk2 hN2 hS
  have h1 : k * N / 4 ≤ 2 * (k + S) * (k + P) * L := by
    have e1 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * k)
    have e2 := mul_le_mul_of_nonneg_left hN1 hk0
    have e3 := mul_le_mul_of_nonneg_left hk1 hN0
    nlinarith
  have hkm : k * m ≤ 97 * u * m := by nlinarith
  have hKP : k + P ≤ 3 * 10 ^ 8 * m * u ^ 3 := by
    have hNS : N * S ≤ 64 * (97 * u * m) * (37248 * u ^ 2) := by
      have := mul_le_mul hN2 hS2 hS0 (by nlinarith)
      nlinarith
    have hu3 : u ≤ u ^ 3 := le_self_pow₀ hu (by norm_num)
    nlinarith
  have hkN : 294912 * u ^ 2 * m ≤ k * N := by
    have e2 := mul_le_mul_of_nonneg_left hN1 hk0
    have : 96 * u * (96 * u) ≤ k * k := mul_le_mul hk1 hk1 (by positivity) hk0
    nlinarith
  have hB : 0 ≤ 3 * 10 ^ 8 * m * u ^ 3 := by positivity
  have h3 : (k + S) * (k + P) ≤ 40000 * u ^ 2 * (3 * 10 ^ 8 * m * u ^ 3) :=
    (mul_le_mul_of_nonneg_left hKP (by linarith)).trans
      (mul_le_mul_of_nonneg_right hKS hB)
  have h4 : 73728 * (u ^ 2 * m) ≤ (u ^ 2 * m) * (24 * 10 ^ 12 * (L * u ^ 3)) := by
    nlinarith [mul_le_mul_of_nonneg_right h3 hL]
  have hum : 0 < u ^ 2 * m := by positivity
  have := le_of_mul_le_mul_left (by linarith : (u ^ 2 * m) * 73728 ≤
    (u ^ 2 * m) * (24 * 10 ^ 12 * (L * u ^ 3))) hum
  linarith

/-- For `m ≥ 3 ⋅ 10⁶` and `1 ≤ u ≤ 2 m`, `40000 u² ≤ eᵐ`. -/
theorem le_exp_of_dobrowolski {m u : ℝ} (hm : 3 * 10 ^ 6 ≤ m) (hu : 1 ≤ u) (hu2 : u ≤ 2 * m) :
    40000 * u ^ 2 ≤ Real.exp m := by
  have h := Real.pow_div_factorial_le_exp (x := m) (by linarith) 3
  norm_num [Nat.factorial] at h
  have : u ^ 2 ≤ (2 * m) ^ 2 := pow_le_pow_left₀ (by linarith) hu2 2
  nlinarith

/-- For `m ≥ 3 ⋅ 10⁶`, with `ℓ = log m` and `u = m / ℓ`: `1/2 ≤ ℓ ≤ m` and `1 ≤ u ≤ 2 m`. -/
theorem log_bounds_of_dobrowolski {m : ℝ} (hm : 3 * 10 ^ 6 ≤ m) :
    1 / 2 ≤ Real.log m ∧ Real.log m ≤ m ∧ 1 ≤ m / Real.log m ∧ m / Real.log m ≤ 2 * m := by
  have hℓ : 1 / 2 ≤ Real.log m := by
    have h1 := Real.one_sub_inv_le_log_of_pos (x := m) (by linarith)
    have h2 : m⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hℓm : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine ⟨hℓ, hℓm, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- For `u ≥ 1` and `m ≥ 0` there are `k = ⌈96 u⌉` and `N = 32 k ⌈m⌉` with `96 u ≤ k ≤ 97 u`,
`k ≥ 1` and `32 k m ≤ N ≤ 64 k m`. -/
theorem exists_dobrowolski_params {m u : ℝ} (hm : 1 ≤ m) (hu : 1 ≤ u) :
    ∃ k N : ℕ, 96 * u ≤ k ∧ (k : ℝ) ≤ 97 * u ∧ 1 ≤ k ∧ 32 * k * m ≤ N ∧
      (N : ℝ) ≤ 64 * k * m := by
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = ⌈96 * u⌉₊ := ⟨_, rfl⟩
  have hk1 : 96 * u ≤ k := hk_def ▸ Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ 97 * u := by
    have := Nat.ceil_lt_add_one (R := ℝ) (show 0 ≤ 96 * u by linarith)
    rw [← hk_def] at this
    linarith
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = 32 * k * ⌈m⌉₊ := ⟨_, rfl⟩
  have hNc : (N : ℝ) = 32 * k * ⌈m⌉₊ := by rw [hN_def]; push_cast; ring
  refine ⟨k, N, hk1, hk2, by exact_mod_cast (show (1 : ℝ) ≤ k by linarith), ?_, ?_⟩
  · rw [hNc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  · have := Nat.ceil_lt_add_one (show 0 ≤ m by linarith)
    rw [hNc]
    nlinarith

/-- **The analytic half of Dobrowolski's bound.** If, for every `k ≥ 1` and every finite set
`Q` of primes, `2 d k ∑ log p ≤ d (2k² + |Q|) log n + 2 n (k + ∑ p) L` with `n = d (k + |Q|)`,
then `L ≥ c (log log d / log d)³` for an absolute `c > 0` and all large `d`.
(Brunault–Zudilin, proof of Theorem 2.5, pp. 21–22.) -/
theorem exists_dobrowolski_analytic :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ L : ℝ, 0 ≤ L →
      (∀ k : ℕ, 1 ≤ k → ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
        2 * d * k * ∑ p ∈ Q, Real.log p ≤
          d * (2 * k ^ 2 + Q.card) * Real.log (d * (k + Q.card)) +
            2 * (d * (k + Q.card)) * (k + ∑ p ∈ Q, (p : ℝ)) * L) →
      c * (Real.log (Real.log d) / Real.log d) ^ 3 ≤ L := by
  refine ⟨1 / 10 ^ 9, by positivity, ⌈Real.exp (3 * 10 ^ 6)⌉₊, fun d hd L hL h ↦ ?_⟩
  have hd' : Real.exp (3 * 10 ^ 6) ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hd0 : (0 : ℝ) < d := (Real.exp_pos _).trans_le hd'
  have hm : 3 * 10 ^ 6 ≤ Real.log d := by
    rw [← Real.log_exp (3 * 10 ^ 6)]
    exact Real.log_le_log (Real.exp_pos _) hd'
  have hdm : (d : ℝ) = Real.exp (Real.log d) := (Real.exp_log hd0).symm
  set m := Real.log d
  obtain ⟨hℓ, hℓm, hu, hu2⟩ := log_bounds_of_dobrowolski hm
  have hul : m / Real.log m * Real.log m = m := div_mul_cancel₀ _ (by linarith)
  set ℓ := Real.log m
  set u := m / ℓ
  obtain ⟨k, N, hk1, hk2, hk, hN1, hN2⟩ := exists_dobrowolski_params (m := m) (by linarith) hu
  have hNm : m ≤ N := by nlinarith
  have hN : 2560000 ≤ N := by exact_mod_cast (show (2560000 : ℝ) ≤ N by linarith)
  have hQ : ∀ p ∈ primeWindow N, p.Prime := fun p hp ↦ (mem_primeWindow.mp hp).1.2
  have hA := quarter_le_sum_log_primeWindow hN
  have hlogN : ℓ ≤ Real.log N := Real.log_le_log (by linarith) hNm
  have hS0 : (0 : ℝ) ≤ (primeWindow N).card := Nat.cast_nonneg _
  have hS : ((primeWindow N).card : ℝ) * m ≤ 6 * N * u := by
    calc ((primeWindow N).card : ℝ) * m = (primeWindow N).card * ℓ * u := by
          rw [← hul]; ring
      _ ≤ (primeWindow N).card * Real.log N * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogN hS0) (by linarith)
      _ ≤ 6 * N * u := mul_le_mul_of_nonneg_right (card_mul_log_le_primeWindow N) (by linarith)
  have hP := sum_le_mul_card_primeWindow N
  have hKS := (add_le_of_dobrowolski_params hu (by linarith) hk2 hN2 hS).2
  have hkS : (0 : ℝ) < k + (primeWindow N).card := by linarith
  have hlogn : Real.log (d * (k + (primeWindow N).card)) ≤ 2 * m := by
    rw [Real.log_mul hd0.ne' hkS.ne']
    have : Real.log (k + (primeWindow N).card) ≤ m := by
      rw [← Real.log_exp m]
      exact Real.log_le_log hkS (hKS.trans (le_exp_of_dobrowolski hm hu hu2))
    linarith
  have h' := h k hk (primeWindow N) hQ
  have h2 : 2 * k * ∑ p ∈ primeWindow N, Real.log p ≤
      (2 * k ^ 2 + (primeWindow N).card) * (2 * m) +
        2 * (k + (primeWindow N).card) * (k + ∑ p ∈ primeWindow N, (p : ℝ)) * L := by
    have hX : (0 : ℝ) ≤ d * (2 * k ^ 2 + (primeWindow N).card) :=
      mul_nonneg hd0.le (add_nonneg (by positivity) hS0)
    have := mul_le_mul_of_nonneg_left hlogn hX
    refine le_of_mul_le_mul_left ?_ hd0
    linarith
  have key := le_mul_pow_of_dobrowolski hu (by linarith) hk1 hk2 hN1 hN2 hA hS0 hS hP hL h2
  have hlm : ℓ / m = u⁻¹ := (inv_div m ℓ).symm
  rw [hlm, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact key

end Polynomial

end POLY
