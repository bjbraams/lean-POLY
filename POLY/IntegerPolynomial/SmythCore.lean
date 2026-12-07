/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.IntegerPolynomial.SchurContraction

/-!
# The coefficient argument in Smyth's theorem

Let `θ₀ = 1.3247…` be the real root of `θ³ = θ + 1`. Suppose that `F` and `G` are real Schur
contractions (`POLY.PowerSeries.IsSchur`) with the same constant term `c > 0`, and that
`F = R G` for a power series `R ≠ 1` with integer coefficients and constant term `1`. Then
`c θ₀ ≤ 1`. Applied to the inner and outer Blaschke parts of `P(0) P / P*` for a non-reciprocal
polynomial `P`, with `c = M(P)⁻¹`, this is Smyth's bound `M(P) ≥ θ₀`.

Let `R = 1 + aₖ Xᵏ + …` with `aₖ ≠ 0`, and let `s = 1 - c²`. Comparing coefficients gives
`Fₖ - Gₖ = aₖ c`, while `|Fₖ|, |Gₖ| ≤ s`. If `|aₖ| ≥ 2` then `c ≤ s`. Otherwise `aₖ = ±1` and:

* if the next nonzero coefficient `aₗ` has `l < 2k`, test vectors supported on `{0, l - k, k, l}`
  give `(4 aₗ² c² - 40 c⁴ + 89 c² - 40) / (2 (5 - 8 c²)) ≤ 0`, whence `40 c⁴ - 93 c² + 40 ≥ 0`
  and `c ≤ 0.75479 < θ₀⁻¹`;
* otherwise Schur's second inequality at `k` and `2k` gives `1 - c² - c³ ≥ 0`, that is
  `c θ₀ ≤ 1`.

## Main results

* `POLY.PowerSeries.mul_le_one_of_isSchur`: the statement above.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, §6.1, Lemmas 7 and 10,
  pp. 394–401 (specialised to real coefficients, where Subcase 2.2 of Lemma 10 cannot occur).
* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, proof of Theorem 2.2, pp. 16–17.
-/

public section

open PowerSeries Finset

namespace POLY

namespace PowerSeries

/-- The real root of `θ³ = θ + 1` lies in `(1.3247, 1.3248)`. -/
theorem mem_Ioo_of_cube_eq {θ : ℝ} (hθ : θ ^ 3 = θ + 1) : 1.3247 < θ ∧ θ < 1.3248 := by
  have h1 : 1 < θ := by nlinarith [sq_nonneg (θ - 1), sq_nonneg (θ + 1), sq_nonneg θ]
  constructor <;> nlinarith [sq_nonneg (θ - 1.3247), sq_nonneg (θ - 1.3248)]

/-- A coefficient of `R G` when only the coefficients of `R` indexed by `T` can be nonzero. -/
theorem coeff_map_mul_eq_sum {R : ℤ⟦X⟧} {G : ℝ⟦X⟧} {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ range (n + 1)) (h0 : ∀ i ∈ range (n + 1), i ∉ T → coeff i R = 0) :
    coeff n (PowerSeries.map (Int.castRingHom ℝ) R * G) =
      ∑ i ∈ T, ((coeff i R : ℤ) : ℝ) * coeff (n - i) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (PowerSeries.map (Int.castRingHom ℝ) R) * coeff j G)]
  refine (sum_subset hT fun i hi hiT ↦ ?_).symm.trans (sum_congr rfl fun i _ ↦ ?_)
  · simp [h0 i hi hiT]
  · simp

/-- The final inequality of the case `l < 2k`: if `D = 5 - 8 c² > 0`, `t = 2 a c² / D` and
`2 c² + 2 (v + t c)² + c² / 2 + (a c - v + 3 t c)² / 2 ≤ 4 + 4 t²`, then
`4 a² c² - 40 c⁴ + 89 c² - 40 ≤ 0`. -/
theorem case_one_bound {a c v : ℝ} (hD : 0 < 5 - 8 * c ^ 2)
    (h : 2 * c ^ 2 + 2 * (v + 2 * a * c ^ 2 / (5 - 8 * c ^ 2) * c) ^ 2 + c ^ 2 / 2 +
        (a * c - v + 3 * (2 * a * c ^ 2 / (5 - 8 * c ^ 2)) * c) ^ 2 / 2 ≤
      4 + 4 * (2 * a * c ^ 2 / (5 - 8 * c ^ 2)) ^ 2) :
    4 * a ^ 2 * c ^ 2 - 40 * c ^ 4 + 89 * c ^ 2 - 40 ≤ 0 := by
  set D := 5 - 8 * c ^ 2 with hD_def
  have key : 2 * D ^ 2 * (2 * c ^ 2 + 2 * (v + 2 * a * c ^ 2 / D * c) ^ 2 + c ^ 2 / 2 +
      (a * c - v + 3 * (2 * a * c ^ 2 / D) * c) ^ 2 / 2 - (4 + 4 * (2 * a * c ^ 2 / D) ^ 2)) =
      D * (4 * a ^ 2 * c ^ 2 - 40 * c ^ 4 + 89 * c ^ 2 - 40) +
        5 * (D * v + a * c * (2 * c ^ 2 - 1)) ^ 2 := by
    field_simp
    rw [hD_def]
    ring
  have h1 : 2 * D ^ 2 * (2 * c ^ 2 + 2 * (v + 2 * a * c ^ 2 / D * c) ^ 2 + c ^ 2 / 2 +
      (a * c - v + 3 * (2 * a * c ^ 2 / D) * c) ^ 2 / 2 - (4 + 4 * (2 * a * c ^ 2 / D) ^ 2)) ≤
      0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [key] at h1
  by_contra hP
  push Not at hP
  nlinarith [sq_nonneg (D * v + a * c * (2 * c ^ 2 - 1)), mul_pos hD hP]

/-- The final inequality of the case `l ≥ 2k`: with `s = 1 - c²`, if `c² + c - 1 ≤ x`,
`3 c² > 1` and `s x + c² (2 x - c) ≤ 2 s² - x² - (c - x)²`, then `1 - c² - c³ ≥ 0`. -/
theorem case_two_bound {c x : ℝ} (hc : 0 < c) (hc3 : 1 < 3 * c ^ 2) (hx : c ^ 2 + c - 1 ≤ x)
    (hx0 : 0 ≤ x)
    (h : (1 - c ^ 2) * x + c ^ 2 * (2 * x - c) ≤ 2 * (1 - c ^ 2) ^ 2 - x ^ 2 - (c - x) ^ 2) :
    0 ≤ 1 - c ^ 2 - c ^ 3 := by
  have key : 2 * (1 - c ^ 2) ^ 2 - x ^ 2 - (c - x) ^ 2 - ((1 - c ^ 2) * x + c ^ 2 * (2 * x - c))
      = (1 + c) * (1 - c ^ 2 - c ^ 3) + (2 * x + 3 * c ^ 2 - 1) * (c ^ 2 + c - 1 - x) := by ring
  have h1 : (2 * x + 3 * c ^ 2 - 1) * (c ^ 2 + c - 1 - x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : 0 ≤ (1 + c) * (1 - c ^ 2 - c ^ 3) := by linarith
  exact (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 + c)).mp h2

/-- The case `l ≥ 2k` in real form. Let `s = 1 - c²`, `X - Y = c`, `|X|, |Y| ≤ s`,
`|s F₂ + c X²| ≤ s² - X²`, `|s G₂ + c Y²| ≤ s² - Y²` and `F₂ = G₂ + Y + b c` with `b ≥ 1` or
`b ≤ 0`. If `c² + c > 1` then `1 - c² - c³ ≥ 0`. -/
theorem case_two {c X Y F₂ G₂ b : ℝ} (hc : 0 < c) (hc1 : 1 < c ^ 2 + c) (hb : 1 ≤ b ∨ b ≤ 0)
    (hXY : X - Y = c) (hX : |X| ≤ 1 - c ^ 2) (hY : |Y| ≤ 1 - c ^ 2)
    (hF : |(1 - c ^ 2) * F₂ + c * X ^ 2| ≤ (1 - c ^ 2) ^ 2 - X ^ 2)
    (hG : |(1 - c ^ 2) * G₂ + c * Y ^ 2| ≤ (1 - c ^ 2) ^ 2 - Y ^ 2)
    (hFG : F₂ = G₂ + Y + b * c) : 0 ≤ 1 - c ^ 2 - c ^ 3 := by
  obtain ⟨hX1, hX2⟩ := abs_le.mp hX
  obtain ⟨hY1, hY2⟩ := abs_le.mp hY
  obtain ⟨hF1, hF2⟩ := abs_le.mp hF
  obtain ⟨hG1, hG2⟩ := abs_le.mp hG
  have hs : 0 ≤ 1 - c ^ 2 := (abs_nonneg X).trans hX
  have hc3 : 1 < 3 * c ^ 2 := by nlinarith
  have hY0 : Y ≤ 0 := by nlinarith
  have hX0 : 0 ≤ X := by nlinarith
  obtain rfl : Y = X - c := by linarith
  subst hFG
  rcases hb with hb | hb
  · refine case_two_bound hc hc3 (by linarith) hX0 ?_
    have : (1 - c ^ 2) * X ≤ (1 - c ^ 2) * (X - c + b * c) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hs
    linarith
  · refine case_two_bound (x := c - X) hc hc3 (by linarith) (by linarith) ?_
    have : (1 - c ^ 2) * (c - X) ≤ -((1 - c ^ 2) * (X - c + b * c)) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hs
    linarith

/-- A power series `R ≠ 1` with constant term `1` has a first nonzero coefficient of positive
index. -/
theorem exists_first_coeff_ne_zero {R : ℤ⟦X⟧} (hR0 : coeff 0 R = 1) (hR : R ≠ 1) :
    ∃ k, 0 < k ∧ coeff k R ≠ 0 ∧ ∀ i, 0 < i → i < k → coeff i R = 0 := by
  classical
  have hex : ∃ k, 0 < k ∧ coeff k R ≠ 0 := by
    by_contra h
    push Not at h
    refine hR (PowerSeries.ext fun n ↦ ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hR0]
    · simp [h n hn, coeff_one, hn.ne']
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi hik ↦ by
    by_contra h
    exact Nat.find_min hex hik ⟨hi, h⟩⟩

variable {F G : ℝ⟦X⟧} {R : ℤ⟦X⟧} {c : ℝ} {k : ℕ}

/-- Below the first nonzero index `k` of `R - 1`, the coefficients of `F = R G` and `G` agree. -/
theorem coeff_eq_of_lt_first (hR0 : coeff 0 R = 1)
    (hmin : ∀ i, 0 < i → i < k → coeff i R = 0)
    (hFG : F = PowerSeries.map (Int.castRingHom ℝ) R * G) {j : ℕ} (hj : j < k) :
    coeff j F = coeff j G := by
  rw [hFG, coeff_map_mul_eq_sum (T := {0}) (by simp) fun i hi hiT ↦
    hmin i (by simp only [mem_singleton] at hiT; omega)
      (by simp only [mem_range] at hi; omega)]
  simp [hR0]

/-- At the first nonzero index `k` of `R - 1`, `Fₖ = Gₖ + aₖ G₀`. -/
theorem coeff_first (hR0 : coeff 0 R = 1) (hk : 0 < k)
    (hmin : ∀ i, 0 < i → i < k → coeff i R = 0)
    (hFG : F = PowerSeries.map (Int.castRingHom ℝ) R * G) :
    coeff k F = coeff k G + ((coeff k R : ℤ) : ℝ) * coeff 0 G := by
  rw [hFG, coeff_map_mul_eq_sum (T := {0, k})
    (by intro i hi; simp only [mem_insert, mem_singleton, mem_range] at hi ⊢; omega)
    fun i hi hiT ↦ hmin i (by simp only [mem_insert, mem_singleton] at hiT; omega)
      (by simp only [mem_range] at hi; simp only [mem_insert, mem_singleton] at hiT; omega)]
  rw [sum_pair hk.ne, hR0, Nat.sub_zero, Nat.sub_self]
  push_cast
  ring

/-- A coefficient of `F = R G` at an index `n` with `k < n < 2k` or `n = 2k`, when the only
nonzero coefficients of `R` of index at most `n` are at `0`, `k` and `n`. -/
theorem coeff_second (hR0 : coeff 0 R = 1) (hk : 0 < k) {n : ℕ} (hkn : k < n) (hn : n ≤ 2 * k)
    (hzero : ∀ i, 0 < i → i < n → i ≠ k → coeff i R = 0)
    (hFG : F = PowerSeries.map (Int.castRingHom ℝ) R * G) :
    coeff n F = coeff n G + ((coeff k R : ℤ) : ℝ) * coeff (n - k) G +
      ((coeff n R : ℤ) : ℝ) * coeff 0 G := by
  rw [hFG, coeff_map_mul_eq_sum (T := {0, k, n})
    (by intro i hi; simp only [mem_insert, mem_singleton, mem_range] at hi ⊢; omega)
    fun i hi hiT ↦ ?_]
  · rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_pair (by omega), hR0,
      Nat.sub_zero, Nat.sub_self]
    push_cast
    ring
  · simp only [mem_insert, mem_singleton, not_or] at hiT
    simp only [mem_range] at hi
    exact hzero i (by omega) (by omega) hiT.2.1

/-- The case `l < 2k` of Smyth's argument is impossible when `c > 1 / 1.3248`. -/
theorem case_one_false (hF : IsSchur F) (hG : IsSchur G) (hF0 : coeff 0 F = c)
    (hG0 : coeff 0 G = c) (hc1 : 1 < 1.3248 * c) (hc2 : c ≤ 2 * (1 - c ^ 2))
    (hR0 : coeff 0 R = 1) (hFG : F = PowerSeries.map (Int.castRingHom ℝ) R * G) (hk : 0 < k)
    (hmin : ∀ i, 0 < i → i < k → coeff i R = 0)
    (hε : ((coeff k R : ℤ) : ℝ) = 1 ∨ ((coeff k R : ℤ) : ℝ) = -1) {l : ℕ} (hkl : k < l)
    (hl2 : l < 2 * k) (hRl : coeff l R ≠ 0) (hlmin : ∀ i, k < i → i < l → coeff i R = 0) :
    False := by
  set m := l - k with hm_def
  have hm : 0 < m := by omega
  have hmk : m < k := by omega
  have hFm := coeff_eq_of_lt_first hR0 hmin hFG hmk
  have hFkm := coeff_eq_of_lt_first hR0 hmin hFG (by omega : k - m < k)
  have hFk := coeff_first hR0 hk hmin hFG
  have hFl := coeff_second hR0 hk hkl hl2.le (fun i hi hil hik ↦ by
    rcases lt_or_gt_of_ne hik with h | h
    · exact hmin i hi h
    · exact hlmin i h hil) hFG
  rw [hG0] at hFk hFl
  have ha1 : (1 : ℝ) ≤ ((coeff l R : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ coeff l R ^ 2 := by
      have := sq_pos_of_ne_zero hRl
      omega
    exact_mod_cast this
  set a : ℝ := ((coeff l R : ℤ) : ℝ) with ha
  have hD : 0 < 5 - 8 * c ^ 2 := by nlinarith
  set t : ℝ := 2 * a * c ^ 2 / (5 - 8 * c ^ 2) with ht
  clear_value t a
  set ε : ℝ := ((coeff k R : ℤ) : ℝ) with hε_def
  have h4F := hF.four hm hmk hkl 1 (ε * t) (-ε) t
  have h4G := hG.four hm hmk hkl (-1) (-(ε * t)) (-ε) t
  rw [show l - m = k by omega, show l - k = m by omega, hF0, hFl, hFk, hFm, hFkm] at h4F
  rw [show l - m = k by omega, show l - k = m by omega, hG0] at h4G
  have hsq1 := sq_nonneg (2 * coeff k G + 2 * ε * t * coeff (k - m) G + ε * c)
  have hsq2 := sq_nonneg (2 * coeff l G + ε * coeff m G + a * c + 2 * ε * t * coeff k G +
    ε ^ 2 * c * t)
  have hP := case_one_bound (a := a) (v := ε * coeff m G) hD (by
    rw [← ht]
    clear_value ε
    rcases hε with h | h <;> subst h <;> linarith)
  have hc2' : 0.56975 < c ^ 2 := by
    have := mul_lt_mul'' hc1 hc1 zero_le_one zero_le_one
    linarith
  have hpos : 0 < -40 * c ^ 4 + 93 * c ^ 2 - 40 := by
    linarith [mul_pos (sub_pos.mpr hc2') (sub_pos.mpr (by linarith : c ^ 2 < 1.7553))]
  linarith [mul_le_mul_of_nonneg_right ha1 (sq_nonneg c)]

/-- The case `l ≥ 2k` of Smyth's argument gives `1 - c² - c³ ≥ 0`. -/
theorem case_two_nonneg (hF : IsSchur F) (hG : IsSchur G) (hF0 : coeff 0 F = c)
    (hG0 : coeff 0 G = c) (hc : 0 < c) (hcc : 1 < c ^ 2 + c) (hR0 : coeff 0 R = 1)
    (hFG : F = PowerSeries.map (Int.castRingHom ℝ) R * G) (hk : 0 < k)
    (hmin : ∀ i, 0 < i → i < k → coeff i R = 0)
    (hε : ((coeff k R : ℤ) : ℝ) = 1 ∨ ((coeff k R : ℤ) : ℝ) = -1)
    (hl : ∀ l, k < l → l < 2 * k → coeff l R = 0) : 0 ≤ 1 - c ^ 2 - c ^ 3 := by
  have hFk := coeff_first hR0 hk hmin hFG
  have hF2k := coeff_second hR0 hk (by omega : k < 2 * k) le_rfl (fun i hi hil hik ↦ by
    rcases lt_or_gt_of_ne hik with h | h
    · exact hmin i hi h
    · exact hl i h hil) hFG
  rw [show 2 * k - k = k by omega, hG0] at hF2k
  rw [hG0] at hFk
  have hFk' := hF.abs_coeff_le hk
  have hGk' := hG.abs_coeff_le hk
  have hF2 := hF.abs_coeff_two_mul_le hk
  have hG2 := hG.abs_coeff_two_mul_le hk
  rw [hF0] at hFk' hF2
  rw [hG0] at hGk' hG2
  have hb : 1 ≤ ((coeff (2 * k) R : ℤ) : ℝ) ∨ ((coeff (2 * k) R : ℤ) : ℝ) ≤ 0 := by
    rcases le_or_gt 1 (coeff (2 * k) R) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast (by omega : coeff (2 * k) R ≤ 0))
  rcases hε with h | h
  · rw [h] at hFk hF2k
    exact case_two hc hcc hb (by linarith) hFk' hGk' hF2 hG2 (by rw [hF2k]; ring)
  · rw [h] at hFk hF2k
    refine case_two (X := -coeff k F) (Y := -coeff k G) hc hcc hb (by linarith)
      (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [neg_sq]) (by rwa [neg_sq]) ?_
    rw [hF2k]
    ring

/-- If `θ³ = θ + 1`, `θ > 0` and `1 - c² - c³ ≥ 0`, then `c θ ≤ 1`. -/
theorem mul_le_one_of_one_sub_sq_sub_cube_nonneg {θ : ℝ} (hθ : θ ^ 3 = θ + 1) (hθ0 : 0 < θ)
    (h : 0 ≤ 1 - c ^ 2 - c ^ 3) : c * θ ≤ 1 := by
  by_contra hcθ
  push Not at hcθ
  have h4 : 0 ≤ θ ^ 3 * (1 - c ^ 2 - c ^ 3) := mul_nonneg (by positivity) h
  have h5 : θ ^ 3 * (1 - c ^ 2 - c ^ 3) = θ ^ 3 - θ * (c * θ) ^ 2 - (c * θ) ^ 3 := by ring
  have h6 : θ < θ * (c * θ) ^ 2 := lt_mul_of_one_lt_right hθ0 (one_lt_pow₀ hcθ two_ne_zero)
  have h7 : 1 < (c * θ) ^ 3 := one_lt_pow₀ hcθ three_ne_zero
  linarith

/-- **Coefficient form of Smyth's theorem.** Let `θ³ = θ + 1`. If `F` and `G` are real Schur
contractions with constant term `c > 0` and `F = R G` for a power series `R ≠ 1` with integer
coefficients and constant term `1`, then `c θ ≤ 1`. -/
theorem mul_le_one_of_isSchur {θ : ℝ} (hθ : θ ^ 3 = θ + 1) (hF : IsSchur F) (hG : IsSchur G)
    (hF0 : coeff 0 F = c) (hG0 : coeff 0 G = c) (hc : 0 < c) (hR0 : coeff 0 R = 1) (hR : R ≠ 1)
    (hFG : F = PowerSeries.map (Int.castRingHom ℝ) R * G) : c * θ ≤ 1 := by
  obtain ⟨hθ1, hθ2⟩ := mem_Ioo_of_cube_eq hθ
  by_contra hcθ
  push Not at hcθ
  have hc1 : 1 < 1.3248 * c := by nlinarith
  obtain ⟨k, hk, hRk, hmin⟩ := exists_first_coeff_ne_zero hR0 hR
  have hFk := coeff_first hR0 hk hmin hFG
  have hFk' := hF.abs_coeff_le hk
  have hGk' := hG.abs_coeff_le hk
  rw [hF0] at hFk'
  rw [hG0] at hGk' hFk
  have hak : |((coeff k R : ℤ) : ℝ)| * c ≤ 2 * (1 - c ^ 2) := by
    have h2 : |((coeff k R : ℤ) : ℝ) * c| = |((coeff k R : ℤ) : ℝ)| * c := by
      rw [abs_mul, abs_of_pos hc]
    rw [← h2, show ((coeff k R : ℤ) : ℝ) * c = coeff k F - coeff k G by linarith]
    exact (abs_sub _ _).trans (by linarith)
  have hε : ((coeff k R : ℤ) : ℝ) = 1 ∨ ((coeff k R : ℤ) : ℝ) = -1 := by
    by_contra h
    push Not at h
    have h2 : (2 : ℝ) ≤ |((coeff k R : ℤ) : ℝ)| := by
      have : (2 : ℤ) ≤ |coeff k R| := by
        by_contra h'
        push Not at h'
        have := abs_lt.mp h'
        have h1 : coeff k R ≠ 1 := fun h1 ↦ h.1 (by simp [h1])
        have h2 : coeff k R ≠ -1 := fun h2 ↦ h.2 (by simp [h2])
        omega
      exact_mod_cast this
    nlinarith
  have hc2 : c ≤ 2 * (1 - c ^ 2) := by
    rcases hε with h | h <;> rw [h] at hak <;> simpa using hak
  by_cases hl : ∃ l, k < l ∧ l < 2 * k ∧ coeff l R ≠ 0
  · classical
    exact case_one_false hF hG hF0 hG0 hc1 hc2 hR0 hFG hk hmin hε (Nat.find_spec hl).1
      (Nat.find_spec hl).2.1 (Nat.find_spec hl).2.2 fun i hki hil ↦ by
        by_contra h
        exact Nat.find_min hl hil ⟨hki, by have := (Nat.find_spec hl).2.1; omega, h⟩
  · push Not at hl
    have := case_two_nonneg hF hG hF0 hG0 hc (by nlinarith) hR0 hFG hk hmin hε hl
    exact absurd (mul_le_one_of_one_sub_sq_sub_cube_nonneg hθ (by linarith) this) (not_le.mpr hcθ)

end PowerSeries

end POLY
