/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Complex.Basic

/-!
# Power series of Schur class, algebraically

A power series `F` over `ℝ` or `ℂ` is called here a *Schur contraction* if multiplication by `F`
does not increase the truncated `ℓ²` norms of coefficient sequences:
`∑_{n < N} ‖(F x)ₙ‖² ≤ ∑_{n < N} ‖xₙ‖²` for every power series `x` and every `N`. For the Taylor
series of a function holomorphic near the closed unit disc this is equivalent to `|F| ≤ 1` on the
disc, but the purely algebraic formulation is all that Smyth's theorem needs, and it can be
verified directly for finite Blaschke products.

## Main definitions

* `POLY.PowerSeries.IsSchur`: the contraction property.

## Main results

* `POLY.PowerSeries.IsSchur.mul`, `POLY.PowerSeries.isSchur_C`: closure properties.
* `POLY.PowerSeries.isSchur_blaschke`: the Blaschke factor `(X - α) / (1 - ᾱ X)`, `|α| < 1`.
* `POLY.PowerSeries.isSchur_blaschke_inv`: the factor `(1 - ᾱ X) / (X - α)`, `|α| > 1`.
* `POLY.PowerSeries.IsSchur.re`: real parts of the coefficients of a complex Schur
  contraction form a real Schur contraction.
* `POLY.PowerSeries.IsSchur.abs_coeff_le` and `POLY.PowerSeries.IsSchur.abs_coeff_two_mul_le`:
  the coefficient inequalities `|eₖ| ≤ 1 - e₀²` and
  `|(1 - e₀²) e₂ₖ + e₀ eₖ²| ≤ (1 - e₀²)² - eₖ²` for a real Schur contraction.

## Implementation notes

The Blaschke factor is handled by an energy identity: if `(1 - ᾱ X) y = (X - α) x`, then
`tₙ = yₙ + α xₙ` satisfies `|tₙ₊₁|² + (1 - |α|²) |yₙ|² = |tₙ|² + (1 - |α|²) |xₙ|²` and `t₀ = 0`.
The coefficient inequalities come from test vectors supported on `{0, k}` and `{0, k, 2k}`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, §6.1, Lemmas 1–4,
  pp. 391–394.
* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Lemmas 2.3 and 2.4,
  pp. 15–16.
-/

public section

open PowerSeries Finset

namespace POLY

namespace PowerSeries

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A power series `F` is a *Schur contraction* if multiplication by `F` does not increase the
truncated `ℓ²` norms of coefficient sequences. -/
def IsSchur (F : 𝕜⟦X⟧) : Prop :=
  ∀ (x : 𝕜⟦X⟧) (N : ℕ),
    ∑ n ∈ range N, ‖coeff n (F * x)‖ ^ 2 ≤ ∑ n ∈ range N, ‖coeff n x‖ ^ 2

/-- Schur contractions are closed under multiplication. -/
theorem IsSchur.mul {F G : 𝕜⟦X⟧} (hF : IsSchur F) (hG : IsSchur G) : IsSchur (F * G) :=
  fun x N ↦ by
    rw [mul_assoc]
    exact (hF _ N).trans (hG x N)

/-- A constant of absolute value at most `1` is a Schur contraction. -/
theorem isSchur_C {u : 𝕜} (hu : ‖u‖ ≤ 1) : IsSchur (C u) := fun x N ↦ by
  refine sum_le_sum fun n _ ↦ ?_
  rw [coeff_C_mul, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hu)

/-- The power series `1` is a Schur contraction. -/
theorem isSchur_one : IsSchur (1 : 𝕜⟦X⟧) := by
  simpa using isSchur_C (𝕜 := 𝕜) (u := 1) (by simp)

/-- A finite product of Schur contractions is a Schur contraction. -/
theorem isSchur_multiset_prod {s : Multiset 𝕜⟦X⟧} (hs : ∀ F ∈ s, IsSchur F) :
    IsSchur s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using isSchur_one
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul
      (ih fun F hF ↦ hs F (Multiset.mem_cons_of_mem hF))

/-- The energy identity behind the Blaschke factor: for `ρ² = 1 - |α|²`,
`|ᾱ t + ρ² x|² + ρ² |t - α x|² = |t|² + ρ² |x|²`. -/
theorem norm_sq_blaschke_step (α t x : ℂ) :
    ‖(starRingEnd ℂ) α * t + (1 - ‖α‖ ^ 2) * x‖ ^ 2 + (1 - ‖α‖ ^ 2) * ‖t - α * x‖ ^ 2 =
      ‖t‖ ^ 2 + (1 - ‖α‖ ^ 2) * ‖x‖ ^ 2 := by
  have h (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h1 : ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) = 1 - (‖α‖ ^ 2 : ℝ) := by push_cast; ring
  rw [← Complex.ofReal_pow, ← h1]
  simp only [h, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **Blaschke factor energy estimate.** If `‖β‖ < 1` and `(1 - β̄ X) y = (X - β) x`, then
`∑_{n < N} ‖yₙ‖² ≤ ∑_{n < N} ‖xₙ‖²`. -/
theorem sum_norm_sq_le_of_blaschke {β : ℂ} (hβ : ‖β‖ < 1) {x y : ℂ⟦X⟧}
    (h : (1 - C ((starRingEnd ℂ) β) * X) * y = (X - C β) * x) (N : ℕ) :
    ∑ n ∈ range N, ‖coeff n y‖ ^ 2 ≤ ∑ n ∈ range N, ‖coeff n x‖ ^ 2 := by
  set ρ : ℝ := 1 - ‖β‖ ^ 2 with hρ
  have hρ0 : 0 < ρ := by
    have := norm_nonneg β
    rw [hρ]; nlinarith
  set t : ℕ → ℂ := fun n ↦ coeff n y + β * coeff n x with ht
  have h0 : coeff 0 y = -β * coeff 0 x := by
    have := congrArg (coeff 0) h
    simpa [sub_mul, mul_comm] using this
  have hsucc (n : ℕ) : coeff (n + 1) y = (starRingEnd ℂ) β * coeff n y + coeff n x -
      β * coeff (n + 1) x := by
    have := congrArg (coeff (n + 1)) h
    simp only [sub_mul, one_mul, map_sub, coeff_C_mul, mul_assoc] at this
    rw [mul_comm X y, mul_comm X x, coeff_succ_mul_X, coeff_succ_mul_X] at this
    linear_combination this
  have htsucc (n : ℕ) : t (n + 1) = (starRingEnd ℂ) β * t n + (ρ : ℂ) * coeff n x := by
    simp only [ht, hsucc, hρ]
    push_cast
    rw [← Complex.mul_conj', mul_comm β]
    ring
  have hsum : ∀ N, ‖t N‖ ^ 2 + ρ * ∑ n ∈ range N, ‖coeff n y‖ ^ 2 =
      ρ * ∑ n ∈ range N, ‖coeff n x‖ ^ 2 := by
    intro N
    induction N with
    | zero => simp [ht, h0]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, htsucc]
      have hy : coeff N y = t N - β * coeff N x := by simp [ht]
      have := norm_sq_blaschke_step β (t N) (coeff N x)
      rw [← hy, ← hρ] at this
      rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← hρ] at this
      linear_combination this + ih
  have := hsum N
  have : ρ * ∑ n ∈ range N, ‖coeff n y‖ ^ 2 ≤ ρ * ∑ n ∈ range N, ‖coeff n x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖t N‖]
  exact le_of_mul_le_mul_left this hρ0

/-- The Blaschke factor `(X - α) / (1 - ᾱ X)` with `‖α‖ < 1` is a Schur contraction. -/
theorem isSchur_blaschke {α : ℂ} (hα : ‖α‖ < 1) :
    IsSchur ((X - C α) * (1 - C ((starRingEnd ℂ) α) * X)⁻¹) := fun x N ↦ by
  refine sum_norm_sq_le_of_blaschke hα ?_ N
  have hD : (1 - C ((starRingEnd ℂ) α) * X) * (1 - C ((starRingEnd ℂ) α) * X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc (1 - C ((starRingEnd ℂ) α) * X) * ((X - C α) * (1 - C ((starRingEnd ℂ) α) * X)⁻¹ * x)
      = (X - C α) * x * ((1 - C ((starRingEnd ℂ) α) * X) *
          (1 - C ((starRingEnd ℂ) α) * X)⁻¹) := by ring
    _ = (X - C α) * x := by rw [hD, mul_one]

/-- The factor `(1 - ᾱ X) / (X - α)` with `‖α‖ > 1` is a Schur contraction: it is the Blaschke
factor at `ᾱ⁻¹` times the unimodular constant `ᾱ / α`. -/
theorem isSchur_blaschke_inv {α : ℂ} (hα : 1 < ‖α‖) :
    IsSchur ((1 - C ((starRingEnd ℂ) α) * X) * (X - C α)⁻¹) := fun x N ↦ by
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : (starRingEnd ℂ) α ≠ 0 := by simpa using hα0
  set β : ℂ := ((starRingEnd ℂ) α)⁻¹ with hβ
  have hβ1 : ‖β‖ < 1 := by
    rw [hβ, norm_inv, Complex.norm_conj]
    exact inv_lt_one_of_one_lt₀ hα
  have hD : (X - C α) * (X - C α)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simpa using hα0)
  set y := (1 - C ((starRingEnd ℂ) α) * X) * (X - C α)⁻¹ * x with hy
  have hrel : (X - C α) * y = (1 - C ((starRingEnd ℂ) α) * X) * x := by
    calc (X - C α) * y = (1 - C ((starRingEnd ℂ) α) * X) * x * ((X - C α) * (X - C α)⁻¹) := by
          rw [hy]; ring
      _ = _ := by rw [hD, mul_one]
  clear_value y
  have h1 : C α * C α⁻¹ = (1 : ℂ⟦X⟧) := by rw [← map_mul, mul_inv_cancel₀ hα0, map_one]
  have h2 : C ((starRingEnd ℂ) α) * C β = (1 : ℂ⟦X⟧) := by
    rw [← map_mul, hβ, mul_inv_cancel₀ hc0, map_one]
  have hβc : (starRingEnd ℂ) β = α⁻¹ := by simp [hβ]
  have hrel' : (1 - C ((starRingEnd ℂ) β) * X) * y =
      (X - C β) * (C ((starRingEnd ℂ) α * α⁻¹) * x) := by
    rw [hβc, map_mul]
    linear_combination (-C α⁻¹) * hrel - y * h1 + C α⁻¹ * x * h2
  refine (sum_norm_sq_le_of_blaschke hβ1 hrel' N).trans_eq (sum_congr rfl fun n _ ↦ ?_)
  rw [coeff_C_mul, norm_mul, norm_mul, Complex.norm_conj, norm_inv,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hα0), one_mul]

/-- The real parts of the coefficients of a complex power series. -/
noncomputable def re (f : ℂ⟦X⟧) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (coeff n f).re

/-- The coefficients of `re f` are the real parts of those of `f`. -/
@[simp]
theorem coeff_re (f : ℂ⟦X⟧) (n : ℕ) : coeff n (re f) = (coeff n f).re := by
  simp [re]

/-- Taking real parts of coefficients commutes with multiplication by a power series with integer
coefficients. -/
theorem re_map_int_mul (R : ℤ⟦X⟧) (g : ℂ⟦X⟧) :
    re (map (Int.castRingHom ℂ) R * g) = map (Int.castRingHom ℝ) R * re g := by
  ext n
  simp only [coeff_re, coeff_mul, Complex.re_sum, coeff_map, eq_intCast]
  refine sum_congr rfl fun p _ ↦ ?_
  simp [Complex.mul_re]

/-- The real parts of the coefficients of a complex Schur contraction form a real Schur
contraction. -/
theorem IsSchur.re {f : ℂ⟦X⟧} (hf : IsSchur f) : IsSchur (re f) := fun x N ↦ by
  set xc : ℂ⟦X⟧ := map Complex.ofRealHom x
  have hc (n : ℕ) : coeff n (POLY.PowerSeries.re f * x) = (coeff n (f * xc)).re := by
    simp only [coeff_re, coeff_mul, Complex.re_sum, xc, coeff_map]
    refine sum_congr rfl fun p _ ↦ ?_
    simp [Complex.mul_re]
  have hx (n : ℕ) : ‖coeff n x‖ = ‖coeff n xc‖ := by simp [xc]
  refine le_trans (sum_le_sum fun n _ ↦ ?_) ((hf xc N).trans_eq (sum_congr rfl fun n _ ↦ ?_))
  · rw [hc, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · rw [hx]

/-- The coefficients of `F * (b Xᵏ)`. -/
theorem coeff_mul_C_mul_X_pow {R : Type*} [CommSemiring R] (F : R⟦X⟧) (b : R) (k n : ℕ) :
    coeff n (F * (C b * X ^ k)) = if k ≤ n then b * coeff (n - k) F else 0 := by
  rw [show F * (C b * X ^ k) = C b * (F * X ^ k) by ring, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

/-- **Four-point test vector.** For a real Schur contraction `F` with coefficients `eᵢ` and indices
`0 < m < k < l`, the coefficients of `F x` at `0, m, k, l` for
`x = x₀ + x₁ Xᵐ + x₂ Xᵏ + x₃ Xˡ` have total square at most `x₀² + x₁² + x₂² + x₃²`. -/
theorem IsSchur.four {F : ℝ⟦X⟧} (hF : IsSchur F) {m k l : ℕ} (hm : 0 < m) (hmk : m < k)
    (hkl : k < l) (x₀ x₁ x₂ x₃ : ℝ) :
    (coeff 0 F * x₀) ^ 2 + (coeff m F * x₀ + coeff 0 F * x₁) ^ 2 +
        (coeff k F * x₀ + coeff (k - m) F * x₁ + coeff 0 F * x₂) ^ 2 +
        (coeff l F * x₀ + coeff (l - m) F * x₁ + coeff (l - k) F * x₂ + coeff 0 F * x₃) ^ 2 ≤
      x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
  set x : ℝ⟦X⟧ := C x₀ + C x₁ * X ^ m + C x₂ * X ^ k + C x₃ * X ^ l with hx
  set S : Finset ℕ := {0, m, k, l} with hS
  have hSN : S ⊆ range (l + 1) := by
    intro n hn
    simp only [hS, mem_insert, mem_singleton] at hn
    simp only [mem_range]
    omega
  have hmem : 0 ∉ ({m, k, l} : Finset ℕ) ∧ m ∉ ({k, l} : Finset ℕ) ∧ k ∉ ({l} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have hcx (n : ℕ) : coeff n x = (if n = 0 then x₀ else 0) + (if n = m then x₁ else 0) +
      (if n = k then x₂ else 0) + (if n = l then x₃ else 0) := by
    simp [hx, coeff_C]
  have hcFx (n : ℕ) : coeff n (F * x) = coeff n F * x₀ +
      (if m ≤ n then x₁ * coeff (n - m) F else 0) + (if k ≤ n then x₂ * coeff (n - k) F else 0) +
      (if l ≤ n then x₃ * coeff (n - l) F else 0) := by
    simp only [hx, mul_add, map_add, coeff_mul_C_mul_X_pow, coeff_mul_C]
  have hL : ∑ n ∈ S, ‖coeff n (F * x)‖ ^ 2 ≤ ∑ n ∈ range (l + 1), ‖coeff n x‖ ^ 2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg hSN fun _ _ _ ↦ by positivity) (hF x (l + 1))
  have hR : ∑ n ∈ range (l + 1), ‖coeff n x‖ ^ 2 = ∑ n ∈ S, ‖coeff n x‖ ^ 2 := by
    refine (sum_subset hSN fun n _ hn ↦ ?_).symm
    simp only [hS, mem_insert, mem_singleton, not_or] at hn
    simp [hcx, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  rw [hR, hS, sum_insert hmem.1, sum_insert hmem.2.1, sum_insert hmem.2.2, sum_singleton,
    sum_insert hmem.1, sum_insert hmem.2.1, sum_insert hmem.2.2, sum_singleton] at hL
  simp only [Real.norm_eq_abs, sq_abs, hcFx, hcx] at hL
  have h1 : ¬ m ≤ 0 := by omega
  have h2 : ¬ k ≤ 0 := by omega
  have h3 : ¬ l ≤ 0 := by omega
  have h4 : ¬ k ≤ m := by omega
  have h5 : ¬ l ≤ m := by omega
  have h6 : ¬ l ≤ k := by omega
  have h7 : m ≠ 0 := by omega
  have h8 : k ≠ 0 := by omega
  have h9 : l ≠ 0 := by omega
  have h10 : k ≠ m := by omega
  have h11 : l ≠ m := by omega
  have h12 : l ≠ k := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h7.symm, h8.symm, h9.symm,
    h10.symm, h11.symm, h12.symm, ite_true, ite_false, le_refl, hmk.le, hkl.le,
    (hmk.trans hkl).le, Nat.sub_self] at hL
  linear_combination hL

/-- **Two-point test vector.** -/
theorem IsSchur.two {F : ℝ⟦X⟧} (hF : IsSchur F) {k : ℕ} (hk : 0 < k) (x₀ x₁ : ℝ) :
    (coeff 0 F * x₀) ^ 2 + (coeff k F * x₀ + coeff 0 F * x₁) ^ 2 ≤ x₀ ^ 2 + x₁ ^ 2 := by
  have := hF.four hk (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)) x₀ x₁ 0 0
  nlinarith [sq_nonneg (coeff (k + 1) F * x₀ + coeff (k + 1 - k) F * x₁ + coeff 0 F * 0),
    sq_nonneg (coeff (k + 1 + 1) F * x₀ + coeff (k + 1 + 1 - k) F * x₁ +
      coeff (k + 1 + 1 - (k + 1)) F * 0 + coeff 0 F * 0)]

/-- **Three-point test vector.** -/
theorem IsSchur.three {F : ℝ⟦X⟧} (hF : IsSchur F) {k : ℕ} (hk : 0 < k) (x₀ x₁ x₂ : ℝ) :
    (coeff 0 F * x₀) ^ 2 + (coeff k F * x₀ + coeff 0 F * x₁) ^ 2 +
        (coeff (2 * k) F * x₀ + coeff k F * x₁ + coeff 0 F * x₂) ^ 2 ≤
      x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by
  have := hF.four hk (by omega : k < 2 * k) (Nat.lt_succ_self (2 * k)) x₀ x₁ x₂ 0
  rw [show 2 * k - k = k by omega] at this
  nlinarith [sq_nonneg (coeff (2 * k + 1) F * x₀ + coeff (2 * k + 1 - k) F * x₁ +
    coeff (2 * k + 1 - 2 * k) F * x₂ + coeff 0 F * 0)]

/-- If `A + 2 t K + t² ρ K ≥ 0` for all real `t` and `ρ ≥ 0`, then `K ≥ 0`. -/
theorem nonneg_of_forall_quadratic {A K ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ t : ℝ, 0 ≤ A + 2 * t * K + t ^ 2 * ρ * K) : 0 ≤ K := by
  by_contra hK
  push Not at hK
  have ht : 0 < (|A| + 1) / (-2 * K) := div_pos (by positivity) (by linarith)
  have h1 := h ((|A| + 1) / (-2 * K))
  have h2 : 2 * ((|A| + 1) / (-2 * K)) * K = -(|A| + 1) := by
    field_simp [hK.ne]
  have h3 : ((|A| + 1) / (-2 * K)) ^ 2 * ρ * K ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hK.le
  linarith [le_abs_self A]

/-- **Schur's first inequality.** The coefficients `eᵢ` of a real Schur contraction satisfy
`|eₖ| ≤ 1 - e₀²` for `k ≥ 1`. (Schinzel, Lemma 3, (1), p. 392.) -/
theorem IsSchur.abs_coeff_le {F : ℝ⟦X⟧} (hF : IsSchur F) {k : ℕ} (hk : 0 < k) :
    |coeff k F| ≤ 1 - coeff 0 F ^ 2 := by
  set c := coeff 0 F
  set e := coeff k F
  have h0 := hF.two hk 1 0
  have hs : 0 ≤ 1 - c ^ 2 := by nlinarith [sq_nonneg e]
  have hK : 0 ≤ (1 - c ^ 2) ^ 2 - e ^ 2 := by
    refine nonneg_of_forall_quadratic (A := 1 - c ^ 2 - e ^ 2) hs fun t ↦ ?_
    have := hF.two hk (1 + t * (1 - c ^ 2)) (t * e * c)
    linear_combination this
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Schur's second inequality.** The coefficients `eᵢ` of a real Schur contraction satisfy
`|(1 - e₀²) e₂ₖ + e₀ eₖ²| ≤ (1 - e₀²)² - eₖ²` for `k ≥ 1`. (Schinzel, Lemma 3, (2), p. 392,
multiplied by `1 - e₀²`.) -/
theorem IsSchur.abs_coeff_two_mul_le {F : ℝ⟦X⟧} (hF : IsSchur F) {k : ℕ} (hk : 0 < k) :
    |(1 - coeff 0 F ^ 2) * coeff (2 * k) F + coeff 0 F * coeff k F ^ 2| ≤
      (1 - coeff 0 F ^ 2) ^ 2 - coeff k F ^ 2 := by
  set c := coeff 0 F
  set e₁ := coeff k F
  set e₂ := coeff (2 * k) F
  set s := 1 - c ^ 2 with hs_def
  have h1 := hF.abs_coeff_le hk
  have hs : 0 ≤ s := (abs_nonneg _).trans h1
  have hρ : 0 ≤ s ^ 2 - e₁ ^ 2 := by
    rw [sub_nonneg, ← sq_abs e₁]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  set ρ := s ^ 2 - e₁ ^ 2
  set w := s * e₂ + c * e₁ ^ 2
  have hK : 0 ≤ ρ ^ 2 - w ^ 2 := by
    refine nonneg_of_forall_quadratic (A := s * (1 - c ^ 2 - e₁ ^ 2 - e₂ ^ 2)) hρ fun t ↦ ?_
    have := hF.three hk (1 + t * ρ) (t * e₁ * (e₂ + c * s)) (t * c * w)
    have := mul_le_mul_of_nonneg_left this hs
    linear_combination this
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end PowerSeries

end POLY
