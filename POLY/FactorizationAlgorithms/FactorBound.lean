/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import POLY.Cyclotomic.Coefficients

/-!
# The Landau–Mignotte factor bound

Let `f ∈ ℤ[x]` be nonzero and `g = ∑ b_j x^j ∈ ℤ[x]` a divisor of `f` of degree `m`. This file
states the Landau–Mignotte bounds on the coefficients of `g` in terms of the Euclidean norm
`‖f‖₂` of the coefficient vector of `f` (synopsis item 10.6).

Notation, following Mathlib: the Mahler measure of `g ∈ ℤ[x]` is
`g.mapMahlerMeasure (Int.castRingHom ℂ)`; `‖f‖₂ = √(∑ |aᵢ|²)` is written
`√(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)`; the length `L(g) = ∑ |b_j|` is
`g.sum fun _ a ↦ ‖a‖`; and the height `H(g) = max |b_j|` is `Polynomial.supNorm g`.

The first inequality `|b_j| ≤ (m choose j) M(g)` is Mathlib's
`Polynomial.norm_coeff_le_choose_mul_mapMahlerMeasure` (with `Complex.isometry_intCast`).

## Main results

* `POLY.Polynomial.mapMahlerMeasure_le_sqrt_sum_sq_norm_coeff`: Landau's inequality
  `M(p) ≤ ‖p‖₂`, transferred along an isometric embedding into `ℂ`.
* `POLY.Polynomial.sum_norm_coeff_le_two_pow_mul_mapMahlerMeasure`: `L(p) ≤ 2^{deg p} M(p)`.
* `POLY.Polynomial.mapMahlerMeasure_le_of_dvd`: `M(g) ≤ |lc(g)/lc(f)| ‖f‖₂`.
* `POLY.Polynomial.norm_coeff_le_of_dvd`: `|b_j| ≤ (m choose j) |lc(g)/lc(f)| ‖f‖₂`.
* `POLY.Polynomial.supNorm_le_of_dvd`: `H(g) ≤ (m choose ⌊m/2⌋) ‖f‖₂`.
* `POLY.Polynomial.sum_norm_coeff_le_of_dvd`: `L(g) ≤ 2^m ‖f‖₂`.
* `POLY.Polynomial.prod_sum_norm_coeff_le_of_prod_dvd`: if `g₁ ⋯ g_k ∣ f`, then
  `L(g₁) ⋯ L(g_k) ≤ 2^{deg g₁ + ⋯ + deg g_k} ‖f‖₂`.
* `POLY.Polynomial.cyclotomic_105_dvd_and_coeff`: a factor can have larger coefficients than
  `f`: `Φ₁₀₅` divides `x¹⁰⁵ - 1` and has the coefficient `-2`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Theorem 6.32, p. 165, and
  Corollary 6.33, p. 166; the example `Φ₁₀₅` is on p. 164.
* M. Mignotte, *Mathematics for Computer Algebra*, §4.4, p. 158.
* M. Mignotte and D. Ştefănescu, *Polynomials: An Algorithmic Approach*, Lemma 2.1.9, p. 84,
  and Proposition 4.2.2, p. 252.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Generic

variable {A : Type*} [NormedRing A] {v : A →+* ℂ}

/-- **Landau's inequality** for `mapMahlerMeasure`: for an isometric embedding `v : A → ℂ`,
`M(p) ≤ ‖p‖₂`. This transfers Mathlib's `Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`
along `v`. -/
theorem mapMahlerMeasure_le_sqrt_sum_sq_norm_coeff (hv : Isometry v) (p : A[X]) :
    p.mapMahlerMeasure v ≤ √(∑ i ∈ p.support, ‖p.coeff i‖ ^ 2) := by
  refine (mahlerMeasure_le_sqrt_sum_sq_norm_coeff _).trans_eq ?_
  rw [support_map_of_injective _ hv.injective]
  exact congrArg _ <| Finset.sum_congr rfl fun i _ ↦ by
    rw [coeff_map, hv.norm_map_of_map_zero (map_zero _)]

/-- The length of a polynomial is bounded by its Mahler measure: `L(p) ≤ 2^{deg p} M(p)`.
This sums the coefficient bound `Polynomial.norm_coeff_le_choose_mul_mapMahlerMeasure`. -/
theorem sum_norm_coeff_le_two_pow_mul_mapMahlerMeasure (hv : Isometry v) (p : A[X]) :
    (p.sum fun _ a ↦ ‖a‖) ≤ 2 ^ p.natDegree * p.mapMahlerMeasure v := by
  rw [sum_def]
  calc ∑ j ∈ p.support, ‖p.coeff j‖ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg supp_subset_range_natDegree_succ
          fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), (p.natDegree.choose j : ℝ) * p.mapMahlerMeasure v :=
        Finset.sum_le_sum fun j _ ↦ norm_coeff_le_choose_mul_mapMahlerMeasure _ hv j p
    _ = 2 ^ p.natDegree * p.mapMahlerMeasure v := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

end Generic

/-- `mapMahlerMeasure` is multiplicative over finite products. -/
theorem mapMahlerMeasure_prod {A : Type*} [CommSemiring A] (v : A →+* ℂ) {ι : Type*}
    (s : Finset ι) (g : ι → A[X]) :
    (∏ i ∈ s, g i).mapMahlerMeasure v = ∏ i ∈ s, (g i).mapMahlerMeasure v := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, mapMahlerMeasure_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mapMahlerMeasure_mul, ih]

/-- If `g` divides the nonzero `f` in `ℤ[x]`, then `|lc(g)/lc(f)| ≤ 1`. -/
theorem abs_leadingCoeff_div_le_one {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f) :
    |(g.leadingCoeff : ℝ) / f.leadingCoeff| ≤ 1 := by
  obtain ⟨h, rfl⟩ := hgf
  have hg : g ≠ 0 := left_ne_zero_of_mul hf
  have hh : h ≠ 0 := right_ne_zero_of_mul hf
  rw [leadingCoeff_mul, Int.cast_mul,
    div_mul_cancel_left₀ (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg)), abs_inv]
  refine inv_le_one_of_one_le₀ ?_
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hh)

/-- **Mahler measure of a factor**: if `g` divides the nonzero `f` in `ℤ[x]`, then
`M(g) ≤ |lc(g)/lc(f)| ‖f‖₂`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
Theorem 6.32, p. 165. -/
theorem mapMahlerMeasure_le_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f) :
    g.mapMahlerMeasure (Int.castRingHom ℂ) ≤
      |(g.leadingCoeff : ℝ) / f.leadingCoeff| * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) := by
  obtain ⟨h, rfl⟩ := hgf
  have hv : Isometry (Int.castRingHom ℂ) := Complex.isometry_intCast
  have hg : g ≠ 0 := left_ne_zero_of_mul hf
  have hh : h ≠ 0 := right_ne_zero_of_mul hf
  have hS := mapMahlerMeasure_le_sqrt_sum_sq_norm_coeff hv (g * h)
  rw [mapMahlerMeasure_mul] at hS
  have hlch : |(h.leadingCoeff : ℝ)| ≤ h.mapMahlerMeasure (Int.castRingHom ℂ) := by
    rw [← Int.norm_eq_abs]
    exact leadingCoeff_le_mapMahlerMeasure h _ hv
  have hlc0 : 0 < |(h.leadingCoeff : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh))
  rw [leadingCoeff_mul, Int.cast_mul,
    div_mul_cancel_left₀ (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg)), abs_inv,
    inv_mul_eq_div, le_div_iff₀ hlc0]
  exact (mul_le_mul_of_nonneg_left hlch (mapMahlerMeasure_nonneg _ _)).trans hS

/-- **Landau–Mignotte bound**: if `g = ∑ b_j x^j` of degree `m` divides the nonzero `f` in
`ℤ[x]`, then `|b_j| ≤ (m choose j) |lc(g)/lc(f)| ‖f‖₂` for every `j`. See von zur
Gathen–Gerhard, *Modern Computer Algebra*, Theorem 6.32, p. 165. -/
theorem norm_coeff_le_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f) (j : ℕ) :
    ‖g.coeff j‖ ≤ g.natDegree.choose j *
      (|(g.leadingCoeff : ℝ) / f.leadingCoeff| * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)) :=
  (norm_coeff_le_choose_mul_mapMahlerMeasure _ Complex.isometry_intCast j g).trans
    (mul_le_mul_of_nonneg_left (mapMahlerMeasure_le_of_dvd hf hgf) (Nat.cast_nonneg _))

/-- **Height of a factor**: if `g` of degree `m` divides the nonzero `f` in `ℤ[x]`, then
`H(g) ≤ (m choose ⌊m/2⌋) ‖f‖₂`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
Corollary 6.33, p. 166. -/
theorem supNorm_le_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f) :
    g.supNorm ≤ g.natDegree.choose (g.natDegree / 2) * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) := by
  obtain ⟨i, hi⟩ := g.exists_eq_supNorm
  rw [hi]
  refine (norm_coeff_le_of_dvd hf hgf i).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact_mod_cast Nat.choose_le_middle i g.natDegree
  · exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (abs_leadingCoeff_div_le_one hf hgf)

/-- **Length of a factor**: if `g` of degree `m` divides the nonzero `f` in `ℤ[x]`, then
`L(g) = ∑ |b_j| ≤ 2^m ‖f‖₂`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
Corollary 6.33, p. 166. -/
theorem sum_norm_coeff_le_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f) :
    (g.sum fun _ a ↦ ‖a‖) ≤ 2 ^ g.natDegree * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) := by
  refine (sum_norm_coeff_le_two_pow_mul_mapMahlerMeasure (v := Int.castRingHom ℂ)
    Complex.isometry_intCast g).trans ?_
  refine mul_le_mul_of_nonneg_left ((mapMahlerMeasure_le_of_dvd hf hgf).trans ?_) (by positivity)
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (abs_leadingCoeff_div_le_one hf hgf)

/-- **Factor bound for several factors**: if the product `g₁ ⋯ g_k` divides the nonzero `f` in
`ℤ[x]`, then `L(g₁) ⋯ L(g_k) ≤ 2^{deg g₁ + ⋯ + deg g_k} ‖f‖₂`. See Mignotte, *Mathematics for
Computer Algebra*, §4.4, p. 158, Theorem 4. -/
theorem prod_sum_norm_coeff_le_of_prod_dvd {ι : Type*} {s : Finset ι} {f : ℤ[X]}
    {g : ι → ℤ[X]} (hf : f ≠ 0) (hgf : ∏ i ∈ s, g i ∣ f) :
    ∏ i ∈ s, ((g i).sum fun _ a ↦ ‖a‖) ≤
      2 ^ (∑ i ∈ s, (g i).natDegree) * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) := by
  have hv : Isometry (Int.castRingHom ℂ) := Complex.isometry_intCast
  calc ∏ i ∈ s, ((g i).sum fun _ a ↦ ‖a‖)
      ≤ ∏ i ∈ s, (2 ^ (g i).natDegree * (g i).mapMahlerMeasure (Int.castRingHom ℂ)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by rw [sum_def]; positivity)
          fun i _ ↦ sum_norm_coeff_le_two_pow_mul_mapMahlerMeasure hv (g i)
    _ = 2 ^ (∑ i ∈ s, (g i).natDegree) *
          (∏ i ∈ s, g i).mapMahlerMeasure (Int.castRingHom ℂ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mapMahlerMeasure_prod]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left
          ((mapMahlerMeasure_le_of_dvd hf hgf).trans ?_) (by positivity)
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (abs_leadingCoeff_div_le_one hf hgf)

/-- **A factor with larger coefficients**: `Φ₁₀₅` divides `x¹⁰⁵ - 1`, whose coefficients all
have absolute value at most `1`, and has the coefficient `-2` at `x⁷`.
See von zur Gathen–Gerhard, *Modern Computer Algebra*, p. 164. -/
theorem cyclotomic_105_dvd_and_coeff :
    cyclotomic 105 ℤ ∣ X ^ 105 - 1 ∧ (∀ i, |(X ^ 105 - 1 : ℤ[X]).coeff i| ≤ 1) ∧
      (cyclotomic 105 ℤ).coeff 7 = -2 := by
  refine ⟨cyclotomic.dvd_X_pow_sub_one 105 ℤ, fun i ↦ ?_,
    coeff_cyclotomic_105_seven⟩
  rw [coeff_sub, coeff_X_pow, coeff_one]
  split_ifs <;> simp

end Polynomial

end POLY
