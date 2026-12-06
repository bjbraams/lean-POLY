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

/-- **Mahler measure of a factor**: if `g` divides the nonzero `f` in `ℤ[x]`, then
`M(g) ≤ |lc(g)/lc(f)| ‖f‖₂`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
Theorem 6.32, p. 165. -/
theorem mapMahlerMeasure_le_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f) :
    g.mapMahlerMeasure (Int.castRingHom ℂ) ≤
      |(g.leadingCoeff : ℝ) / f.leadingCoeff| * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) := by
  sorry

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
  sorry

/-- **Length of a factor**: if `g` of degree `m` divides the nonzero `f` in `ℤ[x]`, then
`L(g) = ∑ |b_j| ≤ 2^m ‖f‖₂`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
Corollary 6.33, p. 166. -/
theorem sum_norm_coeff_le_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f) :
    (g.sum fun _ a ↦ ‖a‖) ≤ 2 ^ g.natDegree * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) := by
  sorry

/-- **Factor bound for several factors**: if the product `g₁ ⋯ g_k` divides the nonzero `f` in
`ℤ[x]`, then `L(g₁) ⋯ L(g_k) ≤ 2^{deg g₁ + ⋯ + deg g_k} ‖f‖₂`. See Mignotte, *Mathematics for
Computer Algebra*, §4.4, p. 158, Theorem 4. -/
theorem prod_sum_norm_coeff_le_of_prod_dvd {ι : Type*} {s : Finset ι} {f : ℤ[X]}
    {g : ι → ℤ[X]} (hf : f ≠ 0) (hgf : ∏ i ∈ s, g i ∣ f) :
    ∏ i ∈ s, ((g i).sum fun _ a ↦ ‖a‖) ≤
      2 ^ (∑ i ∈ s, (g i).natDegree) * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) := by
  sorry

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
