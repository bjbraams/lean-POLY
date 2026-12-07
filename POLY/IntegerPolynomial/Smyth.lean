/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import POLY.IntegerPolynomial.SmythFactor

/-!
# Smyth's theorem on non-reciprocal polynomials

Let `θ₀ = 1.32471795…` be the real root of `X³ - X - 1` (the smallest Pisot number). Smyth's
theorem (synopsis item 16.7) says that `M(f) ≥ θ₀` for every irreducible non-reciprocal
`f ∈ ℤ[X]` with `f(0) f(1) ≠ 0`, and more generally for every `f ∈ ℤ[X]` with `f(0) ≠ 0` and
`f* ≠ ± f`, where `f*(X) = X^(deg f) f(1/X)` is the reciprocal polynomial (Mathlib's
`Polynomial.reverse`, which agrees with `f*` when `f(0) ≠ 0`). The bound is attained by
`X³ - X - 1`.

The constant `θ₀` enters the statements through its defining equation `θ³ = θ + 1`, which has
exactly one real solution. The Mahler measure is Mathlib's `Polynomial.mahlerMeasure` of the
image in `ℂ[X]`.

## Main results

* `POLY.Polynomial.smyth`: Smyth's theorem for irreducible non-reciprocal polynomials.
* `POLY.Polynomial.smyth_of_reverse_ne`: the general form.
* `POLY.Polynomial.mahlerMeasure_X_pow_three_sub_X_sub_one`: `M(X³ - X - 1) = θ₀`.

## Implementation notes

The proof follows Smyth as presented by Schinzel. If `M(f) < 2` then `f` is monic up to sign
with `f(0) = ±1`, and an irreducible non-reciprocal `f` has no root on the unit circle. The
integer power series `f(0) f / f*` then factors as `F / G` with Blaschke products `F` and `G`
(`POLY.Polynomial.exists_isSchur_factors`), and the coefficient argument
`POLY.PowerSeries.mul_le_one_of_isSchur` gives `M(f)⁻¹ θ₀ ≤ 1`. The general form follows by
factoring into irreducibles.

## References

* P. Borwein, *Computational Excursions in Analysis and Number Theory*, p. 17.
* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Theorem 2.1, p. 14.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Corollary 5, p. 407, with the
  notation `J` on p. 10 and Definition 28, p. 391.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The real root `θ₀` of `X³ - X - 1` lies in `(1.3, 1.4)`. -/
theorem mem_Ioo_of_pow_three_eq {θ : ℝ} (hθ : θ ^ 3 = θ + 1) : 1.3 < θ ∧ θ < 1.4 := by
  have h1 : 1 < θ := by nlinarith [sq_nonneg (θ - 1), sq_nonneg (θ + 1), sq_nonneg θ]
  constructor <;> nlinarith [sq_nonneg (θ - 1.3), sq_nonneg (θ - 1.4)]

/-- Every complex root `r` of `X² + θ₀ X + (θ₀² - 1)` has `‖r‖ ≤ 1`. -/
theorem norm_le_one_of_root_quadratic {θ : ℝ} (hθ : θ ^ 3 = θ + 1) {r : ℂ}
    (hr : r ^ 2 + θ * r + (θ ^ 2 - 1) = 0) : ‖r‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := mem_Ioo_of_pow_three_eq hθ
  have hre := congrArg Complex.re hr
  have him := congrArg Complex.im hr
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.sub_im, Complex.one_im, Complex.zero_im] at hre him
  have hb : r.im ≠ 0 := by
    intro hb
    rw [hb] at hre
    nlinarith [sq_nonneg (r.re + θ / 2)]
  have ha : r.re = -θ / 2 := by
    have : r.im * (2 * r.re + θ) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hb
    linarith
  have hN : ‖r‖ ^ 2 = θ ^ 2 - 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [ha] at hre
    nlinarith
  nlinarith [norm_nonneg r]

/-- The bound of Smyth's theorem is attained: `M(X³ - X - 1) = θ₀`, the real root of
`X³ - X - 1`. (Borwein, p. 17.) -/
theorem mahlerMeasure_X_pow_three_sub_X_sub_one {θ : ℝ} (hθ : θ ^ 3 = θ + 1) :
    ((X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure = θ := by
  obtain ⟨h1, -⟩ := mem_Ioo_of_pow_three_eq hθ
  set q : ℂ[X] := X ^ 2 + C (θ : ℂ) * X + C ((θ : ℂ) ^ 2 - 1) with hq
  have hθC : (C (θ : ℂ)) ^ 3 = C (θ : ℂ) + 1 := by
    rw [← C_pow, ← C_1, ← C_add]
    exact_mod_cast congrArg (fun x : ℝ ↦ C (x : ℂ)) hθ
  have hfac : (X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ) = (X - C (θ : ℂ)) * q := by
    rw [hq, C_sub, C_pow, C_1]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
    linear_combination hθC
  have hqm : q.Monic := by rw [hq]; monicity!
  have hqM : q.mahlerMeasure = 1 := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hqm.leadingCoeff, norm_one, one_mul]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    refine max_eq_left (norm_le_one_of_root_quadratic hθ ?_)
    have := (mem_roots hqm.ne_zero).mp hr
    simpa [hq] using this
  rw [hfac, mahlerMeasure_mul, hqM, mul_one, mahlerMeasure_X_sub_C, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  exact max_eq_right (by linarith)

/-- Reversal does not change the value at `1`. -/
theorem eval_one_reverse (f : ℤ[X]) : f.reverse.eval 1 = f.eval 1 := by
  have := @eval₂_reverse_mul_pow _ _ _ _ (RingHom.id ℤ) 1 invertibleOne f
  simpa using this

/-- An irreducible integer polynomial vanishing at `1` is negative reciprocal. -/
theorem reverse_eq_neg_of_irreducible_of_eval_one {q : ℤ[X]} (hq : Irreducible q)
    (h1 : q.eval 1 = 0) : q.reverse = -q := by
  obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr h1
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp
    ((hq.isUnit_or_isUnit rfl).resolve_left (not_isUnit_X_sub_C _))
  rw [reverse_mul_of_domain, reverse_C, reverse_X_sub_C]
  simp only [map_one, one_mul]
  ring

/-- A monic `P` with `P(0) = ±1`, `P(1) ≠ 0` and `P* ≠ P` satisfies `P* ≠ P(0) P`. -/
theorem reverse_ne_C_mul {P : ℤ[X]} (h0 : P.coeff 0 ^ 2 = 1) (hrec : P.reverse ≠ P)
    (h1 : P.eval 1 ≠ 0) : P.reverse ≠ C (P.coeff 0) * P := by
  intro h
  rcases (mul_self_eq_one_iff (a := P.coeff 0)).mp (by rw [← sq]; exact h0) with h' | h'
  · exact hrec (by rw [h, h', C_1, one_mul])
  · have := congrArg (eval 1) h
    rw [eval_one_reverse, h', eval_mul, eval_C] at this
    exact h1 (by linarith)

/-- A monic irreducible `P ∈ ℤ[X]` with `P(0) = ±1`, `P(1) ≠ 0` and `P* ≠ P` has no complex root
on the unit circle: such a root `α` would also be a root of `P*`, since `ᾱ = α⁻¹`. -/
theorem norm_ne_one_of_mem_roots {P : ℤ[X]} (hm : P.Monic) (hirr : Irreducible P)
    (h0 : P.coeff 0 ^ 2 = 1) (hrec : P.reverse ≠ P) (h1 : P.eval 1 ≠ 0) {α : ℂ}
    (hα : α ∈ (P.map (Int.castRingHom ℂ)).roots) : ‖α‖ ≠ 1 := by
  intro hα1
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα1
  have hroot : eval₂ (Int.castRingHom ℂ) α P = 0 := by
    rw [← eval_map]
    exact (mem_roots (hm.map _).ne_zero).mp hα
  have hconj : eval₂ (Int.castRingHom ℂ) ((starRingEnd ℂ) α) P = 0 := by
    have := congrArg (starRingEnd ℂ) hroot
    rwa [hom_eval₂, RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ))
      (Int.castRingHom ℂ), map_zero] at this
  have hinv : (starRingEnd ℂ) α = α⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hα1]
    simp
  have hc0 : (starRingEnd ℂ) α ≠ 0 := by simpa using hα0
  let : Invertible ((starRingEnd ℂ) α) := invertibleOfNonzero hc0
  have hrev : aeval α P.reverse = 0 := by
    have := (eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) ((starRingEnd ℂ) α) P).mpr hconj
    rwa [invOf_eq_inv, hinv, inv_inv, ← algebraMap_int_eq, ← aeval_def] at this
  have hint : IsIntegral ℤ α := ⟨P, hm, hroot⟩
  have hdvd : P ∣ P.reverse := by
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint (p := P)
      (by rwa [aeval_def, algebraMap_int_eq])
    have hu : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left (minpoly.not_isUnit ℤ α)
    have hPm : P ∣ minpoly ℤ α := ⟨↑hu.unit⁻¹, by rw [hq, mul_assoc, IsUnit.mul_val_inv,
      mul_one]⟩
    exact hPm.trans (minpoly.isIntegrallyClosed_dvd hint hrev)
  obtain ⟨h, hh⟩ := hdvd
  have hP0 : P ≠ 0 := hm.ne_zero
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero, reverse_eq_zero] at hh
    exact hP0 hh
  have hdeg : h.natDegree = 0 := by
    have := reverse_natDegree_le P
    rw [hh, natDegree_mul hP0 hh0] at this
    omega
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hh
  simp only [coeff_zero_reverse, hm.leadingCoeff, mul_coeff_zero] at hc
  have hh' : h = C (P.coeff 0) := by
    rw [eq_C_of_natDegree_eq_zero hdeg]
    congr 1
    linear_combination (-P.coeff 0) * hc - h.coeff 0 * h0
  exact reverse_ne_C_mul h0 hrec h1 (by rw [hh, hh', mul_comm])

/-- The power series `P(0) P / P*` differs from `1` when `P* ≠ P(0) P`. -/
theorem smythRatio_ne_one {P : ℤ[X]} (hm : P.Monic) (h : P.reverse ≠ C (P.coeff 0) * P) :
    smythRatio P ≠ 1 := by
  intro h1
  have := smythRatio_mul_reverse hm
  rw [h1, one_mul, ← Polynomial.coe_C, ← Polynomial.coe_mul, Polynomial.coe_inj] at this
  exact h this

/-- Smyth's theorem for monic polynomials with `P(0) = ±1`. -/
theorem smyth_of_monic {θ : ℝ} (hθ : θ ^ 3 = θ + 1) {P : ℤ[X]} (hm : P.Monic)
    (hirr : Irreducible P) (hrec : P.reverse ≠ P) (h0 : P.coeff 0 ^ 2 = 1) (h1 : P.eval 1 ≠ 0) :
    θ ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨f, g, hf, hg, hf0, hg0, hfg⟩ := exists_isSchur_factors hm h0
    fun α hα ↦ norm_ne_one_of_mem_roots hm hirr h0 hrec h1 hα
  have hMpos : 0 < (P.map (Int.castRingHom ℂ)).mahlerMeasure :=
    mahlerMeasure_pos_of_ne_zero (hm.map _).ne_zero
  have hcore := POLY.PowerSeries.mul_le_one_of_isSchur hθ hf.re hg.re
    (by rw [POLY.PowerSeries.coeff_re, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0,
      Complex.ofReal_re])
    (by rw [POLY.PowerSeries.coeff_re, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0,
      Complex.ofReal_re])
    (inv_pos.mpr hMpos) (coeff_zero_smythRatio hm h0)
    (smythRatio_ne_one hm (reverse_ne_C_mul h0 hrec h1))
    (by rw [hfg, POLY.PowerSeries.re_map_int_mul])
  rwa [inv_mul_le_iff₀ hMpos, mul_one] at hcore

/-- `M(-f) = M(f)`. -/
theorem mahlerMeasure_map_neg (f : ℤ[X]) :
    ((-f).map (Int.castRingHom ℂ)).mahlerMeasure = (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [Polynomial.map_neg, ← neg_one_mul, ← C_1, ← C_neg, mahlerMeasure_mul, mahlerMeasure_const]
  simp

/-- **Smyth's theorem.** Let `θ₀` be the real root of `X³ - X - 1`. If `f ∈ ℤ[X]` is
irreducible, not reciprocal (`f* ≠ f`), and `f(0) f(1) ≠ 0`, then `M(f) ≥ θ₀`.
(Borwein, p. 17; Brunault–Zudilin, Theorem 2.1, p. 14.) -/
theorem smyth {θ : ℝ} (hθ : θ ^ 3 = θ + 1) {f : ℤ[X]} (hirr : Irreducible f)
    (hrec : f.reverse ≠ f) (h01 : f.eval 0 * f.eval 1 ≠ 0) :
    θ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨-, hθ2⟩ := mem_Ioo_of_pow_three_eq hθ
  have hf0 : f.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact left_ne_zero_of_mul h01
  have hf1 : f.eval 1 ≠ 0 := right_ne_zero_of_mul h01
  rcases le_or_gt 2 (f.map (Int.castRingHom ℂ)).mahlerMeasure with hM2 | hM2
  · linarith
  -- a leading or constant coefficient of absolute value at least `2` would force `M ≥ 2`
  have hlead : |f.leadingCoeff| = 1 := by
    by_contra h
    have h2 : (2 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by
      have : 2 ≤ |f.leadingCoeff| := by
        have := abs_pos.mpr (leadingCoeff_ne_zero.mpr hirr.ne_zero)
        omega
      exact_mod_cast this
    have := (f.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast,
      Complex.norm_intCast] at this
    linarith
  have hcoeff0 : f.coeff 0 ^ 2 = 1 := by
    by_contra h
    have h2 : (2 : ℝ) ≤ |(f.coeff 0 : ℝ)| := by
      have : 2 ≤ |f.coeff 0| := by
        have := abs_pos.mpr hf0
        have : |f.coeff 0| ≠ 1 := fun h' ↦ h (by rw [← sq_abs, h', one_pow])
        omega
      exact_mod_cast this
    have := norm_coeff_le_choose_mul_mahlerMeasure 0 (f.map (Int.castRingHom ℂ))
    rw [coeff_map, eq_intCast, Complex.norm_intCast, Nat.choose_zero_right, Nat.cast_one,
      one_mul] at this
    linarith
  rcases abs_eq (zero_le_one' ℤ) |>.mp hlead with hl | hl
  · exact smyth_of_monic hθ hl hirr hrec hcoeff0 hf1
  · have hm : (-f).Monic := by rw [Monic, leadingCoeff_neg, hl, neg_neg]
    rw [← mahlerMeasure_map_neg]
    refine smyth_of_monic hθ hm (Associated.irreducible ⟨-1, mul_neg_one f⟩ hirr)
      (by rw [reverse_neg]; exact fun h ↦ hrec (neg_inj.mp h)) (by simpa using hcoeff0)
      (by simpa using hf1)

/-- **Smyth's theorem, general form.** Let `θ₀` be the real root of `X³ - X - 1`. If
`f ∈ ℤ[X]` has `f(0) ≠ 0` and `f* ≠ ± f`, then `M(f) ≥ θ₀`. (Schinzel, Corollary 5, p. 407.)
Factor `f` into irreducibles: if every factor `q` had `q* = ± q` then so would `f`, so some
irreducible factor `q` is not reciprocal; it has `q(1) ≠ 0` (otherwise `q = ±(X - 1)`), so
`M(f) ≥ M(q) ≥ θ₀`. -/
theorem smyth_of_reverse_ne {θ : ℝ} (hθ : θ ^ 3 = θ + 1) {f : ℤ[X]} (h0 : f.coeff 0 ≠ 0)
    (hrec : f.reverse ≠ f) (hrec' : f.reverse ≠ -f) :
    θ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at h0
  | unit u hu =>
    obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact absurd (reverse_C r) hrec
  | mul a i ha hi ih =>
    rw [mul_coeff_zero] at h0
    have ha0 : a.coeff 0 ≠ 0 := right_ne_zero_of_mul h0
    have hi0 : i.coeff 0 ≠ 0 := left_ne_zero_of_mul h0
    rw [Polynomial.map_mul, mahlerMeasure_mul]
    by_cases hra : a.reverse = a ∨ a.reverse = -a
    · have hri : i.reverse ≠ i ∧ i.reverse ≠ -i := by
        constructor <;> intro hri <;> rcases hra with hra | hra <;>
          simp [reverse_mul_of_domain, hri, hra] at hrec hrec'
      have h1 : i.eval 1 ≠ 0 := fun h ↦ hri.2 (reverse_eq_neg_of_irreducible_of_eval_one hi h)
      have := smyth hθ hi hri.1 (mul_ne_zero (by rwa [← coeff_zero_eq_eval_zero]) h1)
      nlinarith [mul_le_mul_of_nonneg_left (one_le_mahlerMeasure_of_ne_zero ha)
        (mahlerMeasure_nonneg (i.map (Int.castRingHom ℂ)))]
    · push Not at hra
      have := ih ha0 hra.1 hra.2
      nlinarith [mul_le_mul_of_nonneg_right (one_le_mahlerMeasure_of_ne_zero hi.ne_zero)
        (mahlerMeasure_nonneg (a.map (Int.castRingHom ℂ)))]

end Polynomial

end POLY
