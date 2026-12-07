/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Kronecker's theorem: polynomials of Mahler measure one

This file states the polynomial forms of Kronecker's theorem (synopsis item 16.5):

* a monic `f ∈ ℤ[X]` with `f(0) ≠ 0` all of whose complex roots have absolute value at most `1`
  is a product of cyclotomic polynomials;
* a nonzero `f ∈ ℤ[X]` has Mahler measure `M(f) = 1` if and only if `f = ± Xᵏ g` with `k ∈ ℕ`
  and `g` a product of cyclotomic polynomials;
* an algebraic integer `β` whose conjugates are all real and lie in `[-2, 2]` is `2 cos(rπ)` for
  some `r ∈ ℚ`.

The Mahler measure is Mathlib's `Polynomial.mahlerMeasure` of the image in `ℂ[X]`; the
conjugates of `β ∈ ℂ` are the complex roots of its minimal polynomial over `ℤ`. Mathlib proves
the first statement of the synopsis for algebraic integers of number fields
(`NumberField.Embeddings.pow_eq_one_of_norm_le_one`), and that an integer polynomial with
`M = 1` is divisible by a cyclotomic polynomial
(`Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one`).

## Main results

* `POLY.Polynomial.exists_eq_prod_cyclotomic_of_norm_le_one`: the cyclotomic factorization.
* `POLY.Polynomial.mahlerMeasure_eq_one_iff`: the polynomials of Mahler measure `1`.
* `POLY.Polynomial.exists_eq_two_mul_cos_of_minpoly`: totally real algebraic integers in
  `[-2, 2]`.

## References

* V. V. Prasolov, *Polynomials*, Theorem 4.5.4, p. 175.
* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Proposition 1.1, p. 2, and
  p. 8.
* P. Borwein, *Computational Excursions in Analysis and Number Theory*, p. 15 and p. 43.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The Mahler measure of the image in `ℂ[X]` of a cyclotomic polynomial over `ℤ` is `1`. -/
theorem mahlerMeasure_map_cyclotomic (n : ℕ) :
    ((cyclotomic n ℤ).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
  simpa [algebraMap_int_eq] using cyclotomic_mahlerMeasure_eq_one (R := ℤ) n

/-- The Mahler measure of the image in `ℂ[X]` of a product of cyclotomic polynomials over `ℤ`
is `1`. -/
theorem mahlerMeasure_map_prod_cyclotomic (s : Multiset ℕ) :
    ((s.map fun n ↦ cyclotomic n ℤ).prod.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, mahlerMeasure_mul,
      mahlerMeasure_map_cyclotomic, ih, one_mul]

/-- An integer polynomial `f` with `f(0) ≠ 0` and Mahler measure `1` is `± ∏ Φₙ`. -/
theorem exists_eq_C_mul_prod_cyclotomic_of_mahlerMeasure_eq_one {f : ℤ[X]}
    (h0 : f.coeff 0 ≠ 0) (hM : (f.map (Int.castRingHom ℂ)).mahlerMeasure = 1) :
    ∃ (ε : ℤ) (s : Multiset ℕ), (ε = 1 ∨ ε = -1) ∧ (∀ n ∈ s, 0 < n) ∧
      f = C ε * (s.map fun n ↦ cyclotomic n ℤ).prod := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
  rcases eq_or_ne d 0 with rfl | hd0
  · refine ⟨f.coeff 0, 0, ?_, by simp, by
      rw [Multiset.map_zero, Multiset.prod_zero, mul_one]
      exact eq_C_of_natDegree_eq_zero hd⟩
    have := abs_leadingCoeff_eq_one_of_mahlerMeasure_eq_one hM
    rw [leadingCoeff, hd] at this
    exact abs_eq (zero_le_one) |>.mp this
  have hX : ¬ X ∣ f := by rwa [X_dvd_iff]
  have hdeg : f.degree ≠ 0 := by
    rw [degree_eq_natDegree (fun h ↦ h0 (by simp [h])), hd]
    exact_mod_cast hd0
  obtain ⟨n, hn, g, rfl⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one hM hX hdeg
  have hg0 : g.coeff 0 ≠ 0 := fun h ↦ h0 (by simp [mul_coeff_zero, h])
  have hgM : (g.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rwa [Polynomial.map_mul, mahlerMeasure_mul, mahlerMeasure_map_cyclotomic, one_mul] at hM
  have hgd : g.natDegree < d := by
    have hg : g ≠ 0 := fun h ↦ hg0 (by simp [h])
    rw [← hd, natDegree_mul (cyclotomic_ne_zero n ℤ) hg, natDegree_cyclotomic]
    have := Nat.totient_pos.mpr hn
    omega
  obtain ⟨ε, s, hε, hs, hgs⟩ := ih _ hgd hg0 hgM rfl
  refine ⟨ε, n ::ₘ s, hε, ?_, ?_⟩
  · intro m hm
    rcases Multiset.mem_cons.mp hm with rfl | hm
    exacts [hn, hs m hm]
  · rw [hgs, Multiset.map_cons, Multiset.prod_cons]
    ring


/-- The Mahler measure of `Xᵏ` is `1`. -/
theorem mahlerMeasure_X_pow (k : ℕ) : ((X : ℂ[X]) ^ k).mahlerMeasure = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mahlerMeasure_mul, ih, one_mul, ← sub_zero X, ← C_0, mahlerMeasure_X_sub_C]
    simp

/-- **Kronecker's theorem, polynomial form.** A monic `f ∈ ℤ[X]` with `f(0) ≠ 0` all of whose
complex roots have absolute value at most `1` is a product of cyclotomic polynomials `Φₙ`,
`n ≥ 1`. (Prasolov, Theorem 4.5.4, p. 175; Borwein, p. 43.) -/
theorem exists_eq_prod_cyclotomic_of_norm_le_one {f : ℤ[X]} (hf : f.Monic) (h0 : f.coeff 0 ≠ 0)
    (hroots : ∀ z ∈ f.aroots ℂ, ‖z‖ ≤ 1) :
    ∃ s : Multiset ℕ, (∀ n ∈ s, 0 < n) ∧ f = (s.map fun n ↦ cyclotomic n ℤ).prod := by
  have hM : (f.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      leadingCoeff_map_of_injective (RingHom.injective_int _), hf.leadingCoeff, map_one,
      norm_one, one_mul]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact max_eq_left (hroots z (by rwa [aroots, algebraMap_int_eq]))
  obtain ⟨ε, s, -, hs, hfs⟩ := exists_eq_C_mul_prod_cyclotomic_of_mahlerMeasure_eq_one h0 hM
  refine ⟨s, hs, ?_⟩
  have hmon : (s.map fun n ↦ cyclotomic n ℤ).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun n _ ↦ cyclotomic.monic n ℤ
  have hε : ε = 1 := by
    have := congrArg leadingCoeff hfs
    rwa [hf.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one,
      eq_comm] at this
  rw [hfs, hε, C_1, one_mul]

/-- **Integer polynomials of Mahler measure one.** An `f ∈ ℤ[X]` has Mahler measure `1` if and
only if `f = ± Xᵏ ∏ Φₙ` for some `k ∈ ℕ` and some finite family of cyclotomic polynomials
`Φₙ`, `n ≥ 1`. (Brunault–Zudilin, p. 8; Borwein, p. 43.) -/
theorem mahlerMeasure_eq_one_iff {f : ℤ[X]} :
    (f.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ↔
      ∃ (ε : ℤ) (k : ℕ) (s : Multiset ℕ), (ε = 1 ∨ ε = -1) ∧ (∀ n ∈ s, 0 < n) ∧
        f = C ε * X ^ k * (s.map fun n ↦ cyclotomic n ℤ).prod := by
  constructor
  · intro hM
    have hf : f ≠ 0 := by
      rintro rfl
      simp at hM
    obtain ⟨g, hfg, hg⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
    rw [C_0, sub_zero] at hfg hg
    have hgM : (g.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      rwa [hfg, Polynomial.map_mul, mahlerMeasure_mul, Polynomial.map_pow, map_X,
        mahlerMeasure_X_pow, one_mul] at hM
    obtain ⟨ε, s, hε, hs, hgs⟩ :=
      exists_eq_C_mul_prod_cyclotomic_of_mahlerMeasure_eq_one (by rwa [X_dvd_iff] at hg) hgM
    refine ⟨ε, rootMultiplicity 0 f, s, hε, hs, ?_⟩
    conv_lhs => rw [hfg, hgs]
    ring
  · rintro ⟨ε, k, s, hε, -, rfl⟩
    rw [Polynomial.map_mul, Polynomial.map_mul, mahlerMeasure_mul, mahlerMeasure_mul,
      mahlerMeasure_map_prod_cyclotomic, Polynomial.map_pow, map_X, mahlerMeasure_X_pow, map_C,
      mahlerMeasure_const]
    rcases hε with rfl | rfl <;> simp

/-- If `u + u⁻¹` is a real number in `[-2, 2]`, then `‖u‖ ≤ 1`. -/
theorem norm_le_one_of_add_inv {u : ℂ} (him : (u + u⁻¹).im = 0)
    (hre : |(u + u⁻¹).re| ≤ 2) : ‖u‖ ≤ 1 := by
  by_contra! h
  have hN : 1 < Complex.normSq u := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  have hN0 : 0 < Complex.normSq u := by linarith
  simp only [Complex.add_im, Complex.inv_im, Complex.add_re, Complex.inv_re] at him hre
  have hb : u.im = 0 := by
    field_simp at him
    have : u.im * (Complex.normSq u - 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by linarith)
  have hNa : Complex.normSq u = u.re * u.re := by
    rw [Complex.normSq_apply, hb, mul_zero, add_zero]
  rw [hNa] at hN hre
  rw [abs_le] at hre
  have ha0 : u.re ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hN
    linarith
  have key : u.re + u.re / (u.re * u.re) = u.re + 1 / u.re := by field_simp
  rw [key] at hre
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · have : u.re < -1 := by nlinarith
    have h2 : u.re + 1 / u.re < -2 := by
      rw [← sub_neg]
      have : u.re + 1 / u.re - -2 = (u.re + 1) ^ 2 / u.re := by field_simp; ring
      rw [this]
      exact div_neg_of_pos_of_neg (by nlinarith) ha
    linarith [hre.1]
  · have : 1 < u.re := by nlinarith
    have h1 : 1 / u.re > 0 := by positivity
    have h2 : u.re + 1 / u.re > 2 := by
      rw [gt_iff_lt, ← sub_pos]
      have : u.re + 1 / u.re - 2 = (u.re - 1) ^ 2 / u.re := by field_simp; ring
      rw [this]; positivity
    linarith [hre.2]

open IntermediateField in
/-- **Totally real algebraic integers in `[-2, 2]`.** If `β ∈ ℂ` is an algebraic integer whose
conjugates (the complex roots of its minimal polynomial over `ℤ`) are all real and lie in
`[-2, 2]`, then `β = 2 cos(rπ)` for some `r ∈ ℚ`. -/
theorem exists_eq_two_mul_cos_of_minpoly {β : ℂ} (hβ : IsIntegral ℤ β)
    (h : ∀ z ∈ (minpoly ℤ β).aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2) :
    ∃ r : ℚ, β = ((2 * Real.cos (r * Real.pi) : ℝ) : ℂ) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (β ^ 2 - 4)
  set z := (β + s) / 2 with hz
  have hzz : z * ((β - s) / 2) = 1 := by rw [hz]; linear_combination hs / 4
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one hzz
  have hzinv : z⁻¹ = (β - s) / 2 := inv_eq_of_mul_eq_one_right hzz
  have hβz : β = z + z⁻¹ := by rw [hzinv, hz]; ring
  clear_value z
  have hzint : IsIntegral ℤ z := by
    refine isIntegral_trans (A := integralClosure ℤ ℂ) z
      ⟨X ^ 2 - C ⟨β, hβ⟩ * X + 1, by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, eval₂_one]
    have : (algebraMap (integralClosure ℤ ℂ) ℂ) ⟨β, hβ⟩ = β := rfl
    rw [this, hβz, add_mul, inv_mul_cancel₀ hz0]
    ring
  -- `z` is a root of unity, by Kronecker's theorem in the number field `ℚ(z)`.
  have hzn : ∃ n, 0 < n ∧ z ^ n = 1 := by
    let K := ℚ⟮z⟯
    let : NumberField K := {
      to_charZero := ℚ⟮z⟯.charZero,
      to_finiteDimensional := adjoin.finiteDimensional hzint.tower_top }
    let y : K := ⟨z, mem_adjoin_simple_self ℚ z⟩
    suffices ∃ (n : ℕ) (_ : 0 < n), y ^ n = 1 by
      obtain ⟨n, hn₀, hn₁⟩ := this
      exact ⟨n, hn₀, congrArg (algebraMap K ℂ) hn₁⟩
    have hy0 : y ≠ 0 := Subtype.coe_ne_coe.mp hz0
    refine NumberField.Embeddings.pow_eq_one_of_norm_le_one (x := y) K ℂ hy0
      (coe_isIntegral_iff.mp hzint) fun φ ↦ ?_
    have hw : algebraMap K ℂ (y + y⁻¹) = β := by
      rw [hβz, map_add, map_inv₀]
      rfl
    have hroot : φ (y + y⁻¹) ∈ (minpoly ℤ β).aroots ℂ := by
      rw [mem_aroots]
      refine ⟨minpoly.ne_zero hβ, ?_⟩
      have h1 : aeval (y + y⁻¹) (minpoly ℤ β) = 0 := by
        apply FaithfulSMul.algebraMap_injective K ℂ
        rw [← aeval_algebraMap_apply, hw, minpoly.aeval, map_zero]
      have := aeval_algHom_apply φ.toIntAlgHom (y + y⁻¹) (minpoly ℤ β)
      rw [h1, map_zero] at this
      exact this
    rw [map_add, map_inv₀] at hroot
    exact norm_le_one_of_add_inv (h _ hroot).1 (h _ hroot).2
  obtain ⟨n, hn, hzn⟩ := hzn
  have hm : orderOf z ≠ 0 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hzn⟩).orderOf_pos.ne'
  obtain ⟨i, -, -, hi⟩ :=
    (Complex.isPrimitiveRoot_iff z (orderOf z) hm).mp (IsPrimitiveRoot.orderOf z)
  refine ⟨2 * i / orderOf z, ?_⟩
  rw [hβz]
  conv_lhs => rw [← hi, ← Complex.exp_neg]
  push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

end Polynomial

end POLY
