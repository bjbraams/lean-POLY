/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.IntegerPolynomial.DobrowolskiReduce
public import POLY.IntegerPolynomial.DobrowolskiAnalytic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Dobrowolski's theorem

There is an absolute constant `c₀ > 0` such that every algebraic number `α` of degree `d ≥ 3` that
is not a root of unity satisfies `log M(α) ≥ c₀ (log log d / log d)³`.

The proof follows Cantor and Straus. Non-integral `α` have `M(α) ≥ 2`. For an algebraic integer,
coincidences `x^q = y^q` between distinct conjugates are removed by passing to a product of
conjugates of smaller degree and no larger Mahler measure
(`POLY.Polynomial.exists_natDegree_lt_of_pow_eq_pow`); bounded degrees are covered by the
constants `μ_d > 1` of `POLY.Polynomial.exists_one_lt_le_mahlerMeasure`; in large degree the
Cantor–Straus inequality (`POLY.Polynomial.cantorStraus_inequality`) and the analytic estimate
`POLY.Polynomial.exists_dobrowolski_analytic` give the bound.

## Main results

* `POLY.Polynomial.exists_le_log_mahlerMeasure_of_natDegree_lt`: a uniform positive lower bound
  for `log M(f)` in bounded degree.
* `POLY.Polynomial.exists_dobrowolski_monic`: Dobrowolski's bound for monic irreducible integer
  polynomials.
* `POLY.Polynomial.dobrowolski`: **Dobrowolski's theorem**.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Theorem 2.5 and its proof,
  pp. 19–22.
* D. C. Cantor, E. G. Straus, *On a conjecture of D. H. Lehmer*, Acta Arith. 42 (1982).
-/

public section

universe u

open Polynomial

namespace POLY

namespace Polynomial

section Rate

/-- For `d ≥ 3`, `1 ≤ log d`. -/
theorem one_le_log_of_three_le {d : ℕ} (hd : 3 ≤ d) : 1 ≤ Real.log d := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hd)

/-- For `d ≥ 3`, `0 ≤ log log d / log d ≤ 1`. -/
theorem log_log_div_log_mem {d : ℕ} (hd : 3 ≤ d) :
    0 ≤ Real.log (Real.log d) / Real.log d ∧ Real.log (Real.log d) / Real.log d ≤ 1 := by
  have h1 := one_le_log_of_three_le hd
  refine ⟨div_nonneg (Real.log_nonneg h1) (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  exact Real.log_le_self (by linarith)

/-- For `d ≥ 3`, `(log log d / log d)³ ≤ 1`. -/
theorem log_log_div_log_pow_le_one {d : ℕ} (hd : 3 ≤ d) :
    (Real.log (Real.log d) / Real.log d) ^ 3 ≤ 1 :=
  pow_le_one₀ (log_log_div_log_mem hd).1 (log_log_div_log_mem hd).2

/-- `d ↦ (log log d / log d)³` is antitone for `d ≥ 27`. -/
theorem log_log_div_log_pow_le {d d' : ℕ} (h27 : 27 ≤ d') (h : d' ≤ d) :
    (Real.log (Real.log d) / Real.log d) ^ 3 ≤ (Real.log (Real.log d') / Real.log d') ^ 3 := by
  have h3 : (3 : ℝ) ≤ Real.log d' := by
    have : Real.log 27 ≤ Real.log d' := Real.log_le_log (by norm_num) (by exact_mod_cast h27)
    have h27' : Real.log 27 = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := one_le_log_of_three_le (d := 3) le_rfl
    push_cast at this
    linarith
  have he : Real.exp 1 ≤ Real.log d' := Real.exp_one_lt_three.le.trans h3
  have hle : Real.log d' ≤ Real.log d :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  refine pow_le_pow_left₀ (log_log_div_log_mem (by omega)).1 ?_ 3
  exact Real.log_div_self_antitoneOn he (he.trans hle) hle

end Rate

/-- In bounded degree, `log M(f)` is bounded below by a positive constant for monic irreducible
`f ∈ ℤ[X]` that are neither `X` nor cyclotomic. (Brunault–Zudilin, Lemma 1.3, p. 5.) -/
theorem exists_le_log_mahlerMeasure_of_natDegree_lt (D : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f ≠ X →
      (∀ n : ℕ, f ≠ cyclotomic n ℤ) → f.natDegree < D →
        ε ≤ Real.log (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  induction D with
  | zero => exact ⟨1, one_pos, fun f _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ D ih =>
    obtain ⟨ε, hε, hD⟩ := ih
    rcases Nat.eq_zero_or_pos D with rfl | hD0
    · refine ⟨ε, hε, fun f hm hirr _ _ h ↦ absurd hirr fun hirr ↦ hirr.not_isUnit ?_⟩
      rw [hm.natDegree_eq_zero.mp (by omega)]
      exact isUnit_one
    obtain ⟨μ, hμ, hμD⟩ := exists_one_lt_le_mahlerMeasure (d := D) hD0
    refine ⟨min ε (Real.log μ), lt_min hε (Real.log_pos hμ), fun f hm hirr hX hcyc h ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact (min_le_left _ _).trans (hD f hm hirr hX hcyc h)
    · exact (min_le_right _ _).trans
        (Real.log_le_log (by linarith) (hμD f hm hirr h hX hcyc))

/-- **Dobrowolski's bound for integer polynomials.** There are `c > 0` and `D ≥ 27` such that
`log M(f) ≥ c` if `deg f < D`, and `log M(f) ≥ c (log log d / log d)³` if `d = deg f ≥ D`, for
every monic irreducible `f ∈ ℤ[X]` that is neither `X` nor cyclotomic. -/
theorem exists_dobrowolski_monic :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, 27 ≤ D ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f ≠ X →
      (∀ n : ℕ, f ≠ cyclotomic n ℤ) →
        c * (if f.natDegree < D then 1 else
          (Real.log (Real.log f.natDegree) / Real.log f.natDegree) ^ 3) ≤
            Real.log (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨cB, hcB, DB, hDB⟩ := exists_dobrowolski_analytic
  set D := max DB 27
  obtain ⟨ε, hε, hsmall⟩ := exists_le_log_mahlerMeasure_of_natDegree_lt D
  set G : ℕ → ℝ := fun d ↦ if d < D then 1 else (Real.log (Real.log d) / Real.log d) ^ 3
  have hG : ∀ {d d' : ℕ}, d' ≤ d → G d ≤ G d' := fun {d d'} h ↦ by
    simp only [G]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact log_log_div_log_pow_le_one (by omega)
    · exact log_log_div_log_pow_le (by omega) h
  set c := min cB ε
  refine ⟨c, lt_min hcB hε, D, le_max_right _ _, fun f ↦ ?_⟩
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  intro hm hirr hX hcyc
  have hM1 : 1 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
    one_le_mahlerMeasure_of_ne_zero hirr.ne_zero
  by_cases hcol : ∃ x ∈ (f.map (Int.castRingHom ℂ)).roots, ∃ y ∈ (f.map (Int.castRingHom ℂ)).roots,
      x ≠ y ∧ ∃ q : ℕ, 0 < q ∧ x ^ q = y ^ q
  · obtain ⟨x, hx, y, hy, hxy, q, hq, h⟩ := hcol
    obtain ⟨f', hm', hirr', hX', hcyc', hdeg, hM⟩ :=
      exists_natDegree_lt_of_pow_eq_pow hm hirr hX hcyc hx hy hxy hq h
    have h' := ih f'.natDegree (hn ▸ hdeg) f' rfl hm' hirr' hX' hcyc'
    have hM1' : 1 ≤ (f'.map (Int.castRingHom ℂ)).mahlerMeasure :=
      one_le_mahlerMeasure_of_ne_zero hirr'.ne_zero
    calc c * G n ≤ c * G f'.natDegree :=
          mul_le_mul_of_nonneg_left (hG (hn ▸ hdeg.le)) (lt_min hcB hε).le
      _ ≤ _ := h'
      _ ≤ _ := Real.log_le_log (by linarith) hM
  · have hinj : ∀ x ∈ (f.map (Int.castRingHom ℂ)).roots,
        ∀ y ∈ (f.map (Int.castRingHom ℂ)).roots, ∀ n : ℕ, 0 < n → x ^ n = y ^ n → x = y :=
      fun x hx y hy q hq h ↦ by_contra fun hxy ↦ hcol ⟨x, hx, y, hy, hxy, q, hq, h⟩
    by_cases hnD : n < D
    · simp only [hnD, ↓reduceIte, mul_one]
      exact (min_le_right _ _).trans (hsmall f hm hirr hX hcyc (hn ▸ hnD))
    · simp only [hnD, ↓reduceIte]
      have hB := hDB n (by omega) _ (Real.log_nonneg hM1) fun k hk Q hQ ↦
        hn ▸ cantorStraus_inequality hm hirr hX hcyc hinj hk hQ
      refine le_trans ?_ hB
      exact mul_le_mul_of_nonneg_right (min_le_left _ _)
        (pow_nonneg (log_log_div_log_mem (by omega)).1 3)

/-- An algebraic integer that is not a root of unity has minimal polynomial over `ℤ` different
from every cyclotomic polynomial. -/
theorem minpoly_int_ne_cyclotomic {F : Type*} [Field F] {α : F}
    (hroot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) (n : ℕ) : minpoly ℤ α ≠ cyclotomic n ℤ := by
  intro hn
  have h := minpoly.aeval ℤ α
  rw [hn] at h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp at h
  obtain ⟨T, hT⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
  have h1 : aeval α (X ^ n - 1 : ℤ[X]) = 0 := by rw [hT, map_mul, h, zero_mul]
  rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h1
  exact hroot n hpos h1

/-- An algebraic number that is not an algebraic integer has Mahler measure at least `2`: the
leading coefficient of its primitive minimal polynomial is at least `2`. -/
theorem two_le_mahlerMeasure_of_not_isIntegral {F : Type*} [Field F] [CharZero F] {α : F}
    (halg : IsAlgebraic ℚ α) (hint : ¬IsIntegral ℤ α) : 2 ≤ TauCeti.mahlerMeasure α := by
  have hpos := TauCeti.leadingCoeff_primitiveMinpoly_pos α
  have hlc : 2 ≤ (TauCeti.primitiveMinpoly α).leadingCoeff := by
    by_contra hlt
    have h1 : (TauCeti.primitiveMinpoly α).Monic := by
      rw [Monic]
      omega
    exact hint ⟨_, h1, by rw [← aeval_def]; exact TauCeti.aeval_primitiveMinpoly halg⟩
  exact (by exact_mod_cast hlc : (2 : ℝ) ≤ _).trans (TauCeti.leadingCoeff_le_mahlerMeasure α)

/-- **Dobrowolski's theorem.** There is an absolute constant `c₀ > 0` such that every algebraic
number `α` (in a field of characteristic `0`) of degree `d ≥ 3` over `ℚ` that is not a root of
unity satisfies `log M(α) ≥ c₀ (log log d / log d)³`. (Brunault–Zudilin, Theorem 2.5,
p. 19.) -/
theorem dobrowolski :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (F : Type u) [Field F] [CharZero F] (α : F), IsAlgebraic ℚ α →
      3 ≤ (minpoly ℚ α).natDegree → (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
        c₀ * (Real.log (Real.log (minpoly ℚ α).natDegree) /
            Real.log (minpoly ℚ α).natDegree) ^ 3 ≤
          Real.log (TauCeti.mahlerMeasure α) := by
  obtain ⟨c, hc, D, hD27, hmain⟩ := exists_dobrowolski_monic
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨min c (Real.log 2), lt_min hc hlog2, fun F _ _ α halg hd hroot ↦ ?_⟩
  have hF1 := log_log_div_log_pow_le_one hd
  have hF0 := pow_nonneg (log_log_div_log_mem hd).1 3
  by_cases hint : IsIntegral ℤ α
  · have hdf : (minpoly ℤ α).natDegree = (minpoly ℚ α).natDegree := by
      rw [← TauCeti.natDegree_primitiveMinpoly, TauCeti.primitiveMinpoly_eq_minpoly_int hint]
    have hM : TauCeti.mahlerMeasure α = ((minpoly ℤ α).map (Int.castRingHom ℂ)).mahlerMeasure := by
      rw [TauCeti.mahlerMeasure_def, TauCeti.primitiveMinpoly_eq_minpoly_int hint]
    have hX : minpoly ℤ α ≠ X := fun h ↦ by
      rw [h, natDegree_X] at hdf
      omega
    have key := hmain _ (minpoly.monic hint) (minpoly.irreducible hint) hX
      (minpoly_int_ne_cyclotomic hroot)
    rw [hdf, ← hM] at key
    split_ifs at key
    · exact (mul_le_mul (min_le_left _ _) hF1 hF0 hc.le).trans (by linarith)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hF0).trans key
  · calc min c (Real.log 2) * _ ≤ Real.log 2 * 1 := mul_le_mul (min_le_right _ _) hF1 hF0 hlog2.le
      _ ≤ _ := by
        rw [mul_one]
        exact Real.log_le_log two_pos (two_le_mahlerMeasure_of_not_isIntegral halg hint)

end Polynomial

end POLY
