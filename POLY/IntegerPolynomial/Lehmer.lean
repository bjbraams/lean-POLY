/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.MahlerMeasure
public import TauCeti.NumberTheory.Height.MahlerMeasure
public import POLY.IntegerPolynomial.ListRemainder
public import Mathlib.Data.ZMod.Basic

/-!
# Lehmer's problem

This file proves the results of synopsis item 16.6 on small Mahler measures other than
Dobrowolski's bound:

* for each `d ≥ 1` there is `μ_d > 1` with `M(f) ≥ μ_d` for every irreducible monic
  `f ∈ ℤ[X]` of degree `d` that is neither cyclotomic nor `X`;
* Lehmer's polynomial `X¹⁰ + X⁹ - X⁷ - X⁶ - X⁵ - X⁴ - X³ + X + 1` is irreducible and
  reciprocal, with Mahler measure `1.17628081…`.

**Dobrowolski's theorem**, `log M(α) ≥ c₀ (log log d / log d)³` for algebraic `α` of degree
`d ≥ 3` that is not a root of unity, is `POLY.Polynomial.dobrowolski` in
`POLY.IntegerPolynomial.Dobrowolski`.

Lehmer's question, whether `M(f) ≥ c` for an absolute constant `c > 1` and all `f ∈ ℤ[X]` with
`M(f) > 1`, is open and is not stated. The Mahler measure of a polynomial is Mathlib's
`Polynomial.mahlerMeasure` of its image in `ℂ[X]`, and that of an algebraic number is TauCeti's
`TauCeti.mahlerMeasure`, the measure of its primitive integral minimal polynomial.

## Main definitions

* `POLY.Polynomial.lehmerPolynomial`: Lehmer's polynomial.

## Main results

* `POLY.Polynomial.exists_one_lt_le_mahlerMeasure`: the constants `μ_d`.
* `POLY.Polynomial.irreducible_lehmerPolynomial`, `POLY.Polynomial.reverse_lehmerPolynomial`,
  `POLY.Polynomial.mahlerMeasure_lehmerPolynomial_mem`: Lehmer's polynomial.

## Implementation notes

Irreducibility of Lehmer's polynomial is proved by reduction modulo `2` (no monic divisor of
degree `1` to `4`) and modulo `3` (no monic divisor of degree `5`); both finite checks are done by
`decide` on the certified remainders of `POLY.IntegerPolynomial.ListRemainder`.

For the Mahler measure, `L(x) = x⁵ T(x + x⁻¹)` with `T = X⁵ + X⁴ - 5X³ - 5X² + 4X + 3`. Sign
changes locate four roots of `T` in `(-2, 2)` and one root `y₅` with
`a + a⁻¹ < y₅ < b + b⁻¹` for `a = 1.17628081`, `b = 1.17628082`. Hence `L = ∏ (X² - yᵢ X + 1)`,
the first four factors have Mahler measure `1`, and the last has Mahler measure its root
`l ∈ (a, b)`.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Lemma 1.3 and Lehmer's
  polynomial, p. 5.
* P. Borwein, *Computational Excursions in Analysis and Number Theory*, pp. 16–17.
* M. Mignotte, D. Ştefănescu, *Polynomials: An Algorithmic Approach*, Exercise 106, p. 90.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- An irreducible monic `f ∈ ℤ[X]` that is neither `X` nor cyclotomic has Mahler measure
greater than `1`. -/
theorem one_lt_mahlerMeasure_of_irreducible {f : ℤ[X]} (hm : f.Monic) (hirr : Irreducible f)
    (hX : f ≠ X) (hcyc : ∀ n : ℕ, f ≠ cyclotomic n ℤ) :
    1 < (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  refine lt_of_le_of_ne (one_le_mahlerMeasure_of_ne_zero hirr.ne_zero) fun hM ↦ ?_
  have hXd : ¬ X ∣ f := by
    rintro ⟨g, rfl⟩
    have hg : IsUnit g := (hirr.isUnit_or_isUnit rfl).resolve_left not_isUnit_X
    have hg1 : g = 1 := by
      have : g.Monic := monic_X.of_mul_monic_left hm
      exact this.eq_one_of_isUnit hg
    exact hX (by rw [hg1, mul_one])
  have hdeg : f.degree ≠ 0 := fun h ↦ hirr.not_isUnit
    (by rw [eq_one_of_monic_natDegree_zero hm (natDegree_eq_of_degree_eq_some h)]
        exact isUnit_one)
  obtain ⟨n, hn, g, rfl⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one hM.symm hXd hdeg
  have hg : IsUnit g := (hirr.isUnit_or_isUnit rfl).resolve_left
    (not_isUnit_of_degree_pos _ (degree_cyclotomic_pos n ℤ hn))
  have hg1 : g = 1 :=
    ((cyclotomic.monic n ℤ).of_mul_monic_left hm).eq_one_of_isUnit hg
  exact hcyc n (by rw [hg1, mul_one])

/-- For each `d ≥ 1` there is `μ_d > 1` such that `M(f) ≥ μ_d` for every irreducible monic
`f ∈ ℤ[X]` of degree `d` that is not a cyclotomic polynomial and is not `X`.
(Brunault–Zudilin, Lemma 1.3, p. 5.) -/
theorem exists_one_lt_le_mahlerMeasure {d : ℕ} (_hd : 1 ≤ d) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f.natDegree = d → f ≠ X →
      (∀ n : ℕ, f ≠ cyclotomic n ℤ) → μ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  set M : ℤ[X] → ℝ := fun p ↦ (p.map (Int.castRingHom ℂ)).mahlerMeasure with hM
  set T := {p : ℤ[X] | p.natDegree ≤ d ∧ M p ≤ ((2 : NNReal) : ℝ)} ∩ {p | 1 < M p} with hT
  have hTf : T.Finite := (finite_mahlerMeasure_le d 2).subset Set.inter_subset_left
  set A : Finset ℝ := insert 2 (hTf.image M).toFinset with hA
  refine ⟨A.min' (Finset.insert_nonempty _ _), ?_, fun f hm hirr hdeg hX hcyc ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · norm_num
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := (Set.Finite.mem_toFinset _).mp hy
      exact hp
  have h1 : 1 < M f := one_lt_mahlerMeasure_of_irreducible hm hirr hX hcyc
  by_cases h2 : M f ≤ 2
  · refine Finset.min'_le _ _ (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr ?_))
    exact ⟨f, ⟨⟨hdeg.le, by simpa using h2⟩, h1⟩, rfl⟩
  · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (le_of_not_ge h2)

/-- **Lehmer's polynomial** `X¹⁰ + X⁹ - X⁷ - X⁶ - X⁵ - X⁴ - X³ + X + 1`. -/
noncomputable def lehmerPolynomial : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- Unfolding `lehmerPolynomial`. -/
theorem lehmerPolynomial_def :
    lehmerPolynomial = X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  rw [lehmerPolynomial]

/-- Lehmer's polynomial has degree `10`. -/
theorem natDegree_lehmerPolynomial : lehmerPolynomial.natDegree = 10 := by
  unfold lehmerPolynomial
  compute_degree!

/-- Lehmer's polynomial is monic. -/
theorem monic_lehmerPolynomial : lehmerPolynomial.Monic := by
  unfold lehmerPolynomial
  monicity!

/-- The coefficient list of Lehmer's polynomial, constant term first. -/
@[expose] def lehmerCoeffs (R : Type*) [CommRing R] : List R :=
  [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]

/-- The image of Lehmer's polynomial in `R[X]` is `ofList (lehmerCoeffs R)`. -/
theorem map_lehmerPolynomial_eq_ofList (R : Type*) [CommRing R] :
    lehmerPolynomial.map (Int.castRingHom R) = ofList (lehmerCoeffs R) := by
  simp only [lehmerPolynomial, lehmerCoeffs, ofList_cons, ofList_nil, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, C_0, C_1, C_neg]
  ring

/-- Modulo `2`, Lehmer's polynomial has no monic divisor of degree `1`, `2`, `3` or `4`. -/
theorem lehmerCoeffs_two_check :
    (∀ a : ZMod 2, (remList [a] (lehmerCoeffs _)).any (· ≠ 0)) ∧
    (∀ a b : ZMod 2, (remList [a, b] (lehmerCoeffs _)).any (· ≠ 0)) ∧
    (∀ a b c : ZMod 2, (remList [a, b, c] (lehmerCoeffs _)).any (· ≠ 0)) ∧
    (∀ a b c d : ZMod 2, (remList [a, b, c, d] (lehmerCoeffs _)).any (· ≠ 0)) := by
  decide

/-- Modulo `3`, Lehmer's polynomial has no monic divisor of degree `5`. -/
theorem lehmerCoeffs_three_check :
    ∀ a b c d e : ZMod 3, (remList [a, b, c, d, e] (lehmerCoeffs _)).any (· ≠ 0) := by
  decide

/-- If a monic `q ∈ ℤ[X]` of positive degree divides Lehmer's polynomial `L`, then for every
prime `p` the computed remainder of `L mod p` modulo `q mod p` vanishes. -/
theorem remList_lehmerCoeffs_eq_zero (p : ℕ) [Fact p.Prime] {q : ℤ[X]} (hq : q.Monic)
    (hq0 : 0 < q.natDegree) (hdvd : q ∣ lehmerPolynomial) :
    ∀ x ∈ remList ((List.range q.natDegree).map (q.map (Int.castRingHom (ZMod p))).coeff)
      (lehmerCoeffs (ZMod p)), x = 0 := by
  set qp := q.map (Int.castRingHom (ZMod p))
  have hqp : qp.Monic := hq.map _
  have hdeg : qp.natDegree = q.natDegree := hq.natDegree_map _
  have hc : (List.range q.natDegree).map qp.coeff ≠ [] := by
    rw [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    exact hq0.ne'
  refine remList_eq_zero_of_dvd _ hc ?_
  rw [List.length_map, List.length_range, ← hdeg, ← eq_X_pow_add_ofList hqp,
    ← map_lehmerPolynomial_eq_ofList]
  exact Polynomial.map_dvd _ hdvd

/-- Lehmer's polynomial is irreducible in `ℤ[X]`. (Brunault–Zudilin, p. 5.) Modulo `2` it has
no monic divisor of degree `1` to `4`, and modulo `3` none of degree `5`. -/
theorem irreducible_lehmerPolynomial : Irreducible lehmerPolynomial := by
  have hne : lehmerPolynomial ≠ 1 := fun h ↦ by
    have := natDegree_lehmerPolynomial
    rw [h, natDegree_one] at this
    exact absurd this (by norm_num)
  rw [monic_lehmerPolynomial.irreducible_iff_lt_natDegree_lt hne, natDegree_lehmerPolynomial]
  intro q hq hdeg hdvd
  have hk := Finset.mem_Ioc.mp hdeg
  have h2 := remList_lehmerCoeffs_eq_zero 2 hq hk.1 hdvd
  have h3 := remList_lehmerCoeffs_eq_zero 3 hq hk.1 hdvd
  obtain ⟨c1, c2, c3, c4⟩ := lehmerCoeffs_two_check
  have key : ∀ (p : ℕ) (l : List (ZMod p)), l.any (· ≠ 0) → (∀ x ∈ l, x = 0) → False :=
    fun p l h1 h2 ↦ by
      obtain ⟨x, hx, hx0⟩ := List.any_eq_true.mp h1
      exact (of_decide_eq_true hx0) (h2 x hx)
  generalize (q.map (Int.castRingHom (ZMod 2))).coeff = f2 at h2
  generalize (q.map (Int.castRingHom (ZMod 3))).coeff = f3 at h3
  generalize q.natDegree = n at h2 h3 hk
  obtain ⟨hn0, hn5⟩ := hk
  interval_cases n
  · exact key 2 _ (c1 (f2 0)) h2
  · exact key 2 _ (c2 (f2 0) (f2 1)) h2
  · exact key 2 _ (c3 (f2 0) (f2 1) (f2 2)) h2
  · exact key 2 _ (c4 (f2 0) (f2 1) (f2 2) (f2 3)) h2
  · exact key 3 _ (lehmerCoeffs_three_check (f3 0) (f3 1) (f3 2) (f3 3) (f3 4)) h3

/-- Lehmer's polynomial is reciprocal: `X¹⁰ L(1/X) = L(X)`. (Brunault–Zudilin, p. 5.) -/
theorem reverse_lehmerPolynomial : lehmerPolynomial.reverse = lehmerPolynomial := by
  ext n
  rw [coeff_reverse, natDegree_lehmerPolynomial]
  rcases le_or_gt n 10 with hn | hn
  · rw [revAt_le hn]
    interval_cases n <;> simp [lehmerPolynomial, coeff_X, coeff_one, coeff_X_pow]
  · rw [revAt_eq_self_of_lt hn]

/-- The polynomial function `T(y) = y⁵ + y⁴ - 5y³ - 5y² + 4y + 3` on `ℝ`, with
`L(x) = x⁵ T(x + x⁻¹)` for Lehmer's polynomial `L`. -/
def lehmerTrace (y : ℝ) : ℝ := y ^ 5 + y ^ 4 - 5 * y ^ 3 - 5 * y ^ 2 + 4 * y + 3

/-- A sign change of `T` on `[a, b]` gives a root of `T` in `(a, b)`. -/
theorem exists_lehmerTrace_eq_zero {a b : ℝ} (hab : a ≤ b)
    (h : lehmerTrace a * lehmerTrace b < 0) : ∃ y ∈ Set.Ioo a b, lehmerTrace y = 0 := by
  have hc : ContinuousOn lehmerTrace (Set.Icc a b) := by
    unfold lehmerTrace
    fun_prop
  rcases lt_or_gt_of_ne (show lehmerTrace a ≠ 0 from fun h0 ↦ by simp [h0] at h) with ha | ha
  · have hb : 0 < lehmerTrace b := by nlinarith
    exact intermediate_value_Ioo hab hc ⟨ha, hb⟩
  · have hb : lehmerTrace b < 0 := by nlinarith
    exact intermediate_value_Ioo' hab hc ⟨hb, ha⟩

/-- The quadratic `X² - yX + 1 ∈ ℂ[X]` for real `y`. -/
noncomputable def quadFactor (y : ℝ) : ℂ[X] := X ^ 2 - C (y : ℂ) * X + 1

/-- If `z + z⁻¹ = y`, then `X² - yX + 1 = (X - z)(X - z⁻¹)` and its Mahler measure is
`max(1, |z|) max(1, |z⁻¹|)`. -/
theorem mahlerMeasure_quadFactor {y : ℝ} {z : ℂ} (hz : z ≠ 0) (hy : z + z⁻¹ = y) :
    (quadFactor y).mahlerMeasure = max 1 ‖z‖ * max 1 ‖z⁻¹‖ := by
  have h : quadFactor y = (X - C z) * (X - C z⁻¹) := by
    rw [quadFactor, ← hy]
    have h1 : C z * C z⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ hz, C_1]
    rw [C_add]
    linear_combination -h1
  rw [h, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]

/-- For real `|y| ≤ 2` the roots of `X² - yX + 1` lie on the unit circle, so its Mahler
measure is `1`. -/
theorem mahlerMeasure_quadFactor_of_abs_le {y : ℝ} (hy : |y| ≤ 2) :
    (quadFactor y).mahlerMeasure = 1 := by
  set s := Real.sqrt (1 - y ^ 2 / 4)
  have hs : s ^ 2 = 1 - y ^ 2 / 4 := Real.sq_sqrt (by nlinarith [abs_le.mp hy])
  set z : ℂ := ⟨y / 2, s⟩
  have hn : Complex.normSq z = 1 := by
    rw [Complex.normSq_mk]
    nlinarith
  have hz : z ≠ 0 := fun h ↦ by simp [h] at hn
  have hnorm : ‖z‖ = 1 := by
    rw [← Real.sqrt_one, ← hn, Complex.norm_def]
  have hinv : z⁻¹ = (starRingEnd ℂ) z := by
    rw [Complex.inv_def, hn, inv_one, Complex.ofReal_one, mul_one]
  rw [mahlerMeasure_quadFactor hz (y := y), norm_inv, hnorm, inv_one, max_self, mul_one]
  have hre : z.re = y / 2 := rfl
  rw [hinv, Complex.add_conj, hre]
  push_cast
  ring

/-- For real `y > 2`, the Mahler measure of `X² - yX + 1` is its root `l > 1`, where
`l + l⁻¹ = y`. -/
theorem exists_mahlerMeasure_quadFactor_of_two_lt {y : ℝ} (hy : 2 < y) :
    ∃ l : ℝ, 1 < l ∧ l + l⁻¹ = y ∧ (quadFactor y).mahlerMeasure = l := by
  set r := Real.sqrt (y ^ 2 - 4)
  have hr : r ^ 2 = y ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set l := (y + r) / 2
  have hl : 1 < l := by
    simp only [l]
    linarith
  have hl0 : l ≠ 0 := by positivity
  have hlinv : l⁻¹ = (y - r) / 2 := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    simp only [l]
    linear_combination -hr / 4
  refine ⟨l, hl, ?_, ?_⟩
  · rw [hlinv]
    simp only [l]
    ring
  · have hz : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0
    have hsum : (l : ℂ) + (l : ℂ)⁻¹ = y := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_add, hlinv]
      simp only [l]
      congr 1
      ring
    rw [mahlerMeasure_quadFactor hz hsum, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), max_eq_right hl.le, max_eq_left (inv_le_one_of_one_le₀ hl.le),
      mul_one]

/-- The polynomial `T = X⁵ + X⁴ - 5X³ - 5X² + 4X + 3 ∈ ℂ[X]`. -/
noncomputable def lehmerTracePoly : ℂ[X] :=
  X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3

/-- On real arguments `lehmerTracePoly` evaluates to `lehmerTrace`. -/
theorem eval_lehmerTracePoly_ofReal (y : ℝ) :
    lehmerTracePoly.eval (y : ℂ) = (lehmerTrace y : ℂ) := by
  simp [lehmerTracePoly, lehmerTrace]

/-- If `y₁ < ⋯ < y₅` are roots of `T`, then `T(w) = ∏ (w - yᵢ)`. -/
theorem eval_lehmerTracePoly_eq_prod {y₁ y₂ y₃ y₄ y₅ : ℝ}
    (h₁ : lehmerTrace y₁ = 0) (h₂ : lehmerTrace y₂ = 0) (h₃ : lehmerTrace y₃ = 0)
    (h₄ : lehmerTrace y₄ = 0) (h₅ : lehmerTrace y₅ = 0)
    (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₄) (h45 : y₄ < y₅) (w : ℂ) :
    lehmerTracePoly.eval w = (w - y₁) * (w - y₂) * (w - y₃) * (w - y₄) * (w - y₅) := by
  have hmon : lehmerTracePoly.Monic := by
    unfold lehmerTracePoly
    monicity!
  have hdeg : lehmerTracePoly.natDegree = 5 := by
    unfold lehmerTracePoly
    compute_degree!
  have hne : lehmerTracePoly ≠ 0 := hmon.ne_zero
  set s : Multiset ℂ := {(y₁ : ℂ), (y₂ : ℂ), (y₃ : ℂ), (y₄ : ℂ), (y₅ : ℂ)}
  have hnd : s.Nodup := by
    simp only [s, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, Complex.ofReal_inj, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;> linarith
  have hle : s ≤ lehmerTracePoly.roots := by
    refine (Multiset.le_iff_subset hnd).mpr fun x hx ↦ ?_
    rw [mem_roots hne, IsRoot.def]
    simp only [s, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp [eval_lehmerTracePoly_ofReal, h₁, h₂, h₃, h₄, h₅]
  have hcard : lehmerTracePoly.roots.card = lehmerTracePoly.natDegree := by
    refine le_antisymm (card_roots' _) ?_
    rw [hdeg]
    exact (Multiset.card_le_card hle).trans_eq' (by simp [s])
  have hs : s = lehmerTracePoly.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hcard, hdeg]; simp [s])
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [← hs] at hprod
  rw [← hprod]
  simp only [s, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, eval_mul, eval_sub, eval_X, eval_C]
  ring

/-- If `y₁ < ⋯ < y₅` are the roots of `T`, then Lehmer's polynomial is
`∏ (X² - yᵢ X + 1)`, since `L(z) = z⁵ T(z + z⁻¹)`. -/
theorem map_lehmerPolynomial_eq_prod_quadFactor {y₁ y₂ y₃ y₄ y₅ : ℝ}
    (h₁ : lehmerTrace y₁ = 0) (h₂ : lehmerTrace y₂ = 0) (h₃ : lehmerTrace y₃ = 0)
    (h₄ : lehmerTrace y₄ = 0) (h₅ : lehmerTrace y₅ = 0)
    (h12 : y₁ < y₂) (h23 : y₂ < y₃) (h34 : y₃ < y₄) (h45 : y₄ < y₅) :
    lehmerPolynomial.map (Int.castRingHom ℂ) = quadFactor y₁ * quadFactor y₂ * quadFactor y₃ *
      quadFactor y₄ * quadFactor y₅ := by
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono ?_)
  intro z hz
  have hz0 : z ≠ 0 := hz
  have hT := eval_lehmerTracePoly_eq_prod h₁ h₂ h₃ h₄ h₅ h12 h23 h34 h45 (z + z⁻¹)
  simp only [lehmerTracePoly, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at hT
  simp only [Set.mem_ofPred_eq, lehmerPolynomial, quadFactor, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eval_add,
    eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  have hfac : ∀ y : ℂ, z ^ 2 - y * z + 1 = z * (z + z⁻¹ - y) := fun y ↦ by
    field_simp
    ring
  have hL : z ^ 10 + z ^ 9 - z ^ 7 - z ^ 6 - z ^ 5 - z ^ 4 - z ^ 3 + z + 1 =
      z ^ 5 * ((z + z⁻¹) ^ 5 + (z + z⁻¹) ^ 4 - 5 * (z + z⁻¹) ^ 3 - 5 * (z + z⁻¹) ^ 2 +
        4 * (z + z⁻¹) + 3) := by
    field_simp
    ring
  rw [hL, hT, hfac, hfac, hfac, hfac, hfac]
  ring

/-- `t ↦ t + t⁻¹` is monotone on `[1, ∞)`. -/
private theorem add_inv_le_add_inv {a l : ℝ} (ha : 1 ≤ a) (hal : a ≤ l) : a + a⁻¹ ≤ l + l⁻¹ := by
  have h1 : 0 < a := by linarith
  have h2 : 0 < l := by linarith
  have key : (l + l⁻¹) - (a + a⁻¹) = (l - a) * (1 - (l * a)⁻¹) := by
    field_simp
    ring
  have h3 : 0 ≤ 1 - (l * a)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (ha.trans hal) ha))
  nlinarith

/-- `t ↦ t + t⁻¹` reflects strict order on `[1, ∞)`. -/
private theorem lt_of_add_inv_lt {a l : ℝ} (hl : 1 ≤ l) (h : a + a⁻¹ < l + l⁻¹) :
    a < l := by
  by_contra hle
  push Not at hle
  have := add_inv_le_add_inv hl hle
  linarith

/-- The Mahler measure of Lehmer's polynomial is `1.17628081…`.
(Brunault–Zudilin, p. 5; Mignotte–Ştefănescu, Exercise 106, p. 90, for `1.17 < M < 1.18`.) -/
theorem mahlerMeasure_lehmerPolynomial_mem :
    (lehmerPolynomial.map (Int.castRingHom ℂ)).mahlerMeasure ∈
      Set.Ico (1.17628081 : ℝ) 1.17628082 := by
  set a : ℝ := 1.17628081
  set b : ℝ := 1.17628082
  obtain ⟨y₁, hy₁, h₁⟩ := exists_lehmerTrace_eq_zero (a := -2) (b := -3 / 2) (by norm_num)
    (by norm_num [lehmerTrace])
  obtain ⟨y₂, hy₂, h₂⟩ := exists_lehmerTrace_eq_zero (a := -3 / 2) (b := -1) (by norm_num)
    (by norm_num [lehmerTrace])
  obtain ⟨y₃, hy₃, h₃⟩ := exists_lehmerTrace_eq_zero (a := -1) (b := -1 / 2) (by norm_num)
    (by norm_num [lehmerTrace])
  obtain ⟨y₄, hy₄, h₄⟩ := exists_lehmerTrace_eq_zero (a := 1 / 2) (b := 1) (by norm_num)
    (by norm_num [lehmerTrace])
  obtain ⟨y₅, hy₅, h₅⟩ := exists_lehmerTrace_eq_zero (a := a + a⁻¹) (b := b + b⁻¹)
    (by norm_num [a, b]) (by norm_num [lehmerTrace, a, b])
  have hab2 : 2 < a + a⁻¹ := by norm_num [a]
  obtain ⟨l, hl1, hl, hlM⟩ := exists_mahlerMeasure_quadFactor_of_two_lt (hab2.trans hy₅.1)
  rw [map_lehmerPolynomial_eq_prod_quadFactor h₁ h₂ h₃ h₄ h₅ (hy₁.2.trans hy₂.1)
    (hy₂.2.trans hy₃.1) (hy₃.2.trans (by norm_num) |>.trans hy₄.1)
    (hy₄.2.trans (by norm_num [a]) |>.trans (hab2.trans hy₅.1)), mahlerMeasure_mul,
    mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_mul, hlM]
  rw [mahlerMeasure_quadFactor_of_abs_le (abs_le.mpr ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩),
    mahlerMeasure_quadFactor_of_abs_le (abs_le.mpr ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩),
    mahlerMeasure_quadFactor_of_abs_le (abs_le.mpr ⟨by linarith [hy₃.1], by linarith [hy₃.2]⟩),
    mahlerMeasure_quadFactor_of_abs_le (abs_le.mpr ⟨by linarith [hy₄.1], by linarith [hy₄.2]⟩),
    one_mul, one_mul, one_mul, one_mul]
  refine ⟨(lt_of_add_inv_lt hl1.le (hl ▸ hy₅.1)).le, ?_⟩
  by_contra hle
  push Not at hle
  have := add_inv_le_add_inv (by norm_num [b]) hle
  linarith [hy₅.2]

end Polynomial

end POLY
