/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Complex.Basic

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# The confluent Vandermonde determinant

For points `y₀, …, yₙ₋₁` in a commutative ring, possibly repeated, let `o c` be the number of
indices `u < c` with `y u = y c`. The *confluent Vandermonde matrix* has entries
`V c e = (e choose o c) (y c)^(e - o c)`, the value at `y c` of the `o c`-th Hasse derivative of
`Xᵉ`. Its determinant is
`det V = ∏_c ∏_{u < c, y u ≠ y c} (y c - y u)`.

The proof multiplies `V` by the unitriangular coefficient matrix of the Newton polynomials
`N_t = ∏_{u < t} (X - y u)`: the entry `(V B) c t` is the coefficient of `X^(o c)` in the Taylor
expansion of `N_t` at `y c`, which vanishes for `c < t` and equals `∏_{u < c, y u ≠ y c}
(y c - y u)` for `c = t`.

Combined with Hadamard's inequality this gives, for any finite family `y` of complex numbers,
`∏_c ∏_{u, y u ≠ y c} |y c - y u| ≤ ∏_c n^(2 m_c - 1) max(1, |y c|)^(2n)`, where `n` is the size of
the family and `m_c` the number of indices `u` with `y u = y c`. This is the analytic input to the
Cantor–Straus proof of Dobrowolski's theorem.

## Main definitions

* `POLY.confluentOrder`: the number `o c` of earlier repetitions of the point `y c`.
* `POLY.confluentVandermonde`: the confluent Vandermonde matrix.

## Main results

* `POLY.det_confluentVandermonde`: the determinant formula.
* `POLY.prod_prod_norm_sub_le`: the bound on the product of the differences of distinct points.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Lemmas 2.6 and 2.7 and
  estimate (2.3), pp. 19–20.
* Hadamard's inequality is TauCeti's `Matrix.norm_det_le_prod_norm_toLp`.
-/

public section

open Polynomial Finset

namespace POLY

variable {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}

/-- The number of indices `u < c` with `y u = y c`. -/
@[expose] def confluentOrder (y : Fin n → R) (c : Fin n) : ℕ := #{u ∈ Iio c | y u = y c}

/-- The confluent Vandermonde matrix: `V c e = (e choose o c) (y c)^(e - o c)`, with
`o c = confluentOrder y c`. -/
@[expose] def confluentVandermonde (y : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun c e ↦ ((e : ℕ).choose (confluentOrder y c) : R) *
    y c ^ ((e : ℕ) - confluentOrder y c)

/-- Unfolding `confluentVandermonde`. -/
theorem confluentVandermonde_apply (y : Fin n → R) (c e : Fin n) :
    confluentVandermonde y c e =
      ((e : ℕ).choose (confluentOrder y c) : R) * y c ^ ((e : ℕ) - confluentOrder y c) :=
  rfl

/-- The Newton polynomial `∏_{u < t} (X - y u)`. -/
@[expose] noncomputable def newtonPoly (y : Fin n → R) (t : Fin n) : R[X] :=
  ∏ u ∈ Iio t, (X - C (y u))

omit [DecidableEq R] in
/-- `N_t` is monic. -/
theorem monic_newtonPoly (y : Fin n → R) (t : Fin n) : (newtonPoly y t).Monic :=
  monic_prod_of_monic _ _ fun u _ ↦ monic_X_sub_C (y u)

omit [DecidableEq R] in
/-- `N_t` has degree `t`. -/
theorem natDegree_newtonPoly [Nontrivial R] (y : Fin n → R) (t : Fin n) :
    (newtonPoly y t).natDegree = t := by
  rw [newtonPoly, natDegree_prod_of_monic _ _ fun u _ ↦ monic_X_sub_C (y u)]
  simp [Fin.card_Iio]

/-- The Taylor expansion of `N_t` at a point `r`. -/
theorem taylor_newtonPoly (y : Fin n → R) (t : Fin n) (r : R) :
    taylor r (newtonPoly y t) =
      X ^ #{u ∈ Iio t | y u = r} * ∏ u ∈ Iio t with y u ≠ r, (X + C (r - y u)) := by
  rw [newtonPoly, taylor_apply, Polynomial.prod_comp, ← prod_filter_mul_prod_filter_not _
    (fun u ↦ y u = r), ← prod_const]
  congr 1
  · refine prod_congr rfl fun u hu ↦ ?_
    rw [(mem_filter.mp hu).2, sub_comp, X_comp, C_comp]
    ring
  · refine prod_congr rfl fun u _ ↦ ?_
    rw [sub_comp, X_comp, C_comp, C_sub]
    ring

/-- The entries of `V B`, with `B` the coefficient matrix of the Newton polynomials. -/
theorem sum_confluentVandermonde_mul_coeff [Nontrivial R] (y : Fin n → R) (c t : Fin n) :
    ∑ e, confluentVandermonde y c e * (newtonPoly y t).coeff e =
      (taylor (y c) (newtonPoly y t)).coeff (confluentOrder y c) := by
  rw [taylor_coeff, hasseDeriv_apply, eval_sum, sum_over_range' _ (fun _ ↦ by simp) n
    (by rw [natDegree_newtonPoly]; exact t.2), ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [eval_monomial, confluentVandermonde_apply]
  ring

omit [CommRing R] in
/-- For `c < t`, the point `y c` is repeated more often among `u < t` than among `u < c`. -/
theorem confluentOrder_lt_card {y : Fin n → R} {c t : Fin n} (h : c < t) :
    confluentOrder y c < #{u ∈ Iio t | y u = y c} := by
  refine card_lt_card ((ssubset_iff_of_subset fun u hu ↦ ?_).mpr ⟨c, ?_, ?_⟩)
  · simp only [mem_filter, mem_Iio] at hu ⊢
    exact ⟨hu.1.trans h, hu.2⟩
  · simp [h]
  · simp

/-- The entries of `V B` above the diagonal vanish. -/
theorem coeff_taylor_newtonPoly_of_lt {y : Fin n → R} {c t : Fin n} (h : c < t) :
    (taylor (y c) (newtonPoly y t)).coeff (confluentOrder y c) = 0 := by
  rw [taylor_newtonPoly, coeff_X_pow_mul', ite_eq_right (not_le.mpr (confluentOrder_lt_card h))]

/-- The diagonal entries of `V B`. -/
theorem coeff_taylor_newtonPoly_self (y : Fin n → R) (c : Fin n) :
    (taylor (y c) (newtonPoly y c)).coeff (confluentOrder y c) =
      ∏ u ∈ Iio c with y u ≠ y c, (y c - y u) := by
  rw [taylor_newtonPoly, coeff_X_pow_mul', ← confluentOrder, ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero, eval_prod]
  simp

/-- **The confluent Vandermonde determinant.**
`det V = ∏_c ∏_{u < c, y u ≠ y c} (y c - y u)`. (Brunault–Zudilin, Lemma 2.6.) -/
theorem det_confluentVandermonde [Nontrivial R] (y : Fin n → R) :
    (confluentVandermonde y).det = ∏ c, ∏ u ∈ Iio c with y u ≠ y c, (y c - y u) := by
  set B : Matrix (Fin n) (Fin n) R := Matrix.of fun e t ↦ (newtonPoly y t).coeff e
  have hB : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine prod_eq_one fun t _ ↦ ?_
      have h := (monic_newtonPoly y t).coeff_natDegree
      rwa [natDegree_newtonPoly] at h
    · intro e t h
      exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_newtonPoly]; exact h)
  have hVB : (confluentVandermonde y * B).det =
      ∏ c, ∏ u ∈ Iio c with y u ≠ y c, (y c - y u) := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine prod_congr rfl fun c _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [B, Matrix.of_apply]
      rw [sum_confluentVandermonde_mul_coeff, coeff_taylor_newtonPoly_self]
    · intro c t h
      rw [Matrix.mul_apply]
      simp only [B, Matrix.of_apply]
      rw [sum_confluentVandermonde_mul_coeff,
        coeff_taylor_newtonPoly_of_lt (OrderDual.toDual_lt_toDual.mp h)]
  rw [← hVB, Matrix.det_mul, hB, mul_one]

omit [CommRing R] in
/-- The number of earlier repetitions of `y c` is less than the number of all its repetitions. -/
theorem confluentOrder_lt_card_univ (y : Fin n → R) (c : Fin n) :
    confluentOrder y c < #{u | y u = y c} := by
  refine card_lt_card ((ssubset_iff_of_subset fun u hu ↦ ?_).mpr ⟨c, by simp, by simp⟩)
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  exact hu.2

/-- The squared norm of the confluent Vandermonde determinant is the product of
`|y c - y u|` over all ordered pairs of distinct points. -/
theorem norm_det_confluentVandermonde_sq (y : Fin n → ℂ) :
    ‖(confluentVandermonde y).det‖ ^ 2 =
      ∏ c, ∏ u ∈ univ.filter (fun u ↦ y u ≠ y c), ‖y c - y u‖ := by
  set h : Fin n → Fin n → ℝ := fun c u ↦ if u < c ∧ y u ≠ y c then ‖y c - y u‖ else 1
  have hrow : ∀ c, ‖∏ u ∈ Iio c with y u ≠ y c, (y c - y u)‖ = ∏ u, h c u := by
    intro c
    have hs : (Iio c).filter (fun u ↦ y u ≠ y c) = univ.filter (fun u ↦ u < c ∧ y u ≠ y c) := by
      ext u
      simp
    rw [norm_prod, hs, prod_filter]
  have hpair : ∀ c u, (if y u ≠ y c then ‖y c - y u‖ else 1) = h c u * h u c := by
    intro c u
    by_cases he : y u = y c
    · simp [h, he]
    rcases lt_trichotomy u c with hl | rfl | hl
    · simp [h, he, hl, hl.not_gt]
    · exact absurd rfl he
    · simp [h, he, hl, hl.not_gt, Ne.symm he, norm_sub_rev]
  rw [det_confluentVandermonde, norm_prod, sq, ← prod_mul_distrib]
  simp_rw [hrow, prod_filter, hpair, prod_mul_distrib]
  rw [prod_comm (f := fun c u ↦ h u c)]

/-- The squared Euclidean norm of a row of the confluent Vandermonde matrix. -/
theorem sum_norm_confluentVandermonde_sq_le (y : Fin n → ℂ) (c : Fin n) :
    ∑ e, ‖confluentVandermonde y c e‖ ^ 2 ≤
      (n : ℝ) ^ (2 * #{u | y u = y c} - 1) * max 1 ‖y c‖ ^ (2 * n) := by
  set o := confluentOrder y c
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast c.pos
  have hterm : ∀ e : Fin n, ‖confluentVandermonde y c e‖ ^ 2 ≤
      ((n : ℝ) ^ o * max 1 ‖y c‖ ^ n) ^ 2 := by
    intro e
    rw [confluentVandermonde_apply, norm_mul, norm_pow, Complex.norm_natCast]
    gcongr
    · exact (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans (by push_cast; gcongr; exact e.2.le)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans e.2.le))
  have ho := confluentOrder_lt_card_univ y c
  calc ∑ e, ‖confluentVandermonde y c e‖ ^ 2
      ≤ ∑ _e : Fin n, ((n : ℝ) ^ o * max 1 ‖y c‖ ^ n) ^ 2 := sum_le_sum fun e _ ↦ hterm e
    _ = (n : ℝ) ^ (2 * o + 1) * max 1 ‖y c‖ ^ (2 * n) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega)) (by positivity)

/-- The confluent Vandermonde bound for a family indexed by `Fin n`. -/
theorem prod_prod_norm_sub_le_fin (y : Fin n → ℂ) :
    ∏ c, ∏ u ∈ univ.filter (fun u ↦ y u ≠ y c), ‖y c - y u‖ ≤
      ∏ c, ((n : ℝ) ^ (2 * #{u | y u = y c} - 1) * max 1 ‖y c‖ ^ (2 * n)) := by
  rw [← norm_det_confluentVandermonde_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.norm_det_le_prod_norm_toLp (confluentVandermonde y)) 2).trans ?_
  rw [← prod_pow]
  refine prod_le_prod₀ (fun c _ ↦ sq_nonneg _) fun c _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simpa using sum_norm_confluentVandermonde_sq_le y c

/-- **The confluent Vandermonde bound.** For a finite family `y` of `n` complex numbers, the
product of `|y c - y u|` over the ordered pairs with `y u ≠ y c` is at most
`∏_c n^(2 m_c - 1) max(1, |y c|)^(2n)`, where `m_c` is the number of `u` with `y u = y c`.
(Brunault–Zudilin, Lemmas 2.6, 2.7 and estimate (2.3), pp. 19–20.) -/
theorem prod_prod_norm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) :
    ∏ c, ∏ u ∈ Finset.univ.filter (fun u ↦ y u ≠ y c), ‖y c - y u‖ ≤
      ∏ c, ((Fintype.card ι : ℝ) ^ (2 * (Finset.univ.filter (fun u ↦ y u = y c)).card - 1) *
        max 1 ‖y c‖ ^ (2 * Fintype.card ι)) := by
  set e := Fintype.equivFin ι
  have h := prod_prod_norm_sub_le_fin (y ∘ e.symm)
  have hL : ∏ c, ∏ u ∈ univ.filter (fun u ↦ y u ≠ y c), ‖y c - y u‖ =
      ∏ c, ∏ u ∈ univ.filter (fun u ↦ (y ∘ e.symm) u ≠ (y ∘ e.symm) c),
        ‖(y ∘ e.symm) c - (y ∘ e.symm) u‖ := by
    refine Fintype.prod_equiv e _ _ fun c ↦ ?_
    simp only [prod_filter, Function.comp_apply, Equiv.symm_apply_apply]
    exact Fintype.prod_equiv e _ _ fun u ↦ by simp
  have hR : ∀ c, #{u | y u = y c} = #{u | (y ∘ e.symm) u = (y ∘ e.symm) (e c)} := by
    intro c
    simp only [card_filter, Function.comp_apply, Equiv.symm_apply_apply]
    exact Fintype.sum_equiv e _ _ fun u ↦ by simp
  rw [hL]
  refine h.trans_eq (Fintype.prod_equiv e.symm _ _ fun c ↦ ?_)
  simp only [hR, Function.comp_apply, Equiv.apply_symm_apply]

end POLY
