/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.GroupTheory.Perm.Inversion

/-!
# The Bézoutian of two polynomials

Let `R` be a commutative ring and `f, g ∈ R[X]`. The polynomial `f(x) g(y) - g(x) f(y)` vanishes
on the diagonal, so it is divisible by `x - y`; the **Bézoutian** is the quotient
`B(x, y) = (f(x) g(y) - g(x) f(y)) / (x - y) = ∑ cᵢⱼ xⁱ yʲ`. If `deg f, deg g ≤ n`, then
`B` has degree less than `n` in each variable, and the **Bézoutian matrix** `(cᵢⱼ)_{0 ≤ i,j < n}`
has determinant `(-1)^(n(n-1)/2) Res_{n,n}(f, g)` (synopsis item 4.1). The resultant is Mathlib's
`Polynomial.resultant` at the formal degrees `n, n`, which is the resultant `Res(f, g)` when
`deg f = deg g = n`.

Here `B` is an element of `R[X][X]`: the outer variable is `y` and the inner variable `x`,
so `f(x)` is `C f` and `f(y)` is `f.map C`, and `cᵢⱼ` is the coefficient of `xⁱ` in the
coefficient of `yʲ`.

## Main definitions

* `POLY.Polynomial.bezoutianPoly f g`: the bivariate polynomial `B(x, y)`.
* `POLY.Polynomial.bezoutian f g n`: the `n × n` matrix `(cᵢⱼ)`.

## Main results

* `POLY.Polynomial.X_sub_C_X_mul_bezoutianPoly`: `(y - x) B = g(x) f(y) - f(x) g(y)`.
* `POLY.Polynomial.coeff_coeff_bezoutianPoly_comm`: `B` is symmetric in `x` and `y`.
* `POLY.Polynomial.coeff_coeff_bezoutianPoly`:
  `cᵢⱼ = ∑_{k ≤ j} (f_{i+1+k} g_{j-k} - g_{i+1+k} f_{j-k})`.
* `POLY.Polynomial.bezoutian_eq_sub`: the Bézoutian matrix is `H_f T_g - H_g T_f` with Hankel
  matrices `H` and upper triangular Toeplitz matrices `T`.
* `POLY.Matrix.det_fromBlocks_of_commute`: `det [[A, B], [C, D]] = det (A D - B C)` when `C` and
  `D` commute.
* `POLY.Polynomial.det_bezoutian`: `det (cᵢⱼ) = (-1)^(n(n-1)/2) Res(f, g)`.

The determinant is computed by identifying the block matrix `[[H_f, H_g], [T_f, T_g]]` with the
Sylvester matrix up to a permutation; the sign of the reversal permutation of `Fin n` is
TauCeti's `Fin.sign_revPerm`.

## References

* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Ch. 12, (1.16)–(1.17), p. 401 (stated there without sign for
  polynomials written in increasing powers).
-/

public section

open Polynomial

namespace POLY

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `C` and `D` commute, `det [[A, B], [C, D]] · det D = det (A D - B C) · det D`. -/
theorem det_fromBlocks_mul_det_of_commute (A B C D : Matrix ι ι R) (hCD : Commute C D) :
    (Matrix.fromBlocks A B C D).det * D.det = (A * D - B * C).det * D.det := by
  have h : Matrix.fromBlocks A B C D * Matrix.fromBlocks D 0 (-C) 1 =
      Matrix.fromBlocks (A * D - B * C) B 0 D := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, Matrix.mul_zero, Matrix.mul_one, zero_add, hCD.eq, add_neg_cancel,
      sub_eq_add_neg]
  have h2 := congrArg Matrix.det h
  rwa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one] at h2

/-- **Determinant of a block matrix with commuting lower blocks.** If `C` and `D` commute,
then `det [[A, B], [C, D]] = det (A D - B C)`, over any commutative ring. -/
theorem det_fromBlocks_of_commute (A B C D : Matrix ι ι R) (hCD : Commute C D) :
    (Matrix.fromBlocks A B C D).det = (A * D - B * C).det := by
  set φ : R →+* R[X] := Polynomial.C
  set D' := Matrix.charmatrix (-D)
  have hcomm : Commute (φ.mapMatrix C) D' := by
    refine (Commute.sub_right ?_ ?_)
    · exact (Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _).symm
    · exact (hCD.neg_right).map φ.mapMatrix
  have key := det_fromBlocks_mul_det_of_commute (φ.mapMatrix A) (φ.mapMatrix B) _ _ hcomm
  have hmon : D'.det.Monic := Matrix.charpoly_monic (-D)
  rw [← sub_eq_zero, ← sub_mul, hmon.mul_left_eq_zero_iff, sub_eq_zero] at key
  have hev : D'.map (Polynomial.evalRingHom (0 : R)) = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D']
    · simp [D', hij]
  have hc : ∀ M : Matrix ι ι R, (M.map φ).map (Polynomial.evalRingHom (0 : R)) = M :=
    fun M ↦ by ext; simp [φ]
  have h0 := congrArg (Polynomial.evalRingHom (0 : R)) key
  simp only [RingHom.map_det, map_sub, map_mul] at h0
  simp only [RingHom.mapMatrix_apply, Matrix.fromBlocks_map, hc, hev] at h0
  exact h0

end Matrix

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The **Bézoutian polynomial** `B(x, y) = (f(x) g(y) - g(x) f(y)) / (x - y)` of `f` and `g`,
as an element of `R[X][X]` with outer variable `y` and inner variable `x`. It is defined as the
quotient of `g(x) f(y) - f(x) g(y)` by the monic polynomial `y - x`. -/
noncomputable def bezoutianPoly (f g : R[X]) : R[X][X] :=
  (C g * f.map C - C f * g.map C) /ₘ (X - C X)

/-- Unfolding `bezoutianPoly`. -/
theorem bezoutianPoly_def (f g : R[X]) :
    bezoutianPoly f g = (C g * f.map C - C f * g.map C) /ₘ (X - C X) := by
  rw [bezoutianPoly]

/-- The defining identity of the Bézoutian: `(y - x) B(x, y) = g(x) f(y) - f(x) g(y)`, that is,
`(x - y) B(x, y) = f(x) g(y) - g(x) f(y)`. -/
theorem X_sub_C_X_mul_bezoutianPoly (f g : R[X]) :
    (X - C X) * bezoutianPoly f g = C g * f.map C - C f * g.map C := by
  rw [bezoutianPoly_def, mul_divByMonic_eq_iff_isRoot]
  simp [IsRoot, eval_map, mul_comm]

/-- The Bézoutian is antisymmetric in `f` and `g`. -/
theorem bezoutianPoly_comm (f g : R[X]) : bezoutianPoly g f = -bezoutianPoly f g := by
  rw [bezoutianPoly_def, bezoutianPoly_def, ← neg_sub, neg_divByMonic]

/-- Exchanging the two variables of a bivariate polynomial exchanges the indices of its
coefficients. -/
theorem coeff_coeff_swap (p : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [(monomial n).map_add, map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      rcases eq_or_ne m j with rfl | hmj <;> rcases eq_or_ne n i with rfl | hni <;>
        simp [coeff_monomial, *]

/-- The Bézoutian `B(x, y)` is invariant under exchanging `x` and `y`. -/
theorem swap_bezoutianPoly (f g : R[X]) :
    Bivariate.swap (bezoutianPoly f g) = bezoutianPoly f g := by
  have h := congrArg Bivariate.swap (X_sub_C_X_mul_bezoutianPoly f g)
  simp only [map_mul, map_sub, Bivariate.swap_Y, Bivariate.swap_C, Bivariate.swap_map_C,
    map_X] at h
  rw [← sub_eq_zero, ← (monic_X_sub_C (X : R[X])).mul_right_eq_zero_iff, mul_sub,
    X_sub_C_X_mul_bezoutianPoly, ← neg_sub (C X) (X : R[X][X]), neg_mul, h]
  ring

/-- The Bézoutian `B(x, y)` is symmetric in `x` and `y`: `cᵢⱼ = cⱼᵢ`. -/
theorem coeff_coeff_bezoutianPoly_comm (f g : R[X]) (i j : ℕ) :
    ((bezoutianPoly f g).coeff j).coeff i = ((bezoutianPoly f g).coeff i).coeff j := by
  rw [← coeff_coeff_swap, swap_bezoutianPoly]

/-- If `deg f, deg g ≤ n`, the Bézoutian has degree less than `n` in `y`: its coefficient of
`yʲ` vanishes for `j ≥ n`. -/
theorem coeff_bezoutianPoly_eq_zero {f g : R[X]} {n : ℕ} (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n) {j : ℕ} (hj : n ≤ j) : (bezoutianPoly f g).coeff j = 0 := by
  nontriviality R
  rcases eq_or_ne (bezoutianPoly f g) 0 with h0 | h0
  · rw [h0, coeff_zero]
  have hN : (C g * f.map C - C f * g.map C).natDegree ≤ n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      refine (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans ?_) <;> assumption
  have h := X_sub_C_X_mul_bezoutianPoly f g
  rw [← h, (monic_X_sub_C (X : R[X])).natDegree_mul' h0, natDegree_X_sub_C] at hN
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- If `deg f, deg g ≤ n`, the Bézoutian has degree less than `n` in `y`, and each of its
coefficients has degree less than `n` in `x`: `cᵢⱼ = 0` unless `i, j < n`. -/
theorem coeff_coeff_bezoutianPoly_eq_zero {f g : R[X]} {n : ℕ} (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n) {i j : ℕ} (h : n ≤ i ∨ n ≤ j) :
    ((bezoutianPoly f g).coeff j).coeff i = 0 := by
  rcases h with h | h
  · rw [coeff_coeff_bezoutianPoly_comm, coeff_bezoutianPoly_eq_zero hf hg h, coeff_zero]
  · rw [coeff_bezoutianPoly_eq_zero hf hg h, coeff_zero]

/-- The **Bézoutian matrix** `(cᵢⱼ)_{0 ≤ i, j < n}` of `f` and `g`, where `cᵢⱼ` is the
coefficient of `xⁱ yʲ` in `(f(x) g(y) - g(x) f(y)) / (x - y)`. -/
noncomputable def bezoutian (f g : R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((bezoutianPoly f g).coeff j).coeff i

/-- The entries of the Bézoutian matrix. -/
@[simp]
theorem bezoutian_apply (f g : R[X]) (n : ℕ) (i j : Fin n) :
    bezoutian f g n i j = ((bezoutianPoly f g).coeff j).coeff i := by
  rw [bezoutian, Matrix.of_apply]

/-- The Bézoutian matrix is symmetric. -/
theorem bezoutian_transpose (f g : R[X]) (n : ℕ) :
    (bezoutian f g n).transpose = bezoutian f g n := by
  ext i j
  simp [coeff_coeff_bezoutianPoly_comm]

/-- A sum over `Fin n` of a function supported on `[i, j]` with `j < n`. -/
theorem sum_fin_ite_eq_sum_range {n i j : ℕ} (hj : j < n) (F : ℕ → R) :
    ∑ k : Fin n, (if i ≤ (k : ℕ) ∧ (k : ℕ) ≤ j then F k else 0) =
      if i ≤ j then ∑ l ∈ Finset.range (j - i + 1), F (i + l) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if i ≤ k ∧ k ≤ j then F k else 0), ← Finset.sum_filter]
  have hfil : {k ∈ Finset.range n | i ≤ k ∧ k ≤ j} = Finset.Ico i (j + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfil, Finset.sum_Ico_eq_sum_range]
  split_ifs with hij
  · rw [show j + 1 - i = j - i + 1 by omega]
  · rw [show j + 1 - i = 0 by omega, Finset.sum_range_zero]

/-- Entries of the product of two upper triangular Toeplitz matrices. -/
theorem upperToeplitz_mul_apply (s t : ℕ → R) (n : ℕ) (i j : Fin n) :
    ((Matrix.of fun i j : Fin n ↦ if i ≤ j then s (j - i) else 0) *
        Matrix.of fun i j : Fin n ↦ if i ≤ j then t (j - i) else 0) i j =
      if (i : ℕ) ≤ j then ∑ l ∈ Finset.range (j - i + 1), s l * t (j - i - l) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Fin.le_def, ite_mul, zero_mul, mul_ite, mul_zero]
  have := sum_fin_ite_eq_sum_range j.isLt (i := i) fun k ↦ s (k - i) * t (j - k)
  simp only [Nat.add_sub_cancel_left, Nat.sub_add_eq] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h1 : (i : ℕ) ≤ k <;> by_cases h2 : (k : ℕ) ≤ j <;> simp [h1, h2]

/-- Upper triangular Toeplitz matrices commute. -/
theorem upperToeplitz_commute (s t : ℕ → R) (n : ℕ) :
    Commute (Matrix.of fun i j : Fin n ↦ if i ≤ j then s (j - i) else 0)
      (Matrix.of fun i j : Fin n ↦ if i ≤ j then t (j - i) else 0) := by
  ext i j
  rw [upperToeplitz_mul_apply, upperToeplitz_mul_apply]
  split_ifs
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    rw [mul_comm, show j - i - (j - i + 1 - 1 - l) = l by omega, Nat.add_sub_cancel]
  · rfl

/-- **Coefficients of the Bézoutian.** The coefficient of `xᵖ y^q` in
`(f(x) g(y) - g(x) f(y)) / (x - y)` is `∑_{k ≤ q} (f_{p+1+k} g_{q-k} - g_{p+1+k} f_{q-k})`. -/
theorem coeff_coeff_bezoutianPoly (f g : R[X]) (p q : ℕ) :
    ((bezoutianPoly f g).coeff q).coeff p =
      ∑ k ∈ Finset.range (q + 1),
        (f.coeff (p + 1 + k) * g.coeff (q - k) - g.coeff (p + 1 + k) * f.coeff (q - k)) := by
  have h := X_sub_C_X_mul_bezoutianPoly f g
  have hN : ∀ i j, ((C g * f.map C - C f * g.map C).coeff j).coeff i =
      g.coeff i * f.coeff j - f.coeff i * g.coeff j := fun i j ↦ by
    simp [coeff_map, coeff_mul_C]
  have h0 : ∀ p, ((bezoutianPoly f g).coeff 0).coeff p =
      f.coeff (p + 1) * g.coeff 0 - g.coeff (p + 1) * f.coeff 0 := fun p ↦ by
    have := congrArg (fun P : R[X][X] ↦ (P.coeff 0).coeff (p + 1)) h
    simp only [mul_coeff_zero, hN] at this
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_mul, coeff_neg,
      coeff_X_mul] at this
    rw [← neg_neg (((bezoutianPoly f g).coeff 0).coeff p), this]
    ring
  have hs : ∀ p q, ((bezoutianPoly f g).coeff (q + 1)).coeff p =
      ((bezoutianPoly f g).coeff q).coeff (p + 1) -
        (g.coeff (p + 1) * f.coeff (q + 1) - f.coeff (p + 1) * g.coeff (q + 1)) := fun p q ↦ by
    have := congrArg (fun P : R[X][X] ↦ (P.coeff (q + 1)).coeff (p + 1)) h
    simp only [hN] at this
    simp only [coeff_X_sub_C_mul, coeff_sub, coeff_X_mul] at this
    rw [← this]
    ring
  induction q generalizing p with
  | zero => simp [h0]
  | succ q ih =>
    rw [hs, ih, Finset.sum_range_succ' _ (q + 1)]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, add_zero]
    have e : ∀ k, p + 1 + (k + 1) = p + 1 + 1 + k := fun k ↦ by ring
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [← e k]]
    ring

/-- Entries of a Hankel matrix times an upper triangular Toeplitz matrix. -/
theorem hankel_mul_upperToeplitz_apply (h t : ℕ → R) (n : ℕ) (i j : Fin n) :
    ((Matrix.of fun i k : Fin n ↦ h (i + k + 1)) *
        Matrix.of fun i j : Fin n ↦ if i ≤ j then t (j - i) else 0) i j =
      ∑ l ∈ Finset.range (j + 1), h (i + 1 + l) * t (j - l) := by
  rw [Matrix.mul_apply]
  have := sum_fin_ite_eq_sum_range j.isLt (i := 0) fun k ↦ h (i + k + 1) * t (j - k)
  simp only [zero_le, true_and, Nat.sub_zero, zero_add, ite_true] at this
  have hr : ∑ l ∈ Finset.range (j + 1), h (i + 1 + l) * t (j - l) =
      ∑ l ∈ Finset.range (j + 1), h (i + l + 1) * t (j - l) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [add_right_comm]
  rw [hr, ← this]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.of_apply, Fin.le_def, mul_ite, mul_zero]

/-- The Bézoutian matrix as `H_f T_g - H_g T_f`, with the Hankel matrices
`H_h = (h_{i+k+1})` and the upper triangular Toeplitz matrices `T_h = (h_{j-k})_{k ≤ j}`. -/
theorem bezoutian_eq_sub (f g : R[X]) (n : ℕ) :
    bezoutian f g n =
      (Matrix.of fun i k : Fin n ↦ f.coeff (i + k + 1)) *
          (Matrix.of fun i j : Fin n ↦ if i ≤ j then g.coeff (j - i) else 0) -
        (Matrix.of fun i k : Fin n ↦ g.coeff (i + k + 1)) *
          (Matrix.of fun i j : Fin n ↦ if i ≤ j then f.coeff (j - i) else 0) := by
  ext i j
  rw [Matrix.sub_apply, hankel_mul_upperToeplitz_apply (fun k ↦ f.coeff k),
    hankel_mul_upperToeplitz_apply (fun k ↦ g.coeff k), ← Finset.sum_sub_distrib, bezoutian_apply,
    coeff_coeff_bezoutianPoly]

/-- The block matrix `[[H_f, H_g], [T_f, T_g]]` of Hankel and upper triangular Toeplitz matrices is
the Sylvester matrix `Syl_{n,n}(f, g)` up to a permutation of rows and columns; its determinant is
`(-1)^(n(n-1)/2) Res_{n,n}(f, g)` when `deg f, deg g ≤ n`. -/
theorem det_fromBlocks_eq_resultant {f g : R[X]} {n : ℕ} (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n) :
    (Matrix.fromBlocks (Matrix.of fun i k : Fin n ↦ f.coeff (i + k + 1))
      (Matrix.of fun i k : Fin n ↦ g.coeff (i + k + 1))
      (Matrix.of fun i j : Fin n ↦ if i ≤ j then f.coeff (j - i) else 0)
      (Matrix.of fun i j : Fin n ↦ if i ≤ j then g.coeff (j - i) else 0)).det =
      (-1) ^ (n * (n - 1) / 2) * resultant f g n n := by
  set e₁ : Fin n ⊕ Fin n ≃ Fin (n + n) :=
    ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans (Equiv.sumComm _ _)).trans finSumFinEquiv
  set e₂ : Fin n ⊕ Fin n ≃ Fin (n + n) :=
    ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans (Equiv.sumComm _ _)).trans finSumFinEquiv
  have hτ : e₁.trans e₂.symm = Equiv.sumCongr Fin.revPerm (Equiv.refl _) := by
    refine Equiv.ext fun x ↦ ?_
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    rcases x with i | i <;> simp [e₁, e₂]
  have hM : Matrix.fromBlocks (Matrix.of fun i k : Fin n ↦ f.coeff (i + k + 1))
      (Matrix.of fun i k : Fin n ↦ g.coeff (i + k + 1))
      (Matrix.of fun i j : Fin n ↦ if i ≤ j then f.coeff (j - i) else 0)
      (Matrix.of fun i j : Fin n ↦ if i ≤ j then g.coeff (j - i) else 0) =
      ((sylvester f g n n).submatrix e₂ e₂).submatrix (e₁.trans e₂.symm) id := by
    ext (i | i) (j | j)
    all_goals
      simp only [Matrix.submatrix_apply, id, Equiv.trans_apply, Equiv.apply_symm_apply, e₁, e₂,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, sylvester, Fin.addCases_left, Fin.addCases_right,
        Equiv.refl_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd,
        Set.mem_Icc, Fin.le_def]
    all_goals have hi := i.isLt; have hj := j.isLt
    · split_ifs with h
      · congr 1; omega
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · split_ifs with h
      · congr 1; omega
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    all_goals
      split_ifs with h1 h2 h2
      · congr 1; omega
      · omega
      · omega
      · rfl
  rw [hM, Matrix.det_permute, Matrix.det_submatrix_equiv_self, hτ, Equiv.Perm.sign_sumCongr,
    Fin.sign_revPerm, Equiv.Perm.sign_refl, mul_one, Nat.choose_two_right, resultant]
  simp
/-- **Determinant of the Bézoutian.** Over a commutative ring, if `deg f, deg g ≤ n`, then
`det (cᵢⱼ) = (-1)^(n(n-1)/2) Res_{n,n}(f, g)`; for `deg f = deg g = n ≥ 1` this is
`(-1)^(n(n-1)/2) Res(f, g)`. (Gelfand–Kapranov–Zelevinsky, (1.16)–(1.17), p. 401, with the sign
for the present convention.) -/
theorem det_bezoutian {f g : R[X]} {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (bezoutian f g n).det = (-1) ^ (n * (n - 1) / 2) * resultant f g n n := by
  rw [bezoutian_eq_sub, ← POLY.Matrix.det_fromBlocks_of_commute _ _ _ _
    (upperToeplitz_commute f.coeff g.coeff n), det_fromBlocks_eq_resultant hf hg]

end Polynomial

end POLY
