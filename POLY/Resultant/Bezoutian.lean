/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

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
* `POLY.Polynomial.det_bezoutian`: `det (cᵢⱼ) = (-1)^(n(n-1)/2) Res(f, g)`.

## References

* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Ch. 12, (1.16)–(1.17), p. 401 (stated there without sign for
  polynomials written in increasing powers).
-/

public section

open Polynomial

namespace POLY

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

/-- The Bézoutian `B(x, y)` is symmetric in `x` and `y`: `cᵢⱼ = cⱼᵢ`. -/
theorem coeff_coeff_bezoutianPoly_comm (f g : R[X]) (i j : ℕ) :
    ((bezoutianPoly f g).coeff j).coeff i = ((bezoutianPoly f g).coeff i).coeff j := by
  sorry

/-- If `deg f, deg g ≤ n`, the Bézoutian has degree less than `n` in `y`, and each of its
coefficients has degree less than `n` in `x`: `cᵢⱼ = 0` unless `i, j < n`. -/
theorem coeff_coeff_bezoutianPoly_eq_zero {f g : R[X]} {n : ℕ} (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n) {i j : ℕ} (h : n ≤ i ∨ n ≤ j) :
    ((bezoutianPoly f g).coeff j).coeff i = 0 := by
  sorry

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

/-- **Determinant of the Bézoutian.** Over a commutative ring, if `deg f, deg g ≤ n`, then
`det (cᵢⱼ) = (-1)^(n(n-1)/2) Res_{n,n}(f, g)`; for `deg f = deg g = n ≥ 1` this is
`(-1)^(n(n-1)/2) Res(f, g)`. (Gelfand–Kapranov–Zelevinsky, (1.16)–(1.17), p. 401, with the sign
for the present convention.) -/
theorem det_bezoutian {f g : R[X]} {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (bezoutian f g n).det = (-1) ^ (n * (n - 1) / 2) * resultant f g n n := by
  sorry

end Polynomial

end POLY
