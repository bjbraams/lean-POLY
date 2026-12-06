/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Convex.Combination

/-!
# Newton polytopes of products

The **Newton polytope** `C(F)` of a polynomial `F` in several variables is the convex hull in
`σ → ℝ` of the exponent vectors of the monomials occurring in `F`; the same definition applies to
Laurent polynomials, the elements of `R[σ →₀ ℤ]`. Ostrowski's theorem (synopsis item 5.4, the
several-variable form of Dumas's theorem) states that over a ring without zero divisors the Newton
polytope of a product is the Minkowski sum of the Newton polytopes of the factors,
`C(FG) = C(F) + C(G)`.

The inclusion `C(FG) ⊆ C(F) + C(G)` holds over every ring, because every exponent of `FG` is a
sum of an exponent of `F` and one of `G`; it is proved here. The reverse inclusion is the content
of the theorem: every vertex of `C(F) + C(G)` is the sum of a unique pair of vertices, so that the
corresponding coefficient of `FG` is a single product of two nonzero coefficients. Without a
hypothesis on zero divisors the equality fails (over `ZMod 4`, `(2X) * (2X) = 0`). For the zero
polynomial both sides are empty, so no hypothesis `F, G ≠ 0` is needed.

The one-variable valuative analogue, the Newton polygon of a product, is TauCeti's
`Polynomial.newtonPolygon_mul`.

## Main definitions

* `POLY.MvPolynomial.newtonPolytope`: the Newton polytope of a multivariate polynomial.
* `POLY.AddMonoidAlgebra.newtonPolytope`: the Newton polytope of a Laurent polynomial in several
  variables, an element of `R[σ →₀ ℤ]`.

## Main results

* `POLY.MvPolynomial.newtonPolytope_mul_subset`, `POLY.AddMonoidAlgebra.newtonPolytope_mul_subset`:
  `C(FG) ⊆ C(F) + C(G)` over every ring.
* `POLY.MvPolynomial.newtonPolytope_mul`, `POLY.AddMonoidAlgebra.newtonPolytope_mul`:
  `C(FG) = C(F) + C(G)` over a ring without zero divisors (Ostrowski).

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Definition 9, p. 88, and Theorem 18, p. 89, with the note on p. 90 (Dumas for one
  variable over `ℚ`, Ostrowski in general).
-/

public section

open Pointwise

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable {σ R : Type*}

/-- The **Newton polytope** of a multivariate polynomial `f`: the convex hull in `σ → ℝ` of the
exponent vectors `d` of the monomials `x^d` with nonzero coefficient in `f`. It is empty exactly
when `f = 0`. -/
noncomputable def newtonPolytope [CommSemiring R] (f : MvPolynomial σ R) : Set (σ → ℝ) :=
  convexHull ℝ ((fun d : σ →₀ ℕ ↦ fun i ↦ (d i : ℝ)) '' (f.support : Set (σ →₀ ℕ)))

variable [CommSemiring R]

/-- The Newton polytope of `f` is the convex hull of its real exponent vectors. -/
theorem newtonPolytope_def (f : MvPolynomial σ R) :
    newtonPolytope f =
      convexHull ℝ ((fun d : σ →₀ ℕ ↦ fun i ↦ (d i : ℝ)) '' (f.support : Set (σ →₀ ℕ))) :=
  (rfl)

/-- The Newton polytope is convex. -/
theorem convex_newtonPolytope (f : MvPolynomial σ R) : Convex ℝ (newtonPolytope f) :=
  convex_convexHull ℝ _

/-- The Newton polytope of the zero polynomial is empty. -/
@[simp]
theorem newtonPolytope_zero : newtonPolytope (0 : MvPolynomial σ R) = ∅ := by
  simp [newtonPolytope]

/-- The Newton polytope of `f` is empty exactly when `f = 0`. -/
@[simp]
theorem newtonPolytope_eq_empty_iff {f : MvPolynomial σ R} : newtonPolytope f = ∅ ↔ f = 0 := by
  simp [newtonPolytope, Finset.coe_eq_empty]

/-- The Newton polytope of a monomial `r x^d` with `r ≠ 0` is the single point `d`. -/
@[simp]
theorem newtonPolytope_monomial (d : σ →₀ ℕ) {r : R} (hr : r ≠ 0) :
    newtonPolytope (monomial d r) = {fun i ↦ (d i : ℝ)} := by
  classical
  rw [newtonPolytope, support_monomial]
  simp [hr]

/-- **The easy half of Ostrowski's theorem**: over every commutative semiring, the Newton
polytope of a product is contained in the Minkowski sum of the Newton polytopes of the factors. -/
theorem newtonPolytope_mul_subset (f g : MvPolynomial σ R) :
    newtonPolytope (f * g) ⊆ newtonPolytope f + newtonPolytope g := by
  classical
  let e : (σ →₀ ℕ) →+ (σ → ℝ) :=
    { toFun := fun d i ↦ (d i : ℝ)
      map_zero' := by ext; simp
      map_add' := fun d d' ↦ by ext; simp }
  have h : ((fun d : σ →₀ ℕ ↦ fun i ↦ (d i : ℝ)) '' ((f * g).support : Set (σ →₀ ℕ))) ⊆
      e '' (f.support : Set (σ →₀ ℕ)) + e '' (g.support : Set (σ →₀ ℕ)) := by
    rw [← Set.image_add, ← Finset.coe_add]
    exact Set.image_mono (Finset.coe_subset.mpr (support_mul f g))
  refine (convexHull_mono h).trans ?_
  rw [convexHull_add]
  (rfl)

/-- **Ostrowski's theorem on Newton polytopes**: over a commutative semiring without zero
divisors, the Newton polytope of a product of two polynomials in several variables is the
Minkowski sum of the Newton polytopes of the factors, `C(FG) = C(F) + C(G)`. For `F = 0` or
`G = 0` both sides are empty. Schinzel, Theorem 18, p. 89. -/
theorem newtonPolytope_mul [NoZeroDivisors R] (f g : MvPolynomial σ R) :
    newtonPolytope (f * g) = newtonPolytope f + newtonPolytope g := by
  sorry

end MvPolynomial

namespace AddMonoidAlgebra

open _root_.AddMonoidAlgebra

variable {σ R : Type*} [Semiring R]

/-- The **Newton polytope** of a Laurent polynomial `f ∈ R[σ →₀ ℤ]` in the variables `σ`: the
convex hull in `σ → ℝ` of the exponent vectors of the monomials with nonzero coefficient in
`f`. It is empty exactly when `f = 0`. -/
noncomputable def newtonPolytope (f : R[σ →₀ ℤ]) : Set (σ → ℝ) :=
  convexHull ℝ ((fun d : σ →₀ ℤ ↦ fun i ↦ (d i : ℝ)) '' (f.coeff.support : Set (σ →₀ ℤ)))

/-- The Newton polytope of a Laurent polynomial is the convex hull of its real exponent
vectors. -/
theorem newtonPolytope_def (f : R[σ →₀ ℤ]) :
    newtonPolytope f =
      convexHull ℝ ((fun d : σ →₀ ℤ ↦ fun i ↦ (d i : ℝ)) '' (f.coeff.support : Set (σ →₀ ℤ))) :=
  (rfl)

/-- The Newton polytope of a Laurent polynomial is convex. -/
theorem convex_newtonPolytope (f : R[σ →₀ ℤ]) : Convex ℝ (newtonPolytope f) :=
  convex_convexHull ℝ _

/-- The Newton polytope of the zero Laurent polynomial is empty. -/
@[simp]
theorem newtonPolytope_zero : newtonPolytope (0 : R[σ →₀ ℤ]) = ∅ := by
  simp [newtonPolytope]

/-- **The easy half of Ostrowski's theorem** for Laurent polynomials: over every semiring, the
Newton polytope of a product is contained in the Minkowski sum of those of the factors. -/
theorem newtonPolytope_mul_subset (f g : R[σ →₀ ℤ]) :
    newtonPolytope (f * g) ⊆ newtonPolytope f + newtonPolytope g := by
  classical
  let e : (σ →₀ ℤ) →+ (σ → ℝ) :=
    { toFun := fun d i ↦ (d i : ℝ)
      map_zero' := by ext; simp
      map_add' := fun d d' ↦ by ext; simp }
  have h : ((fun d : σ →₀ ℤ ↦ fun i ↦ (d i : ℝ)) '' ((f * g).coeff.support : Set (σ →₀ ℤ))) ⊆
      e '' (f.coeff.support : Set (σ →₀ ℤ)) + e '' (g.coeff.support : Set (σ →₀ ℤ)) := by
    rw [← Set.image_add, ← Finset.coe_add]
    exact Set.image_mono
      (Finset.coe_subset.mpr (_root_.AddMonoidAlgebra.support_coeff_mul_subset f g))
  refine (convexHull_mono h).trans ?_
  rw [convexHull_add]
  (rfl)

/-- **Ostrowski's theorem on Newton polytopes** for Laurent polynomials: over a semiring without
zero divisors, the Newton polytope of a product of two Laurent polynomials in several variables
is the Minkowski sum of the Newton polytopes of the factors. Schinzel, Theorem 18, p. 89. -/
theorem newtonPolytope_mul [NoZeroDivisors R] (f g : R[σ →₀ ℤ]) :
    newtonPolytope (f * g) = newtonPolytope f + newtonPolytope g := by
  sorry

end AddMonoidAlgebra

end POLY
