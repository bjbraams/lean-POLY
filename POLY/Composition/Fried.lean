/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Dickson
public import POLY.Composition.Basic

import Mathlib.Algebra.Ring.GeomSum

/-!
# Fried's theorem on the separated difference

For `f ∈ R[x]` the **separated difference** is the polynomial
`(f(x) - f(y)) / (x - y) ∈ R[x, y]`; it is
`∑ᵢ aᵢ (xⁱ⁻¹ + xⁱ⁻²y + ⋯ + yⁱ⁻¹)` for `f = ∑ᵢ aᵢ xⁱ`. **Fried's theorem** characterizes the
polynomials whose separated difference is absolutely irreducible: for `f ∈ F[x]` of degree
`n ≥ 2` with `char F = 0` or `char F > n`, the following are equivalent:

1. `(f(x) - f(y)) / (x - y)` is irreducible over an algebraic closure of `F`;
2. it is irreducible over `F(ζₙ)`, `ζₙ` a primitive `n`-th root of unity;
3. `f` is indecomposable over `F`, and if `n` is an odd prime then `f` is not of the form
   `α Dₙ(x + b, a) + c` with `α ≠ 0`, where `a = 0` when `n = 3`.

The bivariate polynomial ring is `MvPolynomial (Fin 2) R`, with `x = X 0` and `y = X 1`.

## Main definitions

* `POLY.Polynomial.separatedDifference`: the polynomial `(f(x) - f(y)) / (x - y)`.

## Main results

* `POLY.Polynomial.separatedDifference_mul`: `(x - y) · sd(f) = f(x) - f(y)`.
* `POLY.Polynomial.fried`: Fried's theorem.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 10 (Fried), p. 52, with Definition 4 and Corollary 1, p. 52, and Lemma 1,
  p. 52. Schinzel's theorem covers all tame `f`; the hypothesis on the characteristic here is
  the sufficient condition of Corollary 1.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The **separated difference** `(f(x) - f(y)) / (x - y)` of a polynomial `f = ∑ᵢ aᵢ xⁱ`,
defined as `∑ᵢ aᵢ ∑_{j < i} xʲ y^{i-1-j}` in `R[x, y] = MvPolynomial (Fin 2) R`. -/
noncomputable def separatedDifference (f : R[X]) : MvPolynomial (Fin 2) R :=
  f.sum fun i a ↦
    MvPolynomial.C a * ∑ j ∈ Finset.range i, MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (i - 1 - j)

/-- The defining formula of the separated difference. -/
theorem separatedDifference_def (f : R[X]) :
    separatedDifference f = f.sum fun i a ↦
      MvPolynomial.C a *
        ∑ j ∈ Finset.range i, MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (i - 1 - j) := by
  rw [separatedDifference]

/-- The separated difference is the quotient of `f(x) - f(y)` by `x - y`:
`sd(f) · (x - y) = f(x) - f(y)`. -/
theorem separatedDifference_mul (f : R[X]) :
    separatedDifference f * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      f.eval₂ MvPolynomial.C (MvPolynomial.X 0) - f.eval₂ MvPolynomial.C (MvPolynomial.X 1) := by
  rw [separatedDifference, Polynomial.sum, Finset.sum_mul, eval₂_eq_sum, eval₂_eq_sum,
    Polynomial.sum, Polynomial.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

/-- **Fried's theorem.** Let `f ∈ F[x]` have degree `n ≥ 2`, with `char F = 0` or
`char F > n`, and let `K` be a cyclotomic extension `F(ζₙ)` of `F`. The following are
equivalent (Schinzel, Theorem 10 and Corollary 1, p. 52):
1. the separated difference `(f(x) - f(y)) / (x - y)` is irreducible over an algebraic closure
   of `F`;
2. it is irreducible over `K`;
3. `f` is indecomposable over `F`, and if `n` is an odd prime, then `f` is not of the form
   `α Dₙ(x + b, a) + c` with `α, a, b, c ∈ F`, `α ≠ 0`, and `a = 0` when `n = 3`. -/
theorem fried {F : Type*} [Field F] {f : F[X]} (hf : 2 ≤ f.natDegree)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F)
    (K : Type*) [Field K] [Algebra F K] [IsCyclotomicExtension {f.natDegree} F K] :
    List.TFAE
      [Irreducible ((separatedDifference f).map (algebraMap F (AlgebraicClosure F))),
        Irreducible ((separatedDifference f).map (algebraMap F K)),
        Indecomposable f ∧
          (f.natDegree.Prime → Odd f.natDegree →
            ¬ ∃ α a b c : F, α ≠ 0 ∧ (f.natDegree = 3 → a = 0) ∧
              f = C α * (dickson 1 a f.natDegree).comp (X + C b) + C c)] := by
  sorry

end Polynomial

end POLY
