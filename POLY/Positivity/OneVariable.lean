/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import POLY.Positivity.Basic

/-!
# Nonnegative polynomials in one variable

Over a real closed field `R` a polynomial `f ∈ R[x]` is nonnegative on `R` if and only if it is
zero or has positive leading coefficient and only real roots of even multiplicity, if and only
if it is a sum of two squares in `R[x]` (synopsis item 15.1). Consequently every sum of squares
in `R[x]`, and in the field of rational functions `R(x)`, is a sum of two squares.

The proof of `(ii) ⇒ (iii)` factors `f` as its leading coefficient times squares of linear
factors and monic irreducible quadratics `(x - c)² + d²`, using that irreducible polynomials
over a real closed field have degree at most two (TauCeti's
`Polynomial.natDegree_le_two_of_irreducible`), and multiplies with the two-square identity
`sq_add_sq_mul_sq_add_sq`.

## Main results

* `POLY.Polynomial.tfae_nonneg`: the three equivalent conditions.
* `POLY.Polynomial.exists_eq_sq_add_sq_of_isSumSq`: sums of squares in `R[x]` are sums of two
  squares.
* `POLY.RatFunc.exists_eq_sq_add_sq_of_isSumSq`: the same in `R(x)`.

## References

* M. Marshall, *Positive Polynomials and Sums of Squares*, Proposition 1.2.1, p. 4.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Example 6.4.2, p. 114.
-/

public section

open Polynomial

namespace POLY

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Polynomial

/-- A sum of two squares of polynomials is nonnegative everywhere. -/
theorem nonneg_eval_of_eq_sq_add_sq {f g h : R[X]} (hf : f = g ^ 2 + h ^ 2) (a : R) :
    0 ≤ f.eval a := by
  rw [hf, eval_add, eval_pow, eval_pow]
  positivity

variable [IsRealClosed R]

/-- **Nonnegative polynomials in one variable.** For `f ∈ R[x]` over a real closed field the
following are equivalent: (i) `f(a) ≥ 0` for all `a ∈ R`; (ii) `f = 0`, or the leading
coefficient of `f` is positive and every root of `f` in `R` has even multiplicity; (iii)
`f = g² + h²` for some `g, h ∈ R[x]` (Marshall, Proposition 1.2.1, p. 4). -/
theorem tfae_nonneg (f : R[X]) :
    List.TFAE [∀ a, 0 ≤ f.eval a,
      f = 0 ∨ (0 < f.leadingCoeff ∧ ∀ a, Even (f.rootMultiplicity a)),
      ∃ g h : R[X], f = g ^ 2 + h ^ 2] := by
  tfae_have 3 → 1 := fun ⟨g, h, hf⟩ => nonneg_eval_of_eq_sq_add_sq hf
  tfae_have 1 → 2 := sorry
  tfae_have 2 → 3 := sorry
  tfae_finish

/-- Over a real closed field, every sum of squares in `R[x]` is a sum of two squares
(Bochnak–Coste–Roy, Example 6.4.2, p. 114). -/
theorem exists_eq_sq_add_sq_of_isSumSq {f : R[X]} (hf : IsSumSq f) :
    ∃ g h : R[X], f = g ^ 2 + h ^ 2 :=
  (tfae_nonneg f).out 1 3 |>.mp fun a => (IsSumSq.map (evalRingHom a) hf).nonneg

end Polynomial

namespace RatFunc

variable [IsRealClosed R]

/-- Over a real closed field, every sum of squares in the field `R(x)` of rational functions is
a sum of two squares (Bochnak–Coste–Roy, Example 6.4.2, p. 114). -/
theorem exists_eq_sq_add_sq_of_isSumSq {r : RatFunc R} (hr : IsSumSq r) :
    ∃ g h : RatFunc R, r = g ^ 2 + h ^ 2 := by
  sorry

end RatFunc

end POLY
