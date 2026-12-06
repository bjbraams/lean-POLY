/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Newton interpolation and divided differences

Let `F` be a field, `a : ℕ → F` a sequence of nodes and `b : ℕ → F` a sequence of values. The
divided differences are defined by `[aᵢ] = bᵢ` and
`[aᵢ, …, aᵢ₊ₖ₊₁] = ([aᵢ₊₁, …, aᵢ₊ₖ₊₁] - [aᵢ, …, aᵢ₊ₖ]) / (aᵢ₊ₖ₊₁ - aᵢ)`.
If the nodes `a₀, …, aₙ` are distinct, then the interpolating polynomial of degree at most `n`
(Mathlib's `Lagrange.interpolate`) has Newton's form
`f = ∑_{k ≤ n} [a₀, …, aₖ] (X - a₀) ⋯ (X - aₖ₋₁)`,
in which the products are Mathlib's nodal polynomials `Lagrange.nodal (Finset.range k) a`.
This is synopsis item 1.8 (Newton's form).

## Main definitions

* `POLY.Lagrange.dividedDifference a b i k`: the divided difference `[aᵢ, …, aᵢ₊ₖ]`.

## Main results

* `POLY.Lagrange.coeff_interpolate_Ico`: the coefficient of `Xᵏ` in the interpolant on the
  nodes `aᵢ, …, aᵢ₊ₖ` is `[aᵢ, …, aᵢ₊ₖ]`.
* `POLY.Lagrange.interpolate_eq_sum_dividedDifference_mul_nodal`: Newton's form of the
  interpolating polynomial.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Exercise 5.11, p. 134.
* V. V. Prasolov, *Polynomials*, p. 135 (equally spaced nodes).
-/

public section

open Polynomial Finset

namespace POLY

namespace Lagrange

variable {F : Type*} [Field F]

/-- The **divided difference** `[aᵢ, …, aᵢ₊ₖ]` of the values `b` at the nodes `a`, defined by
`[aᵢ] = bᵢ` and `[aᵢ, …, aᵢ₊ₖ₊₁] = ([aᵢ₊₁, …, aᵢ₊ₖ₊₁] - [aᵢ, …, aᵢ₊ₖ]) / (aᵢ₊ₖ₊₁ - aᵢ)`.
If two of the nodes coincide the denominator may vanish, and then Lean's convention `x / 0 = 0`
applies. -/
def dividedDifference (a b : ℕ → F) : ℕ → ℕ → F
  | i, 0 => b i
  | i, k + 1 =>
    (dividedDifference a b (i + 1) k - dividedDifference a b i k) / (a (i + k + 1) - a i)

/-- The divided difference on a single node is the value at that node. -/
@[simp]
theorem dividedDifference_zero (a b : ℕ → F) (i : ℕ) : dividedDifference a b i 0 = b i := by
  rw [dividedDifference]

/-- The recursion for divided differences. -/
theorem dividedDifference_succ (a b : ℕ → F) (i k : ℕ) :
    dividedDifference a b i (k + 1) =
      (dividedDifference a b (i + 1) k - dividedDifference a b i k) / (a (i + k + 1) - a i) := by
  rw [dividedDifference]

/-- The divided difference on two nodes is the slope `(bᵢ₊₁ - bᵢ) / (aᵢ₊₁ - aᵢ)`. -/
theorem dividedDifference_one (a b : ℕ → F) (i : ℕ) :
    dividedDifference a b i 1 = (b (i + 1) - b i) / (a (i + 1) - a i) := by
  simp [dividedDifference_succ]

/-- Divided differences are linear in the values: they commute with scaling. -/
theorem dividedDifference_smul (a b : ℕ → F) (c : F) (i k : ℕ) :
    dividedDifference a (c • b) i k = c * dividedDifference a b i k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => simp only [dividedDifference_succ, ih, ← mul_sub, mul_div_assoc]

/-- Divided differences are additive in the values. -/
theorem dividedDifference_add (a b b' : ℕ → F) (i k : ℕ) :
    dividedDifference a (b + b') i k = dividedDifference a b i k + dividedDifference a b' i k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    simp only [dividedDifference_succ, ih, ← add_div]
    ring_nf

/-- Let the nodes `aᵢ, …, aᵢ₊ₖ` be distinct. The coefficient of `Xᵏ` in the interpolating
polynomial of degree at most `k` through `(aⱼ, bⱼ)`, `i ≤ j ≤ i + k`, is the divided difference
`[aᵢ, …, aᵢ₊ₖ]`. (von zur Gathen–Gerhard, Exercise 5.11, p. 134.) -/
theorem coeff_interpolate_Ico (a b : ℕ → F) (i k : ℕ)
    (ha : Set.InjOn a (Finset.Ico i (i + k + 1))) :
    (_root_.Lagrange.interpolate (Finset.Ico i (i + k + 1)) a b).coeff k =
      dividedDifference a b i k := by
  sorry

/-- **Newton's interpolation formula.** Let `a₀, …, aₙ` be distinct elements of a field and
`b₀, …, bₙ` arbitrary. The unique polynomial of degree at most `n` with `f(aᵢ) = bᵢ` for
`i ≤ n` is `∑_{k ≤ n} [a₀, …, aₖ] (X - a₀) ⋯ (X - aₖ₋₁)`.
(von zur Gathen–Gerhard, Exercise 5.11, p. 134; Prasolov, p. 135, for equally spaced
nodes.) -/
theorem interpolate_eq_sum_dividedDifference_mul_nodal (a b : ℕ → F) (n : ℕ)
    (ha : Set.InjOn a (Finset.range (n + 1))) :
    _root_.Lagrange.interpolate (Finset.range (n + 1)) a b =
      ∑ k ∈ Finset.range (n + 1),
        C (dividedDifference a b 0 k) * _root_.Lagrange.nodal (Finset.range k) a := by
  sorry

end Lagrange

end POLY
