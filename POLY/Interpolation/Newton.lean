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

/-- If `P` has degree at most `k`, the coefficient of `Xᵏ⁺¹` in `P · (X - y) / (x - y)` is
`coeff P k / (x - y)`. -/
theorem coeff_mul_basisDivisor {P : F[X]} {k : ℕ} (hP : P.degree < (k + 1 : ℕ)) (x y : F) :
    (P * _root_.Lagrange.basisDivisor x y).coeff (k + 1) = (x - y)⁻¹ * P.coeff k := by
  rw [_root_.Lagrange.basisDivisor, mul_left_comm, coeff_C_mul, coeff_mul_X_sub_C,
    coeff_eq_zero_of_degree_lt hP, zero_mul, sub_zero]

/-- The interpolant on the `k + 1` nodes `aᵢ, …, aᵢ₊ₖ` has degree at most `k`. -/
theorem degree_interpolate_Ico_lt (a b : ℕ → F) {i k : ℕ}
    (ha : Set.InjOn a (Finset.Ico i (i + k + 1))) :
    (_root_.Lagrange.interpolate (Finset.Ico i (i + k + 1)) a b).degree < (k + 1 : ℕ) := by
  have h := _root_.Lagrange.degree_interpolate_lt (r := b) ha
  rwa [Nat.card_Ico, add_assoc, Nat.add_sub_cancel_left] at h

/-- Let the nodes `aᵢ, …, aᵢ₊ₖ` be distinct. The coefficient of `Xᵏ` in the interpolating
polynomial of degree at most `k` through `(aⱼ, bⱼ)`, `i ≤ j ≤ i + k`, is the divided difference
`[aᵢ, …, aᵢ₊ₖ]`. (von zur Gathen–Gerhard, Exercise 5.11, p. 134.) -/
theorem coeff_interpolate_Ico (a b : ℕ → F) (i k : ℕ)
    (ha : Set.InjOn a (Finset.Ico i (i + k + 1))) :
    (_root_.Lagrange.interpolate (Finset.Ico i (i + k + 1)) a b).coeff k =
      dividedDifference a b i k := by
  induction k generalizing i with
  | zero => simp [Finset.Ico_add_one_right_eq_Icc]
  | succ k ih =>
    have hi : i ∈ Finset.Ico i (i + (k + 1) + 1) := by simp
    have hj : i + k + 1 ∈ Finset.Ico i (i + (k + 1) + 1) := by simp only [Finset.mem_Ico]; omega
    have hne : a (i + k + 1) - a i ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by have := ha (by simpa using hj) (by simp) h; omega
    have h0 : (Finset.Ico i (i + (k + 1) + 1)).erase (i + k + 1) = Finset.Ico i (i + k + 1) := by
      ext; simp; omega
    have h1 : (Finset.Ico i (i + (k + 1) + 1)).erase i = Finset.Ico (i + 1) (i + 1 + k + 1) := by
      ext; simp; omega
    have ha0 : Set.InjOn a (Finset.Ico i (i + k + 1)) :=
      ha.mono (Finset.coe_subset.mpr (Finset.Ico_subset_Ico le_rfl (by omega)))
    have ha1 : Set.InjOn a (Finset.Ico (i + 1) (i + 1 + k + 1)) :=
      ha.mono (Finset.coe_subset.mpr (Finset.Ico_subset_Ico (by omega) (by omega)))
    rw [_root_.Lagrange.interpolate_eq_add_interpolate_erase b ha hi hj (by omega), h0, h1,
      coeff_add, coeff_mul_basisDivisor (degree_interpolate_Ico_lt a b ha0),
      coeff_mul_basisDivisor (degree_interpolate_Ico_lt a b ha1), ih i ha0, ih (i + 1) ha1,
      dividedDifference_succ, ← neg_sub (a i), inv_neg]
    field_simp
    ring

/-- Let `a₀, …, aₙ₊₁` be distinct. Subtracting `[a₀, …, aₙ₊₁] (X - a₀) ⋯ (X - aₙ)` from the
interpolant on `a₀, …, aₙ₊₁` gives the interpolant on `a₀, …, aₙ`. -/
theorem interpolate_sub_nodal_eq (a b : ℕ → F) {n : ℕ}
    (ha : Set.InjOn a (Finset.range (n + 1 + 1))) :
    _root_.Lagrange.interpolate (Finset.range (n + 1 + 1)) a b -
        C (dividedDifference a b 0 (n + 1)) * _root_.Lagrange.nodal (Finset.range (n + 1)) a =
      _root_.Lagrange.interpolate (Finset.range (n + 1)) a b := by
  have hr : Finset.range (n + 1 + 1) = Finset.Ico 0 (0 + (n + 1) + 1) := by
    rw [Finset.range_eq_Ico, zero_add]
  have hN := _root_.Lagrange.nodal_monic (s := Finset.range (n + 1)) (v := a)
  have hNd := _root_.Lagrange.natDegree_nodal (s := Finset.range (n + 1)) (v := a)
  rw [Finset.card_range] at hNd
  have hI := degree_interpolate_Ico_lt a b (hr ▸ ha)
  refine _root_.Lagrange.eq_interpolate_of_eval_eq b
    (ha.mono (Finset.coe_subset.mpr (Finset.range_subset_range.mpr (by omega)))) ?_ ?_
  · rw [Finset.card_range, degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.lt_or_eq with hm | rfl
    · have hm' : ((n + 1 + 1 : ℕ) : WithBot ℕ) ≤ m := by exact_mod_cast hm
      rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_degree_lt ((hr ▸ hI).trans_le hm'),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    · have h1 : (_root_.Lagrange.nodal (Finset.range (n + 1)) a).coeff (n + 1) = 1 :=
        by rw [← hN.coeff_natDegree, hNd]
      rw [coeff_sub, coeff_C_mul, h1, mul_one, hr,
        coeff_interpolate_Ico a b 0 (n + 1) (hr ▸ ha), sub_self]
  · intro j hj
    rw [eval_sub, eval_mul, _root_.Lagrange.eval_nodal_at_node hj, mul_zero, sub_zero,
      _root_.Lagrange.eval_interpolate_at_node b ha (by simp at hj ⊢; omega)]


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
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' : Set.InjOn a (Finset.range (n + 1)) :=
      ha.mono (Finset.coe_subset.mpr (Finset.range_subset_range.mpr (by omega)))
    rw [Finset.sum_range_succ, ← ih ha', ← interpolate_sub_nodal_eq a b ha, sub_add_cancel]

end Lagrange

end POLY
