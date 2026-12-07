/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Ring.Semireal
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import POLY.RealRoots.Normal

import POLY.RealRoots.Descartes
import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Real root isolation: the theorem of three circles and Vincent's theorem

For `f ∈ R[x]` of degree `n` the *Möbius transform* `(γy + δ)ⁿ f((αy + β)/(γy + δ))` is again a
polynomial in `y`. For `a < b` the transform `(1 + y)ⁿ f((a + by)/(1 + y))` maps the roots of `f`
in `(a, b)` to the positive roots, and the number `V_{a,b}(f)` of sign variations of its
coefficients bounds the number of roots of `f` in `(a, b)` (Descartes' bound on an interval;
equivalently, `V_{a,b}(f)` is the number of sign variations of the Bernstein coefficients of `f`
on `[a, b]`). This file states (synopsis item 7.8) that `V_{a,b}(f)` exceeds the number of
roots in `(a, b)` by an even number, the theorem of three circles, its consequence that
`V_{a,b}(f)` counts the roots for short intervals, and the termination of the bisection
(Descartes) method of real root isolation over `ℝ`; and Vincent's theorem (synopsis item 7.9),
on which the continued-fraction method of real root isolation rests.

The complex roots of `f ∈ R[x]` over a real closed field `R` are the roots in
`R[i] = QuadraticAlgebra R (-1) 0`, which TauCeti proves algebraically closed. Running-time
bounds for the two isolation methods (in particular the Uspensky–Akritas bound on the number
of continued-fraction steps) are not formalized.

## Main definitions

* `POLY.Polynomial.mobiusTransform f α β γ δ`: `(γy + δ)ⁿ f((αy + β)/(γy + δ))`.
* `POLY.Polynomial.intervalSignVariations f a b`: the Descartes bound `V_{a,b}(f)`.
* `POLY.Polynomial.diameterDisc a b`: the closed disc in `R[i]` with diameter `[a, b]`.
* `POLY.Polynomial.circumscribedDiscs a b`: the union of the two closed discs whose boundary
  circles circumscribe the two equilateral triangles on `[a, b]`.
* `POLY.Polynomial.mobiusSector a b`: the region of `R[i]` that `x ↦ (x - a)/(b - x)` maps into
  the sector `B` of Basu–Pollack–Roy, Proposition 2.40.
* `POLY.convergentNum`, `POLY.convergentDen`: numerators and denominators of the convergents
  of a simple continued fraction.

## Main results

* `POLY.Polynomial.exists_intervalSignVariations_eq_add_two_mul`: Descartes' bound on an
  interval.
* `POLY.Polynomial.intervalSignVariations_eq_zero_of_diameterDisc`,
  `POLY.Polynomial.intervalSignVariations_eq_one_of_circumscribedDiscs`: the theorem of three
  circles.
* `POLY.Polynomial.intervalSignVariations_eq_countP_not_mem_mobiusSector`: `V_{a,b}(f)` is the
  number of roots outside `mobiusSector a b` when there is at most one.
* `POLY.Polynomial.intervalSignVariations_le_one_of_separated`,
  `POLY.Polynomial.intervalSignVariations_eq_countP_of_separated`: for short intervals
  `V_{a,b}(f) ≤ 1` is the number of roots in `(a, b)`.
* `POLY.Polynomial.exists_forall_intervalSignVariations_le_one`: termination of Descartes'
  method over `ℝ`.
* `POLY.Polynomial.vincent`, `POLY.Polynomial.vincent_countP_le_one`: Vincent's theorem.

## Proofs

The Möbius transform is the evaluation of the homogenization of `f` (TauCeti
`Polynomial.aeval_homogenize_eq_sum` and `homogenize_multiset_prod_X_sub_C`), so its positive
roots correspond to the roots of `f` in `(a, b)`; the interval Descartes bound then follows from
`POLY.Polynomial.exists_signVariations_eq_countP_pos_add_two_mul`.

The theorem of three circles follows Basu–Pollack–Roy, proof of Theorem 10.44. Over the
algebraically closed field `R[i]` the transform is `lc(f) ∏ ((b - x) y + (a - x))`, so its roots
are the images `(x - a)/(b - x)` of the roots `x ≠ b` of `f`. The image lies in the closed left
half-plane iff `x` lies outside the open disc with diameter `[a, b]`, and in the sector `B` iff
`x ∈ mobiusSector a b`, which contains the complement of the two circumscribed discs and the
complement of the disc of radius `|b - a|` about `(a + b)/2`. The sign variations are then
counted by `POLY.Polynomial.signVariations_eq_zero_of_forall_re_nonpos` and
`POLY.Polynomial.signVariations_eq_countP_not_mem_sector` (Propositions 2.39, 2.40 and 2.44).
For Vincent's theorem the transform by consecutive convergents is a rescaled
`(1 + y)ⁿ f((c + dy)/(1 + y))` with `c = pₘ₋₁/qₘ₋₁`, `d = pₘ/qₘ` and `|d - c| = 1/(qₘ qₘ₋₁)`,
which tends to `0`; the bound for short intervals then applies, as in the proof of termination of
the bisection method.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, Propositions 2.39,
  2.40 and 2.44, pp. 47–49, Notation 10.25 and Proposition 10.27, p. 361, Proposition 10.32,
  p. 362, Theorem 10.44, p. 371, Corollary 10.45 and Remark 10.46, pp. 372–373,
  Algorithm 10.5, p. 379.
* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 5.6 (Vincent), pp. 202–204.
* J. M. McNamee, *Numerical Methods for Roots of Polynomials, Part I*, Theorem 3.3.3, p. 56.
-/

public section

open Polynomial

open scoped TauCeti.RealClosure

namespace POLY

namespace Polynomial

section Transform

variable {R : Type*} [CommRing R]

/-- The *Möbius transform* of `f ∈ R[x]` of degree `n` by `(α, β, γ, δ)`: the polynomial
`∑ᵢ fᵢ (αy + β)ⁱ (γy + δ)ⁿ⁻ⁱ`, which equals `(γy + δ)ⁿ f((αy + β)/(γy + δ))` wherever
`γy + δ` is invertible (`eval_mobiusTransform`). -/
noncomputable def mobiusTransform (f : R[X]) (α β γ δ : R) : R[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    C (f.coeff i) * (C α * X + C β) ^ i * (C γ * X + C δ) ^ (f.natDegree - i)

theorem mobiusTransform_def (f : R[X]) (α β γ δ : R) :
    mobiusTransform f α β γ δ = ∑ i ∈ Finset.range (f.natDegree + 1),
      C (f.coeff i) * (C α * X + C β) ^ i * (C γ * X + C δ) ^ (f.natDegree - i) :=
  (rfl)

@[simp]
theorem mobiusTransform_zero (α β γ δ : R) : mobiusTransform 0 α β γ δ = 0 := by
  simp [mobiusTransform_def]

/-- Evaluation of the Möbius transform: `(γx + δ)ⁿ f((αx + β)/(γx + δ))`. -/
theorem eval_mobiusTransform {K : Type*} [Field K] (f : K[X]) (α β γ δ x : K)
    (hx : γ * x + δ ≠ 0) :
    (mobiusTransform f α β γ δ).eval x =
      (γ * x + δ) ^ f.natDegree * f.eval ((α * x + β) / (γ * x + δ)) := by
  rw [mobiusTransform_def, eval_finsetSum, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rw [← pow_mul_pow_sub (γ * x + δ) hi, div_pow]
  have : (γ * x + δ) ^ i ≠ 0 := pow_ne_zero _ hx
  calc _ = f.coeff i * (α * x + β) ^ i * (γ * x + δ) ^ (f.natDegree - i) *
        ((γ * x + δ) ^ i / (γ * x + δ) ^ i) := by rw [div_self this, mul_one]
    _ = _ := by ring

/-- The Möbius transform is the binary form `Yⁿ f(X/Y)`, Mathlib's `Polynomial.homogenize`, of
degree `n = natDegree f`, evaluated at `(αy + β, γy + δ)`. -/
theorem mobiusTransform_eq_aeval_homogenize (f : R[X]) (α β γ δ : R) :
    mobiusTransform f α β γ δ =
      MvPolynomial.aeval ![C α * X + C β, C γ * X + C δ] (f.homogenize f.natDegree) := by
  rw [mobiusTransform_def, aeval_homogenize_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Polynomial.algebraMap_eq, mul_assoc]

variable [LinearOrder R]

/-- The *Descartes bound* `V_{a,b}(f)` on the interval `(a, b)`: the number of sign variations
of the coefficients of `(1 + y)ⁿ f((a + by)/(1 + y))`, `n = natDegree f`. Equivalently, it is the
number of sign variations of the coefficients of `f` in the Bernstein basis of `[a, b]`
(Basu–Pollack–Roy, Proposition 10.32, p. 362). -/
noncomputable def intervalSignVariations (f : R[X]) (a b : R) : ℕ :=
  (mobiusTransform f b a 1 1).signVariations

theorem intervalSignVariations_def (f : R[X]) (a b : R) :
    intervalSignVariations f a b = (mobiusTransform f b a 1 1).signVariations :=
  (rfl)

omit [LinearOrder R] in
/-- The Möbius transform commutes with an injective ring homomorphism. -/
theorem mobiusTransform_map {S : Type*} [CommRing S] (φ : R →+* S) (hφ : Function.Injective φ)
    (f : R[X]) (α β γ δ : R) :
    (mobiusTransform f α β γ δ).map φ = mobiusTransform (f.map φ) (φ α) (φ β) (φ γ) (φ δ) := by
  simp only [mobiusTransform_def, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, map_C, map_X, natDegree_map_eq_of_injective hφ, coeff_map]

end Transform

/-- **Rescaling the Möbius transform.** For `γ, δ ≠ 0`,
`(γy + δ)ⁿ f((αy + β)/(γy + δ)) = δⁿ (1 + λy)ⁿ f((β/δ + (α/γ) λy)/(1 + λy))` with `λ = γ/δ`. -/
theorem mobiusTransform_eq_C_mul_comp {K : Type*} [Field K] (f : K[X]) (α β : K) {γ δ : K}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    mobiusTransform f α β γ δ =
      C (δ ^ f.natDegree) * (mobiusTransform f (α / γ) (β / δ) 1 1).comp (C (γ / δ) * X) := by
  have e1 : C δ * (C (α / γ) * (C (γ / δ) * X) + C (β / δ)) = C α * X + C β := by
    have h1 : δ * (α / γ) * (γ / δ) = α := by field_simp
    have h2 : δ * (β / δ) = β := by field_simp
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul, h1, h2]
  have e2 : C δ * (C 1 * (C (γ / δ) * X) + C 1) = C γ * X + C δ := by
    rw [C_1, one_mul, mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hδ]
  rw [mobiusTransform_def, mobiusTransform_def, sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [mul_comp, pow_comp, add_comp, C_comp, X_comp]
  rw [← e1, ← e2, mul_pow, mul_pow, ← pow_mul_pow_sub δ hi, C_mul, map_pow, map_pow]
  ring

/-- Rescaling the variable by `λ > 0` and multiplying by `c ≠ 0` keeps the sign variations. -/
theorem signVariations_C_mul_comp_C_mul_X {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (p : R[X]) {c l : R} (hc : c ≠ 0) (hl : 0 < l) :
    (C c * p.comp (C l * X)).signVariations = p.signVariations := by
  rw [signVariations_C_mul _ hc]
  by_cases hp : p = 0
  · simp [hp]
  have hdeg : (p.comp (C l * X)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ hl.ne', mul_one]
  have hne : p.comp (C l * X) ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff p.natDegree) h
    simp only [comp_C_mul_X_coeff, coeff_zero] at this
    exact (mul_ne_zero (leadingCoeff_ne_zero.2 hp) (pow_ne_zero _ hl.ne')) this
  rw [signVariations, signVariations, coeffList_of_ne_zero hne, coeffList_of_ne_zero hp, hdeg]
  refine List.signVariations_congr ?_
  simp only [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [comp_C_mul_X_coeff, sign_mul, sign_pow, sign_pos hl]

section AlgClosed

variable {K : Type*} [Field K]

/-- The factor `(b - x) y + (a - x)` of the Möbius transform is nonzero for `a ≠ b`. -/
theorem mobiusFactor_ne_zero {a b : K} (hab : a ≠ b) (x : K) : C (b - x) * X + C (a - x) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : K[X] => p.coeff 1) h
  have h0 := congrArg (fun p : K[X] => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, coeff_zero, coeff_X_zero] at h1 h0
  simp only [mul_one, one_ne_zero, ↓reduceIte, add_zero, mul_zero, zero_add] at h1 h0
  exact hab (by linear_combination h0 - h1)

/-- The roots of a product of factors `(b - x) y + (a - x)`: each `x ≠ b` contributes the root
`(x - a)/(b - x)`. -/
theorem countP_roots_prod_mobiusFactor [DecidableEq K] (p : K → Prop) [DecidablePred p] {a b : K}
    (hab : a ≠ b) (s : Multiset K) :
    (s.map fun x => C (b - x) * X + C (a - x)).prod.roots.countP p =
      s.countP (fun x => x ≠ b ∧ p ((x - a) / (b - x))) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hprod : (s.map fun x => C (b - x) * X + C (a - x)).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h => by
        obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 h
        exact mobiusFactor_ne_zero hab y hy
    rw [Multiset.map_cons, Multiset.prod_cons, roots_mul (mul_ne_zero
      (mobiusFactor_ne_zero hab x) hprod), Multiset.countP_add, ih, Multiset.countP_cons]
    by_cases hxb : x = b
    · subst hxb
      rw [sub_self, map_zero, zero_mul, zero_add, roots_C]
      simp
    · have hbx : b - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxb)
      have : C (b - x) * X + C (a - x) = C (b - x) * (X - C ((x - a) / (b - x))) := by
        rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hbx]
        simp only [map_sub]
        ring
      rw [this, roots_C_mul _ hbx, roots_X_sub_C, ← Multiset.cons_zero, Multiset.countP_cons,
        Multiset.countP_zero, zero_add]
      simp only [hxb, ne_eq, not_false_eq_true, true_and]
      exact add_comm _ _

/-- **The Möbius transform over an algebraically closed field.** `(1 + y)ⁿ f((a + by)/(1 + y))`
is `lc(f) ∏ ((b - x) y + (a - x))`, the product over the roots `x` of `f` counted with
multiplicity. -/
theorem mobiusTransform_eq_C_mul_prod [IsAlgClosed K] (f : K[X]) (a b : K) :
    mobiusTransform f b a 1 1 =
      C f.leadingCoeff * (f.roots.map fun x => C (b - x) * X + C (a - x)).prod := by
  have hn : f.natDegree = Multiset.card f.roots := IsAlgClosed.card_roots_eq_natDegree.symm
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := f))
  generalize f.roots = s at hn hf ⊢
  generalize f.leadingCoeff = c at hf ⊢
  rw [mobiusTransform_eq_aeval_homogenize, hn, ← hf, homogenize_C_mul,
    homogenize_multiset_prod_X_sub_C, map_mul, MvPolynomial.aeval_C, map_multiset_prod,
    Multiset.map_map, Polynomial.algebraMap_eq]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp [map_sub]
  ring

end AlgClosed

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R]

/-- The closed disc in `R[i]` with diameter `[a, b]`: the points `z` with
`|z - (a + b)/2| ≤ (b - a)/2`. -/
def diameterDisc (a b : R) : Set (QuadraticAlgebra R (-1) 0) :=
  {z | (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 ≤ ((b - a) / 2) ^ 2}

theorem mem_diameterDisc {a b : R} {z : QuadraticAlgebra R (-1) 0} :
    z ∈ diameterDisc a b ↔ (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 ≤ ((b - a) / 2) ^ 2 :=
  Iff.rfl

/-- The union of the two closed discs in `R[i]` of radius `(b - a)/√3` centred at
`(a + b)/2 ± (b - a)/(2√3) i`, whose boundary circles circumscribe the two equilateral
triangles on `[a, b]`. Here `√3` is the positive `s` with `s² = 3`; the set is empty if `3` has
no square root in `R`. -/
def circumscribedDiscs (a b : R) : Set (QuadraticAlgebra R (-1) 0) :=
  {z | ∃ s : R, 0 < s ∧ s ^ 2 = 3 ∧
    ((z.re - (a + b) / 2) ^ 2 + (z.im - (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3 ∨
      (z.re - (a + b) / 2) ^ 2 + (z.im + (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3)}

theorem mem_circumscribedDiscs {a b : R} {z : QuadraticAlgebra R (-1) 0} :
    z ∈ circumscribedDiscs a b ↔ ∃ s : R, 0 < s ∧ s ^ 2 = 3 ∧
      ((z.re - (a + b) / 2) ^ 2 + (z.im - (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3 ∨
        (z.re - (a + b) / 2) ^ 2 + (z.im + (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3) :=
  Iff.rfl

variable [IsStrictOrderedRing R]

/-- The linear factor `(b - r) y + (a - r)` of the Möbius transform has a positive root if and
only if `a < r < b`. -/
theorem countP_pos_roots_linear {a b : R} (hab : a < b) (r : R) :
    (C (b - r) * X + C (a - r)).roots.countP (0 < ·) = if a < r ∧ r < b then 1 else 0 := by
  by_cases hrb : r = b
  · subst hrb
    rw [sub_self, map_zero, zero_mul, zero_add, roots_C]
    simp
  · have hbr : b - r ≠ 0 := sub_ne_zero.2 (Ne.symm hrb)
    have : C (b - r) * X + C (a - r) = C (b - r) * (X - C ((r - a) / (b - r))) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hbr]
      simp only [map_sub]
      ring
    have key : 0 < (r - a) / (b - r) ↔ a < r ∧ r < b := by
      refine ⟨fun h => ?_, fun h => div_pos (sub_pos.2 h.1) (sub_pos.2 h.2)⟩
      rcases div_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨sub_pos.1 h1, sub_pos.1 h2⟩
      · exact absurd (hab.trans (sub_neg.1 h2)) (not_lt.2 (sub_neg.1 h1).le)
    rw [this, roots_C_mul _ hbr, roots_X_sub_C, ← Multiset.cons_zero, Multiset.countP_cons,
      Multiset.countP_zero, zero_add]
    exact if_congr key rfl rfl

/-- The linear factor `(b - r) y + (a - r)` is nonzero for `a < b`. -/
theorem linear_ne_zero {a b : R} (hab : a < b) (r : R) : C (b - r) * X + C (a - r) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : R[X] => p.coeff 1) h
  have h0 := congrArg (fun p : R[X] => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, coeff_zero, coeff_X_zero] at h1 h0
  simp at h1 h0
  linarith

/-- The product of the linear factors `(b - r) y + (a - r)` is nonzero for `a < b`. -/
theorem prod_linear_ne_zero {a b : R} (hab : a < b) (s : Multiset R) :
    (s.map fun r => C (b - r) * X + C (a - r)).prod ≠ 0 :=
  Multiset.prod_ne_zero fun h => by
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 h
    exact linear_ne_zero hab x hx

/-- The positive roots of a product of linear factors `(b - r) y + (a - r)`. -/
theorem countP_pos_roots_prod_linear {a b : R} (hab : a < b) (s : Multiset R) :
    (s.map fun r => C (b - r) * X + C (a - r)).prod.roots.countP (0 < ·) =
      s.countP (fun r => a < r ∧ r < b) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      roots_mul (mul_ne_zero (linear_ne_zero hab r) (prod_linear_ne_zero hab s)),
      Multiset.countP_add, ih, countP_pos_roots_linear hab, Multiset.countP_cons]
    split <;> omega

/-- **Roots of the Möbius transform.** For `a < b`, the positive roots of
`(1 + y)ⁿ f((a + by)/(1 + y))`, counted with multiplicity, correspond to the roots of `f` in
`(a, b)`. -/
theorem countP_pos_roots_mobiusTransform (f : R[X]) {a b : R} (hab : a < b) :
    (mobiusTransform f b a 1 1).roots.countP (0 < ·) =
      f.roots.countP (fun x => a < x ∧ x < b) := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨q, hq, hdeg, hq0⟩ := exists_prod_multiset_X_sub_C_mul f
  set s := f.roots with hs
  have hqne : q ≠ 0 := by rintro rfl; simp at hq; exact hf hq.symm
  set v : Fin 2 → R[X] := ![C b * X + C a, C 1 * X + C 1]
  set Tq := MvPolynomial.aeval v (q.homogenize q.natDegree)
  have hT : mobiusTransform f b a 1 1 =
      (s.map fun r => C (b - r) * X + C (a - r)).prod * Tq := by
    rw [mobiusTransform_eq_aeval_homogenize, ← hdeg, ← hq,
      homogenize_mul _ _ (natDegree_multiset_prod_X_sub_C_le _) le_rfl, map_mul,
      homogenize_multiset_prod_X_sub_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp [map_sub]
    ring
  have hevq (y : R) (hy : 0 ≤ y) : Tq.eval y ≠ 0 := by
    have hy1 : y + 1 ≠ 0 := by linarith
    have hv : (fun i => aeval y (v i)) = ![b * y + a, y + 1] := by
      funext i
      fin_cases i <;> simp [v]
    have h := aeval_homogenize (le_refl q.natDegree) ![b * y + a, y + 1] (by simpa using hy1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have : Tq.eval y = aeval ((b * y + a) / (y + 1)) q * (y + 1) ^ q.natDegree := by
      rw [← coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, hv, h]
    rw [this]
    refine mul_ne_zero ?_ (pow_ne_zero _ hy1)
    intro h0
    have : (b * y + a) / (y + 1) ∈ q.roots := (mem_roots hqne).2 (by simpa using h0)
    simp [hq0] at this
  have hTq : Tq ≠ 0 := fun h => hevq 0 le_rfl (by simp [h])
  rw [hT, roots_mul (mul_ne_zero (prod_linear_ne_zero hab s) hTq), Multiset.countP_add,
    countP_pos_roots_prod_linear hab, Multiset.countP_eq_zero.2 fun y hy hy0 =>
      hevq y hy0.le ((mem_roots hTq).1 hy), add_zero]

variable [IsRealClosed R]

/-- **Descartes' bound on an interval.** For `a < b` in a real closed field, `V_{a,b}(f)` is the
number of roots of `f` in `(a, b)`, counted with multiplicity, plus a nonnegative even number
(Basu–Pollack–Roy, Proposition 10.27, p. 361). -/
theorem exists_intervalSignVariations_eq_add_two_mul (f : R[X]) {a b : R} (hab : a < b) :
    ∃ k : ℕ, intervalSignVariations f a b =
      f.roots.countP (fun x => a < x ∧ x < b) + 2 * k := by
  rw [intervalSignVariations_def, ← countP_pos_roots_mobiusTransform f hab]
  exact exists_signVariations_eq_countP_pos_add_two_mul _

/-- The closed region of `R[i]` that `x ↦ (x - a)/(b - x)` maps into the sector `B` of
`POLY.Polynomial.sector`: the points `x` with `Q(x) ≥ 0` and `(b - a)² (Im x)² ≤ 3 Q(x)²`, where
`Q(x) = (Re x - a)(Re x - b) + (Im x)²` is nonnegative exactly outside the open disc with diameter
`[a, b]`. For `a < b` it is the complement of the union of the two open discs whose boundary
circles circumscribe the equilateral triangles on `[a, b]`. -/
def mobiusSector (a b : R) : Set (QuadraticAlgebra R (-1) 0) :=
  {x | 0 ≤ (x.re - a) * (x.re - b) + x.im ^ 2 ∧
    (b - a) ^ 2 * x.im ^ 2 ≤ 3 * ((x.re - a) * (x.re - b) + x.im ^ 2) ^ 2}

omit [IsStrictOrderedRing R] [IsRealClosed R] in
theorem mem_mobiusSector {a b : R} {x : QuadraticAlgebra R (-1) 0} :
    x ∈ mobiusSector a b ↔ 0 ≤ (x.re - a) * (x.re - b) + x.im ^ 2 ∧
      (b - a) ^ 2 * x.im ^ 2 ≤ 3 * ((x.re - a) * (x.re - b) + x.im ^ 2) ^ 2 :=
  Iff.rfl

/-- Real and imaginary parts of `(x - a)/(b - x)`, scaled by `|b - x|²`. -/
theorem re_im_div_mul_normSq {a b : R} {x : QuadraticAlgebra R (-1) 0}
    (hx : x ≠ algebraMap R (QuadraticAlgebra R (-1) 0) b) :
    0 < (b - x.re) ^ 2 + x.im ^ 2 ∧
    ((x - algebraMap R _ a) / (algebraMap R _ b - x)).re * ((b - x.re) ^ 2 + x.im ^ 2) =
      -((x.re - a) * (x.re - b) + x.im ^ 2) ∧
    ((x - algebraMap R _ a) / (algebraMap R _ b - x)).im * ((b - x.re) ^ 2 + x.im ^ 2) =
      (b - a) * x.im := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  have hw : ι b - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  set y := (x - ι a) / (ι b - x)
  have hy : y * (ι b - x) = x - ι a := div_mul_cancel₀ _ hw
  have hre := congrArg QuadraticAlgebra.re hy
  have him := congrArg QuadraticAlgebra.im hy
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub, ι, QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_C,
    QuadraticAlgebra.im_C] at hre him
  refine ⟨lt_of_le_of_ne (by positivity) fun h => hx ?_, ?_, ?_⟩
  rotate_left
  · linear_combination (b - x.re) * hre - x.im * him
  · linear_combination x.im * hre + (b - x.re) * him
  have h1 : b - x.re = 0 := by nlinarith [sq_nonneg (b - x.re), sq_nonneg x.im]
  have h2 : x.im = 0 := by nlinarith [sq_nonneg (b - x.re), sq_nonneg x.im]
  exact QuadraticAlgebra.ext (by simp [ι]; linarith) (by simp [ι, h2])

/-- `(x - a)/(b - x)` has nonpositive real part iff `x` lies outside the open disc with diameter
`[a, b]`. -/
theorem re_div_nonpos_iff {a b : R} {x : QuadraticAlgebra R (-1) 0}
    (hx : x ≠ algebraMap R (QuadraticAlgebra R (-1) 0) b) :
    ((x - algebraMap R _ a) / (algebraMap R _ b - x)).re ≤ 0 ↔
      0 ≤ (x.re - a) * (x.re - b) + x.im ^ 2 := by
  obtain ⟨hN, hre, -⟩ := re_im_div_mul_normSq (a := a) hx
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra h'
    nlinarith

/-- `(x - a)/(b - x)` lies in the sector `B` iff `x` lies in `mobiusSector a b`. -/
theorem div_mem_sector_iff {a b : R} {x : QuadraticAlgebra R (-1) 0}
    (hx : x ≠ algebraMap R (QuadraticAlgebra R (-1) 0) b) :
    (x - algebraMap R _ a) / (algebraMap R _ b - x) ∈ sector ↔ x ∈ mobiusSector a b := by
  obtain ⟨hN, hre, him⟩ := re_im_div_mul_normSq (a := a) hx
  rw [mem_sector, mem_mobiusSector, ← re_div_nonpos_iff hx]
  refine and_congr_right fun _ => ?_
  set y := (x - algebraMap R _ a) / (algebraMap R _ b - x)
  set N := (b - x.re) ^ 2 + x.im ^ 2
  rw [← mul_le_mul_iff_of_pos_right (pow_pos hN 2)]
  have e1 : y.im ^ 2 * N ^ 2 = (b - a) ^ 2 * x.im ^ 2 := by rw [← mul_pow, him]; ring
  have e2 : 3 * y.re ^ 2 * N ^ 2 = 3 * ((x.re - a) * (x.re - b) + x.im ^ 2) ^ 2 := by
    rw [mul_assoc, ← mul_pow, hre]; ring
  rw [e1, e2]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The Möbius transform of a nonzero polynomial is nonzero for `a ≠ b`. -/
theorem mobiusTransform_ne_zero {f : R[X]} (hf : f ≠ 0) {a b : R} (hab : a ≠ b) :
    mobiusTransform f b a 1 1 ≠ 0 := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  intro h
  have := congrArg (Polynomial.map ι) h
  rw [mobiusTransform_map ι ι.injective, map_one, mobiusTransform_eq_C_mul_prod,
    Polynomial.map_zero] at this
  refine mul_ne_zero (C_ne_zero.2 (leadingCoeff_ne_zero.2 (Polynomial.map_ne_zero hf)))
    (Multiset.prod_ne_zero fun h0 => ?_) this
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 h0
  exact mobiusFactor_ne_zero (ι.injective.ne hab) y hy

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- **Roots of the Möbius transform in `R[i]`.** The roots of `(1 + y)ⁿ f((a + by)/(1 + y))` in
`R[i]` are the `(x - a)/(b - x)` for the roots `x ≠ b` of `f` in `R[i]`. -/
theorem countP_roots_map_mobiusTransform (p : QuadraticAlgebra R (-1) 0 → Prop)
    [DecidablePred p] [DecidableEq (QuadraticAlgebra R (-1) 0)] {f : R[X]} (hf : f ≠ 0)
    {a b : R} (hab : a ≠ b) :
    ((mobiusTransform f b a 1 1).map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP p =
      (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP (fun x =>
        x ≠ algebraMap R _ b ∧ p ((x - algebraMap R _ a) / (algebraMap R _ b - x))) := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  rw [mobiusTransform_map ι ι.injective, map_one, mobiusTransform_eq_C_mul_prod,
    roots_C_mul _ (leadingCoeff_ne_zero.2 (Polynomial.map_ne_zero hf)),
    countP_roots_prod_mobiusFactor p (ι.injective.ne hab)]

/-- **No sign variation on an interval.** If every root of `f` in `R[i]` lies outside the open
disc with diameter `[a, b]`, then `V_{a,b}(f) = 0` (Basu–Pollack–Roy, Theorem 10.44, p. 371,
through Proposition 2.39). -/
theorem intervalSignVariations_eq_zero_of_forall_nonneg {f : R[X]} {a b : R} (hab : a ≠ b)
    (h : ∀ x ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots,
      0 ≤ (x.re - a) * (x.re - b) + x.im ^ 2) :
    intervalSignVariations f a b = 0 := by
  classical
  by_cases hf : f = 0
  · simp [hf, intervalSignVariations_def, signVariations_zero]
  rw [intervalSignVariations_def]
  refine signVariations_eq_zero_of_forall_re_nonpos fun y hy => ?_
  by_contra hy'
  have hpos : 0 < ((mobiusTransform f b a 1 1).map
      (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP (fun y => ¬ y.re ≤ 0) :=
    Multiset.countP_pos.2 ⟨y, hy, hy'⟩
  rw [countP_roots_map_mobiusTransform _ hf hab] at hpos
  obtain ⟨x, hx, hxb, hxre⟩ := Multiset.countP_pos.1 hpos
  exact hxre ((re_div_nonpos_iff hxb).2 (h x hx))

open scoped Classical in
/-- **At most one sign variation on an interval.** If all roots of `f` in `R[i]` but at most one,
counted with multiplicity, lie in `mobiusSector a b`, then `V_{a,b}(f)` is the number of roots
outside `mobiusSector a b` (Basu–Pollack–Roy, Theorem 10.44, p. 371, through Propositions 2.40
and 2.44). -/
theorem intervalSignVariations_eq_countP_not_mem_mobiusSector {f : R[X]} {a b : R} (hab : a ≠ b)
    (h : (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP
      (· ∉ mobiusSector a b) ≤ 1) :
    intervalSignVariations f a b =
      (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP (· ∉ mobiusSector a b) := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  by_cases hf : f = 0
  · simp [hf, intervalSignVariations_def, signVariations_zero]
  have key : ((mobiusTransform f b a 1 1).map ι).roots.countP (· ∉ sector) =
      (f.map ι).roots.countP (· ∉ mobiusSector a b) := by
    rw [countP_roots_map_mobiusTransform _ hf hab]
    refine Multiset.countP_congr rfl fun x _ => ?_
    by_cases hxb : x = ι b
    · subst hxb
      simp [ι, mem_mobiusSector]
    · rw [div_mem_sector_iff hxb]
      exact propext ⟨fun h => h.2, fun h => ⟨hxb, h⟩⟩
  rw [intervalSignVariations_def, ← key]
  exact signVariations_eq_countP_not_mem_sector (mobiusTransform_ne_zero hf hab) (key ▸ h)

/-- **Theorem of three circles, first part.** Let `a < b`. If `f` has no root in the closed disc
of `R[i]` with diameter `[a, b]`, then `V_{a,b}(f) = 0` (Basu–Pollack–Roy, Theorem 10.44,
p. 371). -/
theorem intervalSignVariations_eq_zero_of_diameterDisc {f : R[X]} {a b : R} (hab : a < b)
    (h : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∉ diameterDisc a b) :
    intervalSignVariations f a b = 0 := by
  refine intervalSignVariations_eq_zero_of_forall_nonneg hab.ne fun x hx => ?_
  have := h x hx
  rw [mem_diameterDisc, not_le] at this
  linarith

omit [IsRealClosed R] in
/-- The union of the two circumscribed discs is symmetric under conjugation. -/
theorem star_mem_circumscribedDiscs {a b : R} {z : QuadraticAlgebra R (-1) 0}
    (hz : z ∈ circumscribedDiscs a b) : star z ∈ circumscribedDiscs a b := by
  obtain ⟨s, hs, hs3, h⟩ := hz
  refine ⟨s, hs, hs3, ?_⟩
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  rcases h with h | h
  · right; linarith [show (-z.im + (b - a) / (2 * s)) ^ 2 = (z.im - (b - a) / (2 * s)) ^ 2 by ring]
  · left; linarith [show (-z.im - (b - a) / (2 * s)) ^ 2 = (z.im + (b - a) / (2 * s)) ^ 2 by ring]

/-- A point outside the two circumscribed discs lies in `mobiusSector a b`. -/
theorem mem_mobiusSector_of_not_mem_circumscribedDiscs {a b : R} (hab : a < b)
    {x : QuadraticAlgebra R (-1) 0} (hx : x ∉ circumscribedDiscs a b) : x ∈ mobiusSector a b := by
  obtain ⟨s, hs3⟩ := IsRealClosed.exists_eq_pow_of_nonneg (show (0 : R) ≤ 3 by norm_num) two_ne_zero
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs3
  set t := |s|
  have ht : 0 < t := abs_pos.2 hs0
  have ht3 : t ^ 2 = 3 := by rw [sq_abs, hs3]
  simp only [mem_circumscribedDiscs, not_exists, not_and, not_or, not_le] at hx
  obtain ⟨h1, h2⟩ := hx t ht ht3
  set k := (b - a) / (2 * t)
  have hk : b - a = 2 * t * k := by simp only [k]; field_simp
  set Q := (x.re - a) * (x.re - b) + x.im ^ 2
  have hQ1 : Q > 2 * x.im * k := by
    have : (b - a) ^ 2 / 3 = 4 * k ^ 2 := by rw [hk]; field_simp; rw [ht3]; ring
    nlinarith
  have hQ2 : Q > -(2 * x.im * k) := by
    have : (b - a) ^ 2 / 3 = 4 * k ^ 2 := by rw [hk]; field_simp; rw [ht3]; ring
    nlinarith
  refine ⟨by linarith, ?_⟩
  have : (b - a) ^ 2 * x.im ^ 2 = 3 * (2 * x.im * k) ^ 2 := by rw [hk]; ring_nf; rw [ht3]; ring
  rw [this]
  nlinarith

omit [IsRealClosed R] in
/-- A point outside the disc of radius `|b - a|` about `(a + b)/2` lies in
`mobiusSector a b`. -/
theorem mem_mobiusSector_of_le {a b : R} {x : QuadraticAlgebra R (-1) 0}
    (hx : (b - a) ^ 2 ≤ (x.re - (a + b) / 2) ^ 2 + x.im ^ 2) : x ∈ mobiusSector a b := by
  set h := (b - a) / 2
  set p := x.re - (a + b) / 2
  have hQ : (x.re - a) * (x.re - b) + x.im ^ 2 = p ^ 2 + x.im ^ 2 - h ^ 2 := by
    simp only [p, h]; ring
  have hx' : 4 * h ^ 2 ≤ p ^ 2 + x.im ^ 2 := by
    rw [show 4 * h ^ 2 = (b - a) ^ 2 by simp only [h]; ring]
    exact hx
  rw [mem_mobiusSector, hQ, show (b - a) ^ 2 = 4 * h ^ 2 by simp only [h]; ring]
  refine ⟨by nlinarith [sq_nonneg h], ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ p ^ 2 + x.im ^ 2 - 3 * h ^ 2 by nlinarith [sq_nonneg h])
    (show 0 ≤ 3 * (p ^ 2 + x.im ^ 2 - h ^ 2) + 2 * h ^ 2 by nlinarith [sq_nonneg h]),
    mul_nonneg (sq_nonneg h) (sq_nonneg p), sq_nonneg h]

/-- Over a real closed field the roots in `R[i]` of a squarefree polynomial are simple. -/
theorem nodup_roots_map_of_squarefree {f : R[X]} (hf : Squarefree f) :
    (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.Nodup :=
  nodup_roots ((PerfectField.separable_iff_squarefree.2 hf).map)

/-- **Theorem of three circles, second part.** Let `f` be squarefree, `a < b` and
`f(a) f(b) ≠ 0`. If exactly one root of `f` in `R[i]` lies in the union of the two closed discs
of radius `(b - a)/√3` centred at `(a + b)/2 ± (b - a)/(2√3) i`, then `V_{a,b}(f) = 1`
(Basu–Pollack–Roy, Theorem 10.44, p. 371). -/
theorem intervalSignVariations_eq_one_of_circumscribedDiscs {f : R[X]} (hf : Squarefree f)
    {a b : R} (hab : a < b) (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0)
    (h : ∃! z, z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots ∧
      z ∈ circumscribedDiscs a b) :
    intervalSignVariations f a b = 1 := by
  classical
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  obtain ⟨z, ⟨hz, hzD⟩, huniq⟩ := h
  have hf0 : f ≠ 0 := by rintro rfl; simp at ha
  have hfm : f.map ι ≠ 0 := Polynomial.map_ne_zero hf0
  -- the distinguished root is real
  have him : z.im = 0 := by
    have hsz : star z ∈ (f.map ι).roots := by
      rw [mem_roots hfm, IsRoot, eval_map_star, (mem_roots hfm).1 hz, star_zero]
    have := huniq (star z) ⟨hsz, star_mem_circumscribedDiscs hzD⟩
    have := congrArg QuadraticAlgebra.im this
    simp only [QuadraticAlgebra.im_star] at this
    linarith
  have hzx : z = ι z.re := QuadraticAlgebra.ext (by simp [ι]) (by simp [ι, him])
  have hroot : f.IsRoot z.re := by
    have := (mem_roots hfm).1 hz
    rwa [hzx, IsRoot, eval_map, eval₂_at_apply, map_eq_zero_iff _ ι.injective] at this
  -- it lies in `(a, b)`
  have hzab : a ≤ z.re ∧ z.re ≤ b := by
    obtain ⟨s, hs, hs3, hD⟩ := hzD
    have hk : ((b - a) / (2 * s)) ^ 2 = (b - a) ^ 2 / 12 := by
      field_simp; rw [hs3]; ring
    rw [him] at hD
    constructor <;> rcases hD with hD | hD <;> nlinarith
  have hza : z.re ≠ a := fun he => ha (he ▸ hroot)
  have hzb : z.re ≠ b := fun he => hb (he ▸ hroot)
  have hzS : z ∉ mobiusSector a b := by
    rw [mem_mobiusSector, him]
    intro hS
    have : (z.re - a) * (z.re - b) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.2 (lt_of_le_of_ne hzab.1 (Ne.symm hza)))
        (sub_neg.2 (lt_of_le_of_ne hzab.2 hzb))
    linarith [hS.1]
  have hcount : (f.map ι).roots.countP (· ∉ mobiusSector a b) = 1 := by
    rw [← Multiset.count_eq_one_of_mem (nodup_roots_map_of_squarefree hf) hz]
    refine Multiset.countP_congr rfl fun x hx => propext ⟨fun hxS => ?_, fun hxz => hxz ▸ hzS⟩
    by_contra hxz
    exact hxS (mem_mobiusSector_of_not_mem_circumscribedDiscs hab fun hxD =>
      hxz (huniq x ⟨hx, hxD⟩).symm)
  rw [intervalSignVariations_eq_countP_not_mem_mobiusSector hab.ne hcount.le, hcount]

/-- **Descartes' bound for separated roots.** Let `f` be squarefree and `a ≠ b`, and suppose
`2 |b - a|` is smaller than the distance between any two distinct roots of `f` in `R[i]`. Then
`V_{a,b}(f) ≤ 1` (Basu–Pollack–Roy, Remark 10.46, p. 373). -/
theorem intervalSignVariations_le_one_of_separated {f : R[X]} (hf : Squarefree f) {a b : R}
    (hab : a ≠ b)
    (hsep : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots,
      ∀ w ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ≠ w →
        4 * (b - a) ^ 2 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) :
    intervalSignVariations f a b ≤ 1 := by
  classical
  set s := (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots
  have hnd : (s.filter (· ∉ mobiusSector a b)).Nodup :=
    (nodup_roots_map_of_squarefree hf).filter _
  have hle : s.countP (· ∉ mobiusSector a b) ≤ 1 := by
    rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_card_of_nodup hnd]
    refine Finset.card_le_one.2 fun z hz w hw => ?_
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hz hw
    by_contra hzw
    have h1 := hsep z hz.1 w hw.1 hzw
    have hz' : (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 < (b - a) ^ 2 :=
      not_le.1 fun h => hz.2 (mem_mobiusSector_of_le h)
    have hw' : (w.re - (a + b) / 2) ^ 2 + w.im ^ 2 < (b - a) ^ 2 :=
      not_le.1 fun h => hw.2 (mem_mobiusSector_of_le h)
    nlinarith [sq_nonneg (z.re + w.re - (a + b)), sq_nonneg (z.im + w.im)]
  rw [intervalSignVariations_eq_countP_not_mem_mobiusSector hab hle]
  exact hle

/-- **Descartes' bound on short intervals.** Let `f` be squarefree and `a < b`, and suppose
`2(b - a)` is smaller than the distance between any two distinct roots of `f` in `R[i]`. Then
`V_{a,b}(f) ≤ 1` and `V_{a,b}(f)` is the number of roots of `f` in `(a, b)` (Basu–Pollack–Roy,
Corollary 10.45 and Remark 10.46, pp. 372–373). -/
theorem intervalSignVariations_eq_countP_of_separated {f : R[X]} (hf : Squarefree f)
    {a b : R} (hab : a < b)
    (hsep : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots,
      ∀ w ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ≠ w →
        4 * (b - a) ^ 2 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) :
    intervalSignVariations f a b ≤ 1 ∧
      intervalSignVariations f a b = f.roots.countP (fun x => a < x ∧ x < b) := by
  have hle := intervalSignVariations_le_one_of_separated hf hab.ne hsep
  obtain ⟨k, hk⟩ := exists_intervalSignVariations_eq_add_two_mul f hab
  exact ⟨hle, by omega⟩

omit [IsRealClosed R] in
/-- The distinct points of a finite multiset in `R[i]` are uniformly separated. -/
theorem exists_pos_forall_ne_le (s : Multiset (QuadraticAlgebra R (-1) 0)) :
    ∃ ε > 0, ∀ z ∈ s, ∀ w ∈ s, z ≠ w → ε ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  classical
  set d : QuadraticAlgebra R (-1) 0 × QuadraticAlgebra R (-1) 0 → R :=
    fun p => (p.1.re - p.2.re) ^ 2 + (p.1.im - p.2.im) ^ 2
  set P := (s.toFinset ×ˢ s.toFinset).filter (fun p => p.1 ≠ p.2)
  have hP (z w) (hz : z ∈ s) (hw : w ∈ s) (hzw : z ≠ w) : (z, w) ∈ P := by
    simp [P, hz, hw, hzw]
  rcases P.eq_empty_or_nonempty with hPe | hPn
  · exact ⟨1, one_pos, fun z hz w hw hzw => absurd (hP z w hz hw hzw) (by simp [hPe])⟩
  refine ⟨P.inf' hPn d, ?_, fun z hz w hw hzw => Finset.inf'_le d (hP z w hz hw hzw)⟩
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' hPn d
  rw [hpe]
  have hne := (Finset.mem_filter.1 hp).2
  refine lt_of_le_of_ne (by positivity) fun h => hne (QuadraticAlgebra.ext ?_ ?_)
  · nlinarith [sq_nonneg (p.1.re - p.2.re), sq_nonneg (p.1.im - p.2.im)]
  · nlinarith [sq_nonneg (p.1.re - p.2.re), sq_nonneg (p.1.im - p.2.im)]

end RealClosed

/-- **Termination of Descartes' method.** Let `f ∈ ℝ[x]` be squarefree and `a < b`. After
finitely many bisections every subinterval has Descartes bound at most one: there is `N` such
that `V_{c,d}(f) ≤ 1` for each of the `2ᴺ` intervals `[c, d]` of length `(b - a)/2ᴺ`
subdividing `[a, b]`. Starting from the Cauchy interval `(-B, B)`, which contains all real
roots, the bisection method therefore isolates the real roots of `f` in finitely many steps
(Basu–Pollack–Roy, Remark 10.46, p. 373, and Algorithm 10.5, p. 379). -/
theorem exists_forall_intervalSignVariations_le_one {f : ℝ[X]} (hf : Squarefree f) {a b : ℝ}
    (hab : a < b) :
    ∃ N : ℕ, ∀ k < 2 ^ N,
      intervalSignVariations f (a + k * (b - a) / 2 ^ N) (a + (k + 1) * (b - a) / 2 ^ N) ≤ 1 := by
  obtain ⟨ε, hε, hsep⟩ :=
    exists_pos_forall_ne_le (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (4 * (b - a) ^ 2) by positivity)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hN
  have e : 4 * ((b - a) / 2 ^ N) ^ 2 = (1 / 4) ^ N * (4 * (b - a) ^ 2) := by
    rw [div_pow, ← pow_mul, mul_comm N 2, pow_mul, one_div_pow]
    norm_num
    ring
  refine ⟨N, fun k _ => intervalSignVariations_le_one_of_separated hf ?_
    fun z hz w hw hzw => ?_⟩
  · have : 0 < (b - a) / 2 ^ N := by positivity
    have e' : (k + 1) * (b - a) / 2 ^ N - k * (b - a) / 2 ^ N = (b - a) / 2 ^ N := by ring
    intro h
    linarith
  · have hdc : a + (k + 1) * (b - a) / 2 ^ N - (a + k * (b - a) / 2 ^ N) = (b - a) / 2 ^ N := by
      ring
    rw [hdc, e]
    exact hN.trans_le (hsep z hz w hw hzw)

end Polynomial

section ContinuedFraction

/-- The numerators of the convergents of the simple continued fraction `[a₀; a₁, a₂, …]`, shifted
by one: `convergentNum a (m + 1) = pₘ`, with `convergentNum a 0 = p₋₁ = 1`, `p₀ = a₀` and
`pₘ₊₁ = aₘ₊₁ pₘ + pₘ₋₁`. -/
def convergentNum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 0
  | m + 2 => a (m + 1) * convergentNum a (m + 1) + convergentNum a m

/-- The denominators of the convergents of the simple continued fraction `[a₀; a₁, a₂, …]`,
shifted by one: `convergentDen a (m + 1) = qₘ`, with `convergentDen a 0 = q₋₁ = 0`, `q₀ = 1` and
`qₘ₊₁ = aₘ₊₁ qₘ + qₘ₋₁`. -/
def convergentDen (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => a (m + 1) * convergentDen a (m + 1) + convergentDen a m

@[simp] theorem convergentNum_zero (a : ℕ → ℕ) : convergentNum a 0 = 1 := (rfl)

@[simp] theorem convergentNum_one (a : ℕ → ℕ) : convergentNum a 1 = a 0 := (rfl)

theorem convergentNum_add_two (a : ℕ → ℕ) (m : ℕ) :
    convergentNum a (m + 2) = a (m + 1) * convergentNum a (m + 1) + convergentNum a m :=
  (rfl)

@[simp] theorem convergentDen_zero (a : ℕ → ℕ) : convergentDen a 0 = 0 := (rfl)

@[simp] theorem convergentDen_one (a : ℕ → ℕ) : convergentDen a 1 = 1 := (rfl)

theorem convergentDen_add_two (a : ℕ → ℕ) (m : ℕ) :
    convergentDen a (m + 2) = a (m + 1) * convergentDen a (m + 1) + convergentDen a m :=
  (rfl)

/-- The determinant formula `pₘ qₘ₋₁ - pₘ₋₁ qₘ = (-1)ᵐ⁺¹`. -/
theorem convergentNum_mul_convergentDen_sub (a : ℕ → ℕ) (m : ℕ) :
    (convergentNum a (m + 1) : ℤ) * convergentDen a m -
        convergentNum a m * convergentDen a (m + 1) = (-1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [convergentNum_add_two, convergentDen_add_two, pow_succ, ← ih]
    push_cast
    ring

/-- If `aₘ ≥ 1` for `m ≥ 1`, then `qₘ ≥ 1` and `qₘ ≥ m`. -/
theorem one_le_convergentDen_and_le (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) (m : ℕ) :
    1 ≤ convergentDen a (m + 1) ∧ m ≤ convergentDen a (m + 1) := by
  suffices h : ∀ m, (1 ≤ convergentDen a (m + 1) ∧ m ≤ convergentDen a (m + 1)) ∧
      (1 ≤ convergentDen a (m + 2) ∧ m + 1 ≤ convergentDen a (m + 2)) from (h m).1
  intro m
  induction m with
  | zero =>
    have h2 : convergentDen a 2 = a 1 := by simp [convergentDen_add_two]
    have := ha 0
    simp only [zero_add, convergentDen_one, h2] at this ⊢
    omega
  | succ m ih =>
    obtain ⟨⟨h1, -⟩, h3, h4⟩ := ih
    refine ⟨⟨h3, h4⟩, ?_⟩
    have e : convergentDen a (m + 1 + 2) =
        a (m + 2) * convergentDen a (m + 2) + convergentDen a (m + 1) :=
      convergentDen_add_two a (m + 1)
    have h5 : convergentDen a (m + 2) ≤ a (m + 2) * convergentDen a (m + 2) :=
      Nat.le_mul_of_pos_left _ (ha (m + 1))
    rw [e]
    omega

end ContinuedFraction

namespace Polynomial

/-- For all large `m` the interval between consecutive convergents `pₘ₋₁/qₘ₋₁` and `pₘ/qₘ` is
nondegenerate and shorter than half the distance between any two distinct roots of `f` in
`ℝ[i]`. -/
private theorem vincent_aux (f : ℝ[X]) (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M, 0 < (convergentDen a m : ℝ) ∧ 0 < (convergentDen a (m + 1) : ℝ) ∧
      (convergentNum a m : ℝ) / convergentDen a m ≠
        (convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1) ∧
      ∀ z ∈ (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots,
        ∀ w ∈ (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots, z ≠ w →
          4 * ((convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1) -
            (convergentNum a m : ℝ) / convergentDen a m) ^ 2 <
            (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  obtain ⟨ε, hε, hsep⟩ :=
    exists_pos_forall_ne_le (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 / ε)
  refine ⟨M₀ + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hq' := one_le_convergentDen_and_le a ha m
  have hq := one_le_convergentDen_and_le a ha (m + 1)
  have hQ'1 : (1 : ℝ) ≤ convergentDen a (m + 1) := by exact_mod_cast hq'.1
  have hQ1 : (M₀ : ℝ) + 1 ≤ convergentDen a (m + 1 + 1) := by
    exact_mod_cast (show M₀ + 1 ≤ _ by omega)
  have hD : ((convergentNum a (m + 1 + 1) : ℝ) * convergentDen a (m + 1) -
      convergentNum a (m + 1) * convergentDen a (m + 1 + 1)) ^ 2 = 1 := by
    have h := convergentNum_mul_convergentDen_sub a (m + 1)
    have h2 : ((convergentNum a (m + 1 + 1) : ℤ) * convergentDen a (m + 1) -
        convergentNum a (m + 1) * convergentDen a (m + 1 + 1)) ^ 2 = 1 := by
      rw [h, ← pow_mul, (Even.mul_left even_two _).neg_one_pow]
    have h3 := congrArg (Int.cast : ℤ → ℝ) h2
    push_cast at h3
    exact h3
  set Q : ℝ := ((convergentDen a (m + 1 + 1) : ℕ) : ℝ)
  set Q' : ℝ := ((convergentDen a (m + 1) : ℕ) : ℝ)
  set P : ℝ := ((convergentNum a (m + 1 + 1) : ℕ) : ℝ)
  set P' : ℝ := ((convergentNum a (m + 1) : ℕ) : ℝ)
  have hQ : 0 < Q := by linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
  have hQ' : 0 < Q' := by linarith
  have hdc : (P / Q - P' / Q') ^ 2 = 1 / (Q * Q') ^ 2 := by
    rw [div_sub_div _ _ hQ.ne' hQ'.ne', div_pow, show P * Q' - Q * P' = P * Q' - P' * Q by ring,
      hD]
  have hQQ : Q ≤ (Q * Q') ^ 2 := by
    have h1 : Q ≤ Q * Q' := by nlinarith
    have h2 : 1 ≤ Q * Q' := by nlinarith
    nlinarith
  have hlt : 4 * (P / Q - P' / Q') ^ 2 < ε := by
    rw [hdc]
    have h1 : 4 / ε < Q := by linarith
    rw [div_lt_iff₀ hε] at h1
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hQ', hQ, fun h => ?_, fun z hz w hw hzw => hlt.trans_le (hsep z hz w hw hzw)⟩
  rw [h, sub_self, zero_pow two_ne_zero] at hdc
  exact (one_div_pos.2 (by positivity)).ne hdc

/-- **Vincent's theorem.** Let `f ∈ ℝ[x]` be squarefree, let `a₀ ≥ 0` and `a₁, a₂, … ≥ 1` be
integers, and let `pₘ/qₘ` be the convergents of `[a₀; a₁, a₂, …]`. Then for all sufficiently
large `m` the polynomial `(qₘy + qₘ₋₁)ⁿ f((pₘy + pₘ₋₁)/(qₘy + qₘ₋₁))` has at most one sign
variation (Mignotte, Theorem 5.6, pp. 202–204; McNamee, Theorem 3.3.3, p. 56). -/
theorem vincent {f : ℝ[X]} (hf : Squarefree f) (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M,
      (mobiusTransform f (convergentNum a (m + 1)) (convergentNum a m)
        (convergentDen a (m + 1)) (convergentDen a m)).signVariations ≤ 1 := by
  obtain ⟨M, hM⟩ := vincent_aux f a ha
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨hQ', hQ, hcd, hsep⟩ := hM m hm
  rw [mobiusTransform_eq_C_mul_comp f _ _ hQ.ne' hQ'.ne',
    signVariations_C_mul_comp_C_mul_X _ (pow_ne_zero _ hQ'.ne') (div_pos hQ hQ'),
    ← intervalSignVariations_def]
  exact intervalSignVariations_le_one_of_separated hf hcd hsep

/-- **Vincent's theorem, root count.** Under the hypotheses of `vincent`, for all sufficiently
large `m` the open interval between `pₘ₋₁/qₘ₋₁` and `pₘ/qₘ` contains at most one root of `f`,
counted with multiplicity (Mignotte, Theorem 5.6, pp. 202–204). -/
theorem vincent_countP_le_one {f : ℝ[X]} (hf : Squarefree f) (a : ℕ → ℕ)
    (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M, f.roots.countP (fun x =>
      min ((convergentNum a m : ℝ) / convergentDen a m)
          ((convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1)) < x ∧
        x < max ((convergentNum a m : ℝ) / convergentDen a m)
          ((convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1))) ≤ 1 := by
  obtain ⟨M, hM⟩ := vincent_aux f a ha
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨-, -, hcd, hsep⟩ := hM m hm
  set c : ℝ := (convergentNum a m : ℝ) / convergentDen a m
  set d : ℝ := (convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1)
  have hlt : min c d < max c d := min_lt_max.2 hcd
  have hsq : (max c d - min c d) ^ 2 = (d - c) ^ 2 := by
    rcases le_total c d with h | h
    · rw [max_eq_right h, min_eq_left h]
    · rw [max_eq_left h, min_eq_right h]
      ring
  obtain ⟨k, hk⟩ := exists_intervalSignVariations_eq_add_two_mul f hlt
  have := intervalSignVariations_le_one_of_separated hf hlt.ne fun z hz w hw hzw => by
    rw [hsq]
    exact hsep z hz w hw hzw
  omega

end Polynomial

end POLY
