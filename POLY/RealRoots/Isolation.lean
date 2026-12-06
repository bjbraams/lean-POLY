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
* `POLY.convergentNum`, `POLY.convergentDen`: numerators and denominators of the convergents
  of a simple continued fraction.

## Main results

* `POLY.Polynomial.exists_intervalSignVariations_eq_add_two_mul`: Descartes' bound on an
  interval.
* `POLY.Polynomial.intervalSignVariations_eq_zero_of_diameterDisc`,
  `POLY.Polynomial.intervalSignVariations_eq_one_of_circumscribedDiscs`: the theorem of three
  circles.
* `POLY.Polynomial.intervalSignVariations_eq_countP_of_separated`: for short intervals
  `V_{a,b}(f) ≤ 1` is the number of roots in `(a, b)`.
* `POLY.Polynomial.exists_forall_intervalSignVariations_le_one`: termination of Descartes'
  method over `ℝ`.
* `POLY.Polynomial.vincent`, `POLY.Polynomial.vincent_countP_le_one`: Vincent's theorem.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, Notation 10.25 and
  Proposition 10.27, p. 361, Proposition 10.32, p. 362, Theorem 10.44, p. 371,
  Corollary 10.45 and Remark 10.46, pp. 372–373, Algorithm 10.5, p. 379.
* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 5.6 (Vincent), pp. 202–204.
* J. M. McNamee, *Numerical Methods for Roots of Polynomials, Part I*, Theorem 3.3.3, p. 56.
-/

public section

open Polynomial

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

end Transform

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

variable [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Descartes' bound on an interval.** For `a < b` in a real closed field, `V_{a,b}(f)` is the
number of roots of `f` in `(a, b)`, counted with multiplicity, plus a nonnegative even number
(Basu–Pollack–Roy, Proposition 10.27, p. 361). -/
theorem exists_intervalSignVariations_eq_add_two_mul (f : R[X]) {a b : R} (hab : a < b) :
    ∃ k : ℕ, intervalSignVariations f a b =
      f.roots.countP (fun x => a < x ∧ x < b) + 2 * k := by
  sorry

/-- **Theorem of three circles, first part.** Let `f` be squarefree and `a < b`. If `f` has
no root in the closed disc of `R[i]` with diameter `[a, b]`, then `V_{a,b}(f) = 0`
(Basu–Pollack–Roy, Theorem 10.44, p. 371). -/
theorem intervalSignVariations_eq_zero_of_diameterDisc {f : R[X]} (hf : Squarefree f)
    {a b : R} (hab : a < b)
    (h : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∉ diameterDisc a b) :
    intervalSignVariations f a b = 0 := by
  sorry

/-- **Theorem of three circles, second part.** Let `f` be squarefree and `a < b`. If exactly one
root of `f` in `R[i]` lies in the union of the two closed discs of radius `(b - a)/√3` centred at
`(a + b)/2 ± (b - a)/(2√3) i`, then `V_{a,b}(f) = 1` (Basu–Pollack–Roy, Theorem 10.44,
p. 371). -/
theorem intervalSignVariations_eq_one_of_circumscribedDiscs {f : R[X]} (hf : Squarefree f)
    {a b : R} (hab : a < b)
    (h : ∃! z, z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots ∧
      z ∈ circumscribedDiscs a b) :
    intervalSignVariations f a b = 1 := by
  sorry

/-- **Descartes' bound on short intervals.** Let `f` be squarefree, `a < b` with
`f(a) f(b) ≠ 0`, and suppose `2(b - a)` is smaller than the distance between any two distinct
roots of `f` in `R[i]`. Then `V_{a,b}(f) ≤ 1` and `V_{a,b}(f)` is the number of roots of `f` in
`(a, b)` (Basu–Pollack–Roy, Corollary 10.45 and Remark 10.46, pp. 372–373). -/
theorem intervalSignVariations_eq_countP_of_separated {f : R[X]} (hf : Squarefree f)
    {a b : R} (hab : a < b) (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0)
    (hsep : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots,
      ∀ w ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ≠ w →
        4 * (b - a) ^ 2 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) :
    intervalSignVariations f a b ≤ 1 ∧
      intervalSignVariations f a b = f.roots.countP (fun x => a < x ∧ x < b) := by
  sorry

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
  sorry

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

end ContinuedFraction

namespace Polynomial

/-- **Vincent's theorem.** Let `f ∈ ℝ[x]` be squarefree, let `a₀ ≥ 0` and `a₁, a₂, … ≥ 1` be
integers, and let `pₘ/qₘ` be the convergents of `[a₀; a₁, a₂, …]`. Then for all sufficiently
large `m` the polynomial `(qₘy + qₘ₋₁)ⁿ f((pₘy + pₘ₋₁)/(qₘy + qₘ₋₁))` has at most one sign
variation (Mignotte, Theorem 5.6, pp. 202–204; McNamee, Theorem 3.3.3, p. 56). -/
theorem vincent {f : ℝ[X]} (hf : Squarefree f) (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M,
      (mobiusTransform f (convergentNum a (m + 1)) (convergentNum a m)
        (convergentDen a (m + 1)) (convergentDen a m)).signVariations ≤ 1 := by
  sorry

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
  sorry

end Polynomial

end POLY
