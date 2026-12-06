/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.RingTheory.Binomial

/-!
# Integer-valued polynomials (Pólya)

A polynomial `f ∈ ℚ[X]` is **integer-valued** if `f(n) ∈ ℤ` for every `n ∈ ℤ`. Each binomial
polynomial `(X choose k) = X (X - 1) ⋯ (X - k + 1) / k!` (Mathlib's `Ring.choose X k`) is
integer-valued. This file states Pólya's description of integer-valued polynomials (synopsis
item 16.1): for `f` of degree `m`, the following are equivalent:

1. `f` is integer-valued;
2. `f(n) ∈ ℤ` for `m + 1` consecutive integers `n`;
3. `f = ∑_{k ≤ m} cₖ (X choose k)` with `cₖ ∈ ℤ`.

The coefficients are `cₖ = (Δᵏ f)(0)`, where `Δ` is the forward difference (Mathlib's
`fwdDiff 1`). The integer-valued polynomials form a subring whose additive group is TauCeti's
integral span `TauCeti.ringChooseSpan X` of the binomial polynomials, hence a free `ℤ`-module
with basis `(X choose k)`. Moreover `m! f ∈ ℤ[X]`, a rational function with integer values at
all integers is an integer-valued polynomial, the fixed divisor `gcd_{n ∈ ℤ} f(n)` equals
`gcd(c₀, …, cₘ)`, and the fixed divisor of a primitive `f ∈ ℤ[X]` of degree `m` divides `m!`.

The fixed divisor is expressed through its common divisors: an integer `d` divides every value
`f(n)` if and only if it divides every `cₖ`. A rational function `φ` is evaluated by
`RatFunc.eval`, which gives `0` at the poles of `φ`; this does not weaken the statement.

## Main definitions

* `POLY.Polynomial.IsIntegerValued f`: `f(n) ∈ ℤ` for all `n ∈ ℤ`.
* `POLY.Polynomial.integerValuedSubring`: the subring of integer-valued polynomials.

## Main results

* `POLY.Polynomial.isIntegerValued_ringChoose_X`: `(X choose k)` is integer-valued.
* `POLY.Polynomial.isIntegerValued_tfae`: Pólya's equivalence (1) ⇔ (2) ⇔ (3).
* `POLY.Polynomial.eq_sum_fwdDiff_iterate_mul_ringChoose`: `f = ∑ (Δᵏ f)(0) (X choose k)`.
* `POLY.Polynomial.toAddSubgroup_integerValuedSubring`: the integer-valued polynomials are the
  integral span of the binomial polynomials.
* `POLY.Polynomial.exists_basis_integerValuedSubring`: they form a free `ℤ`-module with basis
  `(X choose k)`.
* `POLY.Polynomial.IsIntegerValued.exists_map_eq_factorial_smul`: `m! f ∈ ℤ[X]`.
* `POLY.Polynomial.exists_eq_of_ratFunc_eval_mem`: integer-valued rational functions.
* `POLY.Polynomial.dvd_values_iff_dvd_coeffs`: the fixed divisor is `gcd(c₀, …, cₘ)`.
* `POLY.Polynomial.IsPrimitive.dvd_factorial_of_forall_dvd_eval`: the fixed divisor of a
  primitive integer polynomial divides `m!`.

## References

* G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, Part VIII, Problems 84–87, p. 129.
* V. V. Prasolov, *Polynomials*, Theorem 3.2.1, p. 85, and Theorem 3.2.2, p. 86.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- A polynomial `f ∈ ℚ[X]` is **integer-valued** if `f(n)` is an integer for every
integer `n`. -/
def IsIntegerValued (f : ℚ[X]) : Prop :=
  ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m

/-- Unfolding `IsIntegerValued`. -/
theorem isIntegerValued_iff {f : ℚ[X]} :
    IsIntegerValued f ↔ ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m :=
  Iff.rfl

/-- The **subring of integer-valued polynomials** in `ℚ[X]`. -/
def integerValuedSubring : Subring ℚ[X] where
  carrier := {f | IsIntegerValued f}
  mul_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a * b, by simp [ha, hb]⟩
  one_mem' n := ⟨1, by simp⟩
  add_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' n := ⟨0, by simp⟩
  neg_mem' {f} hf n := by
    obtain ⟨a, ha⟩ := hf n
    exact ⟨-a, by simp [ha]⟩

/-- Membership in the subring of integer-valued polynomials. -/
@[simp]
theorem mem_integerValuedSubring {f : ℚ[X]} : f ∈ integerValuedSubring ↔ IsIntegerValued f :=
  Iff.rfl

/-- Polynomials with integer coefficients are integer-valued. -/
theorem isIntegerValued_map_intCast (g : ℤ[X]) : IsIntegerValued (g.map (Int.castRingHom ℚ)) :=
  fun n ↦ ⟨g.eval n, by simp [eval_map]⟩

/-- Each binomial polynomial `(X choose k) = X (X - 1) ⋯ (X - k + 1) / k!` is integer-valued.
(Pólya–Szegő, Part VIII, Problem 84, p. 129.) -/
theorem isIntegerValued_ringChoose_X (k : ℕ) : IsIntegerValued (Ring.choose (X : ℚ[X]) k) := by
  sorry

/-- **Newton's forward-difference expansion.** Every `f ∈ ℚ[X]` of degree `m` is
`f = ∑_{k ≤ m} (Δᵏ f)(0) (X choose k)`, where `Δ` is the forward difference
`(Δ f)(x) = f(x + 1) - f(x)`. (Pólya–Szegő, Part VIII, Problem 85, p. 129.) -/
theorem eq_sum_fwdDiff_iterate_mul_ringChoose (f : ℚ[X]) :
    f = ∑ k ∈ Finset.range (f.natDegree + 1),
      C ((fwdDiff 1)^[k] (fun x : ℚ ↦ f.eval x) 0) * Ring.choose (X : ℚ[X]) k := by
  sorry

/-- **Pólya's theorem on integer-valued polynomials.** For `f ∈ ℚ[X]` of degree `m`, the
following are equivalent: `f` is integer-valued; `f` takes integer values at the `m + 1`
consecutive integers `a, a + 1, …, a + m` for some `a ∈ ℤ`; `f = ∑_{k ≤ m} cₖ (X choose k)` with
`cₖ ∈ ℤ`. (Pólya–Szegő, Part VIII, Problems 85–87, p. 129; Prasolov, Theorem 3.2.1, p. 85.) -/
theorem isIntegerValued_tfae (f : ℚ[X]) :
    List.TFAE
      [IsIntegerValued f,
        ∃ a : ℤ, ∀ j ≤ f.natDegree, ∃ m : ℤ, f.eval ((a + j : ℤ) : ℚ) = m,
        ∃ c : ℕ → ℤ, f = ∑ k ∈ Finset.range (f.natDegree + 1), c k • Ring.choose (X : ℚ[X]) k] := by
  sorry

/-- The coefficients of an integer-valued polynomial in the binomial basis are the integers
`(Δᵏ f)(0)`. (Pólya–Szegő, Part VIII, Problem 85, p. 129.) -/
theorem IsIntegerValued.exists_fwdDiff_iterate_eq {f : ℚ[X]} (hf : IsIntegerValued f) (k : ℕ) :
    ∃ c : ℤ, (fwdDiff 1)^[k] (fun x : ℚ ↦ f.eval x) 0 = c := by
  sorry

/-- The additive group of integer-valued polynomials is the integral span of the binomial
polynomials `(X choose k)`, `k ∈ ℕ` (TauCeti's `ringChooseSpan X`). (Pólya–Szegő, Part VIII,
Problem 85, p. 129.) -/
theorem toAddSubgroup_integerValuedSubring :
    integerValuedSubring.toAddSubgroup = TauCeti.ringChooseSpan (X : ℚ[X]) := by
  sorry

/-- The integer-valued polynomials form a free `ℤ`-module with basis `(X choose k)`, `k ∈ ℕ`.
This follows from `toAddSubgroup_integerValuedSubring` and TauCeti's integral basis
`TauCeti.ringChooseSpanBasisX`. (Pólya–Szegő, Part VIII, Problem 85, p. 129.) -/
theorem exists_basis_integerValuedSubring :
    ∃ b : Module.Basis ℕ ℤ integerValuedSubring,
      ∀ k, (b k : ℚ[X]) = Ring.choose (X : ℚ[X]) k := by
  sorry

/-- If `f` is integer-valued of degree `m`, then `m! f` has integer coefficients.
(Pólya–Szegő, Part VIII, Problem 86, p. 129.) -/
theorem IsIntegerValued.exists_map_eq_factorial_smul {f : ℚ[X]} (hf : IsIntegerValued f) :
    ∃ g : ℤ[X], g.map (Int.castRingHom ℚ) = (f.natDegree.factorial : ℚ) • f := by
  sorry

/-- A rational function `φ ∈ ℚ(X)` that takes integer values at all integers is an
integer-valued polynomial. (Prasolov, Theorem 3.2.2, p. 86.) -/
theorem exists_eq_of_ratFunc_eval_mem {φ : RatFunc ℚ}
    (hφ : ∀ n : ℤ, ∃ m : ℤ, φ.eval (RingHom.id ℚ) (n : ℚ) = m) :
    ∃ f : ℚ[X], IsIntegerValued f ∧ φ = algebraMap ℚ[X] (RatFunc ℚ) f := by
  sorry

/-- **The fixed divisor.** Let `f = ∑_{k ≤ m} cₖ (X choose k)` with `cₖ ∈ ℤ`. An integer `d`
divides every value `f(n)`, `n ∈ ℤ`, if and only if `d` divides every `cₖ`; that is, the fixed
divisor `gcd_{n ∈ ℤ} f(n)` equals `gcd(c₀, …, cₘ)`. -/
theorem dvd_values_iff_dvd_coeffs {f : ℚ[X]} {m : ℕ} {c : ℕ → ℤ}
    (hc : f = ∑ k ∈ Finset.range (m + 1), c k • Ring.choose (X : ℚ[X]) k) (d : ℤ) :
    (∀ n : ℤ, ∃ z : ℤ, f.eval (n : ℚ) = d * z) ↔ ∀ k ≤ m, d ∣ c k := by
  sorry

/-- The fixed divisor of a primitive `f ∈ ℤ[X]` of degree `m` divides `m!`: an integer dividing
every value `f(n)`, `n ∈ ℤ`, divides `m!`. -/
theorem IsPrimitive.dvd_factorial_of_forall_dvd_eval {f : ℤ[X]} (hf : f.IsPrimitive) {d : ℤ}
    (hd : ∀ n : ℤ, d ∣ f.eval n) : d ∣ (f.natDegree.factorial : ℤ) := by
  sorry

end Polynomial

end POLY
