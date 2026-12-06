/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-!
# Indecomposable polynomials and complete decompositions

A decomposition `f = g ∘ h` of a polynomial is **nontrivial** if `deg g ≥ 2` and `deg h ≥ 2`,
and `f` with `deg f ≥ 2` is **indecomposable** if it has no nontrivial decomposition. A
**complete decomposition** of `f` is a list `[g₁, …, gᵣ]` of indecomposable polynomials with
`f = g₁ ∘ ⋯ ∘ gᵣ`. This file sets up these notions, which are used by the theorems of Lüroth,
Ritt, Engstrom and Fried in the other files of `POLY/Composition`.

## Main definitions

* `POLY.Polynomial.Indecomposable`: `f` has degree at least `2` and no nontrivial decomposition.
* `POLY.Polynomial.compList`: the composition `g₁ ∘ ⋯ ∘ gᵣ` of a list of polynomials.
* `POLY.Polynomial.IsCompleteDecomposition`: a list of indecomposable polynomials composing
  to `f`.

## Main results

* `POLY.Polynomial.indecomposable_of_prime_natDegree`: over a domain, a polynomial of prime
  degree is indecomposable.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Chapter 1, §1.3, Definition 1 and Corollary 3, p. 20, and Definition 2, p. 21.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- A polynomial `f` is **indecomposable** if `deg f ≥ 2` and every decomposition
`f = g ∘ h` is trivial, that is, `deg g ≤ 1` or `deg h ≤ 1` (Schinzel, Definition 1, p. 20). -/
def Indecomposable (f : R[X]) : Prop :=
  2 ≤ f.natDegree ∧ ∀ g h : R[X], f = g.comp h → g.natDegree ≤ 1 ∨ h.natDegree ≤ 1

/-- The defining property of an indecomposable polynomial. -/
theorem indecomposable_iff {f : R[X]} :
    Indecomposable f ↔
      2 ≤ f.natDegree ∧ ∀ g h : R[X], f = g.comp h → g.natDegree ≤ 1 ∨ h.natDegree ≤ 1 :=
  Iff.rfl

/-- An indecomposable polynomial has degree at least `2`. -/
theorem Indecomposable.two_le_natDegree {f : R[X]} (hf : Indecomposable f) :
    2 ≤ f.natDegree :=
  hf.1

/-- In a decomposition `f = g ∘ h` of an indecomposable polynomial, one of the two factors has
degree at most `1`. -/
theorem Indecomposable.natDegree_le_one_or {f g h : R[X]} (hf : Indecomposable f)
    (hfgh : f = g.comp h) : g.natDegree ≤ 1 ∨ h.natDegree ≤ 1 :=
  hf.2 g h hfgh

/-- The composition `g₁ ∘ g₂ ∘ ⋯ ∘ gᵣ` of a list `[g₁, …, gᵣ]` of polynomials; the empty
composition is `X`. -/
noncomputable def compList (l : List R[X]) : R[X] :=
  l.foldr Polynomial.comp X

/-- The empty composition is `X`. -/
@[simp]
theorem compList_nil : compList ([] : List R[X]) = X := by
  simp [compList]

/-- The composition of `g :: l` is `g ∘ (composition of l)`. -/
@[simp]
theorem compList_cons (g : R[X]) (l : List R[X]) : compList (g :: l) = g.comp (compList l) := by
  simp [compList]

/-- The composition of a one-element list is that element. -/
theorem compList_singleton (g : R[X]) : compList [g] = g := by
  simp

/-- A **complete decomposition** of `f` is a list of indecomposable polynomials whose
composition is `f` (Schinzel, §1.3, p. 20). -/
def IsCompleteDecomposition (f : R[X]) (l : List R[X]) : Prop :=
  (∀ g ∈ l, Indecomposable g) ∧ compList l = f

/-- The defining property of a complete decomposition. -/
theorem isCompleteDecomposition_iff {f : R[X]} {l : List R[X]} :
    IsCompleteDecomposition f l ↔ (∀ g ∈ l, Indecomposable g) ∧ compList l = f :=
  Iff.rfl

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, a polynomial of prime degree is indecomposable: in a decomposition
`f = g ∘ h` the degrees multiply, so one factor has degree `1`. -/
theorem indecomposable_of_prime_natDegree {f : R[X]} (hf : f.natDegree.Prime) :
    Indecomposable f := by
  refine ⟨hf.two_le, fun g h hfgh ↦ ?_⟩
  rw [hfgh, natDegree_comp] at hf
  rcases Nat.prime_mul_iff.mp hf with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega

end Domain

end Polynomial

end POLY
