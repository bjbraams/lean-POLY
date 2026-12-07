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
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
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
* `POLY.Polynomial.exists_isCompleteDecomposition`: over a domain, every polynomial of degree at
  least `2` has a complete decomposition.
* `POLY.Polynomial.IsCompleteDecomposition.eq_singleton`: an indecomposable polynomial has only
  the trivial complete decomposition.
* `POLY.Polynomial.Indecomposable.comp_of_natDegree_eq_one`,
  `POLY.Polynomial.Indecomposable.comp_left_of_natDegree_eq_one`: composition with linear
  polynomials preserves indecomposability.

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

/-- The empty list is a complete decomposition only of `X`. -/
theorem isCompleteDecomposition_nil_iff {f : R[X]} :
    IsCompleteDecomposition f [] ↔ f = X := by
  simp [isCompleteDecomposition_iff, eq_comm]

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The composition of a concatenation of lists is the composition of the two compositions. -/
theorem compList_append (l t : List R[X]) :
    compList (l ++ t) = (compList l).comp (compList t) := by
  induction l with
  | nil => simp
  | cons g l ih => rw [List.cons_append, compList_cons, compList_cons, ih, ← comp_assoc]

/-- The composition of `l ++ [g]` is `(composition of l) ∘ g`. -/
theorem compList_append_singleton (l : List R[X]) (g : R[X]) :
    compList (l ++ [g]) = (compList l).comp g := by
  rw [compList_append, compList_singleton]

end CommSemiring

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, a polynomial of prime degree is indecomposable: in a decomposition
`f = g ∘ h` the degrees multiply, so one factor has degree `1`. -/
theorem indecomposable_of_prime_natDegree {f : R[X]} (hf : f.natDegree.Prime) :
    Indecomposable f := by
  refine ⟨hf.two_le, fun g h hfgh ↦ ?_⟩
  rw [hfgh, natDegree_comp] at hf
  rcases Nat.prime_mul_iff.mp hf with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega

/-- Over a domain, the degree of a composition is the product of the degrees. -/
theorem natDegree_compList (l : List R[X]) : (compList l).natDegree = (l.map natDegree).prod := by
  induction l with
  | nil => simp
  | cons g l ih => simp [natDegree_comp, ih]

/-- Over a domain, right composition by a nonconstant polynomial is injective. -/
theorem comp_right_cancel {p q h : R[X]} (hpq : p.comp h = q.comp h) (hh : 0 < h.natDegree) :
    p = q := by
  have h0 : (p - q).comp h = 0 := by rw [sub_comp, hpq, sub_self]
  rcases comp_eq_zero_iff.mp h0 with h1 | ⟨-, h2⟩
  · exact sub_eq_zero.mp h1
  · rw [h2, natDegree_C] at hh
    exact absurd hh (lt_irrefl 0)

/-- A nonempty complete decomposition composes to a polynomial of degree at least `2`. -/
theorem IsCompleteDecomposition.two_le_natDegree {f : R[X]} {l : List R[X]}
    (hl : IsCompleteDecomposition f l) (hne : l ≠ []) : 2 ≤ f.natDegree := by
  obtain ⟨hind, rfl⟩ := hl
  obtain ⟨g, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [compList_cons, natDegree_comp, natDegree_compList]
  have hg := (hind g List.mem_cons_self).two_le_natDegree
  have ht : 0 < (t.map natDegree).prod := List.prod_pos fun d hd ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    exact (by have := (hind a (List.mem_cons_of_mem _ ha)).two_le_natDegree; omega)
  nlinarith

/-- An indecomposable polynomial has only the trivial complete decomposition `[f]`. -/
theorem IsCompleteDecomposition.eq_singleton {f : R[X]} {l : List R[X]}
    (hl : IsCompleteDecomposition f l) (hf : Indecomposable f) : l = [f] := by
  match l, hl with
  | [], hl =>
    rw [isCompleteDecomposition_nil_iff.mp hl] at hf
    exact absurd hf.two_le_natDegree (by rw [natDegree_X]; norm_num)
  | [g], hl => rw [← hl.2, compList_singleton]
  | g :: g' :: t, hl =>
    have ht : IsCompleteDecomposition (compList (g' :: t)) (g' :: t) :=
      ⟨fun a ha ↦ hl.1 a (List.mem_cons_of_mem _ ha), rfl⟩
    have h2 := ht.two_le_natDegree (List.cons_ne_nil _ _)
    have hg := (hl.1 g List.mem_cons_self).two_le_natDegree
    rcases hf.natDegree_le_one_or (by rw [← hl.2, compList_cons]) with h | h <;> omega

/-- Over a domain, every polynomial of degree at least `2` has a complete decomposition. -/
theorem exists_isCompleteDecomposition {f : R[X]} (hf : 2 ≤ f.natDegree) :
    ∃ l, IsCompleteDecomposition f l := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hI : Indecomposable f
    · exact ⟨[f], fun g hg ↦ by rw [List.mem_singleton.mp hg]; exact hI, compList_singleton f⟩
    obtain ⟨g, h, hgh, hg, hh⟩ : ∃ g h : R[X], f = g.comp h ∧ 2 ≤ g.natDegree ∧
        2 ≤ h.natDegree := by
      by_contra hcon
      refine hI ⟨hf, fun g h hgh ↦ ?_⟩
      by_contra h'
      exact hcon ⟨g, h, hgh, by omega, by omega⟩
    have hdeg : f.natDegree = g.natDegree * h.natDegree := by rw [hgh, natDegree_comp]
    obtain ⟨lg, hlg⟩ := ih g.natDegree (by rw [← hn, hdeg]; nlinarith) hg rfl
    obtain ⟨lh, hlh⟩ := ih h.natDegree (by rw [← hn, hdeg]; nlinarith) hh rfl
    refine ⟨lg ++ lh, fun a ha ↦ ?_, by rw [compList_append, hlg.2, hlh.2, hgh]⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hlg.1 a ha
    · exact hlh.1 a ha

end Domain

section Field

variable {F : Type*} [Field F]

/-- A linear polynomial has a linear inverse for composition. -/
theorem exists_comp_eq_X_of_natDegree_eq_one {l : F[X]} (hl : l.natDegree = 1) :
    ∃ l' : F[X], l'.natDegree = 1 ∧ l.comp l' = X ∧ l'.comp l = X := by
  have hβ : l.coeff 1 ≠ 0 := by
    rw [← hl, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hl
  set β := l.coeff 1
  set γ := l.coeff 0
  have hl' : l = C β * X + C γ := eq_X_add_C_of_natDegree_le_one hl.le
  refine ⟨C β⁻¹ * (X - C γ), ?_, ?_, ?_⟩
  · rw [natDegree_C_mul (inv_ne_zero hβ), natDegree_X_sub_C]
  · rw [hl']
    simp only [add_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hβ, C_1, one_mul, sub_add_cancel]
  · rw [hl']
    simp only [mul_comp, C_comp, sub_comp, X_comp, add_sub_cancel_right, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hβ, C_1, one_mul]

/-- Composition on the right with a linear polynomial preserves indecomposability
(Schinzel, Corollary 2, p. 20). -/
theorem Indecomposable.comp_of_natDegree_eq_one {f l : F[X]} (hf : Indecomposable f)
    (hl : l.natDegree = 1) : Indecomposable (f.comp l) := by
  obtain ⟨l', hl'1, hll', -⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  refine ⟨by rw [natDegree_comp, hl, mul_one]; exact hf.two_le_natDegree, fun g h hgh ↦ ?_⟩
  have hf' : f = g.comp (h.comp l') := by
    rw [← comp_assoc, ← hgh, comp_assoc, hll', comp_X]
  rcases hf.natDegree_le_one_or hf' with h1 | h1
  · exact Or.inl h1
  · rw [natDegree_comp, hl'1, mul_one] at h1
    exact Or.inr h1

/-- Composition on the left with a linear polynomial preserves indecomposability
(Schinzel, Corollary 2, p. 20). -/
theorem Indecomposable.comp_left_of_natDegree_eq_one {f l : F[X]} (hf : Indecomposable f)
    (hl : l.natDegree = 1) : Indecomposable (l.comp f) := by
  obtain ⟨l', hl'1, -, hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  refine ⟨by rw [natDegree_comp, hl, one_mul]; exact hf.two_le_natDegree, fun g h hgh ↦ ?_⟩
  have hf' : f = (l'.comp g).comp h := by
    rw [comp_assoc, ← hgh, ← comp_assoc, hl'l, X_comp]
  rcases hf.natDegree_le_one_or hf' with h1 | h1
  · rw [natDegree_comp, hl'1, one_mul] at h1
    exact Or.inl h1
  · exact Or.inr h1

end Field

end Polynomial

end POLY
