/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Logic.Relation
public import POLY.Composition.Basic

/-!
# Ritt's first theorem and Engstrom's theorem

Let `F` be a field and `f ∈ F[x]` with `char F ∤ deg f`. **Ritt's first theorem** says that any
two complete decompositions of `f` have the same length and the same multiset of degrees, and
that one is reached from the other by finitely many elementary moves on adjacent factors: the
insertion of a linear polynomial and its inverse (`(a, b) ↦ (a ∘ λ, λ⁻¹ ∘ b)`), and the
replacement of `(a, b)` by `(c, d)` with `a ∘ b = c ∘ d`, `deg a = deg d`, `deg b = deg c` and
`deg a`, `deg b` coprime. Under the same hypothesis an indecomposable polynomial stays
indecomposable over every extension field. Both rest on **Engstrom's theorem**: if
`F(G) ∩ F(H)` contains a nonconstant polynomial of degree prime to `char F`, then
`F(G) ∩ F(H) = F(A)` and `F(G, H) = F(B)` with `deg A = lcm(deg G, deg H)` and
`deg B = gcd(deg G, deg H)`.

The hypothesis on the characteristic cannot be dropped. In characteristic `p`,
`x^{p+1} ∘ (x^p + x) ∘ (x^p - x) = (x^{p²} - x^{p²-p+1} - x^p + x) ∘ x^{p+1}`, and for `p = 2`
all five factors are indecomposable over `𝔽₂`, so complete decompositions of lengths `3` and `2`
coexist; and `x⁴ + x² + x` is indecomposable over `𝔽₂` but equals
`(x² + cx)² + c⁻¹(x² + cx)` over `𝔽₈`, where `c³ + c + 1 = 0`.

Linear polynomials are those of degree `1`; the move `(a, b) ↦ (a ∘ λ, λ⁻¹ ∘ b)` is written
`(a, b) ↦ (a ∘ λ, d)` with `λ ∘ d = b`, which avoids the inverse.

## Main definitions

* `POLY.Polynomial.RittMove`: one elementary move between decompositions.

## Main results

* `POLY.Polynomial.ritt_first`: Ritt's first theorem.
* `POLY.Polynomial.Indecomposable.map`: indecomposability over extension fields.
* `POLY.RatFunc.engstrom`: Engstrom's theorem.
* `POLY.Polynomial.ritt_counterexample_comp_eq`,
  `POLY.Polynomial.ritt_counterexample_isCompleteDecomposition`,
  `POLY.Polynomial.indecomposable_X_pow_four_add_X_sq_add_X`,
  `POLY.Polynomial.not_indecomposable_map_X_pow_four_add_X_sq_add_X`: the examples in
  characteristic `2`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 5 (Engstrom), p. 18, with Examples 1–2, p. 19; Theorem 6, p. 20, with
  Example 3, p. 21; Theorem 7 (Ritt's first theorem) and Definition 2, p. 21; Example 4, p. 23.
  In Schinzel's Example 3 the element `c` must satisfy `c³ + c + 1 = 0` and so lies in `𝔽₈`.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F]

/-- One **elementary move** between two decompositions `g₁ ∘ ⋯ ∘ gᵣ` of the same polynomial,
acting on two adjacent factors `(a, b)`: either `(a, b) ↦ (a ∘ λ, d)` with `λ` linear and
`λ ∘ d = b`, or `(a, b) ↦ (c, d)` with `a ∘ b = c ∘ d`, `deg a = deg d`, `deg b = deg c` and
`gcd(deg a, deg b) = 1` (Schinzel, Theorem 7 and Definition 2, p. 21). -/
inductive RittMove : List F[X] → List F[X] → Prop
  /-- Insert a linear polynomial and its inverse between two adjacent factors. -/
  | linear (l₁ l₂ : List F[X]) (a b c d : F[X]) (hc : c.natDegree = 1) (hd : c.comp d = b) :
      RittMove (l₁ ++ a :: b :: l₂) (l₁ ++ a.comp c :: d :: l₂)
  /-- Replace two adjacent factors of coprime degrees by a decomposition with the degrees
  swapped. -/
  | swap (l₁ l₂ : List F[X]) (a b c d : F[X]) (h : a.comp b = c.comp d)
      (had : a.natDegree = d.natDegree) (hbc : b.natDegree = c.natDegree)
      (hcop : Nat.Coprime a.natDegree b.natDegree) :
      RittMove (l₁ ++ a :: b :: l₂) (l₁ ++ c :: d :: l₂)

/-- An elementary move does not change the composition of a decomposition. -/
theorem RittMove.compList_eq {l l' : List F[X]} (h : RittMove l l') :
    compList l' = compList l := by
  induction h with
  | linear l₁ l₂ a b c d hc hd =>
    induction l₁ with
    | nil => simp [← hd, comp_assoc]
    | cons g l₁ ih => simp [ih]
  | swap l₁ l₂ a b c d h had hbc hcop =>
    induction l₁ with
    | nil => simp [← comp_assoc, h]
    | cons g l₁ ih => simp [ih]

/-- **Ritt's first theorem.** Let `f ∈ F[x]` with `char F ∤ deg f`. Any two complete
decompositions `f = g₁ ∘ ⋯ ∘ gᵣ = h₁ ∘ ⋯ ∘ hₛ` have the same length, their degree sequences are
permutations of each other, and the second is reached from the first by finitely many
elementary moves (Schinzel, Theorem 7, p. 21). -/
theorem ritt_first {f : F[X]} (hf : (f.natDegree : F) ≠ 0) {gs hs : List F[X]}
    (hg : IsCompleteDecomposition f gs) (hh : IsCompleteDecomposition f hs) :
    gs.length = hs.length ∧ (gs.map natDegree).Perm (hs.map natDegree) ∧
      Relation.ReflTransGen RittMove gs hs := by
  sorry

/-- **Indecomposability over extension fields.** If `f ∈ F[x]` is indecomposable over `F` and
`char F ∤ deg f`, then `f` is indecomposable over every extension field `K` of `F`
(Schinzel, Theorem 6, p. 20). -/
theorem Indecomposable.map {f : F[X]} (hf : Indecomposable f) (hdeg : (f.natDegree : F) ≠ 0)
    (K : Type*) [Field K] [Algebra F K] :
    Indecomposable (f.map (algebraMap F K)) := by
  sorry

/-! ### The examples in characteristic `2` -/

/-- In characteristic `p`,
`x^{p+1} ∘ (x^p + x) ∘ (x^p - x) = (x^{p²} - x^{p²-p+1} - x^p + x) ∘ x^{p+1}`
(Schinzel, Example 4, p. 23). -/
theorem ritt_counterexample_comp_eq (p : ℕ) [Fact p.Prime] :
    (X ^ (p + 1) : (ZMod p)[X]).comp ((X ^ p + X).comp (X ^ p - X)) =
      (X ^ (p ^ 2) - X ^ (p ^ 2 - p + 1) - X ^ p + X).comp (X ^ (p + 1)) := by
  have hp := (Fact.out : p.Prime).two_le
  have e : (p + 1) * (p ^ 2 - p + 1) = p ^ 3 + 1 := by
    zify [show p ≤ p ^ 2 by nlinarith]
    ring
  simp only [add_comp, sub_comp, pow_comp, X_comp, ← pow_mul, e]
  rw [sub_pow_char, ← pow_mul,
    show (X ^ (p * p) - X ^ p + (X ^ p - X) : (ZMod p)[X]) = X ^ (p * p) - X by ring,
    pow_succ, sub_pow_char, ← pow_mul]
  ring

/-- Over `𝔽₂` the polynomial `(x³ ∘ (x² + x) ∘ (x² - x))` has the complete decompositions
`[x³, x² + x, x² - x]` and `[x⁴ - x³ - x² + x, x³]`, of lengths `3` and `2`; Ritt's first
theorem fails without its hypothesis `char F ∤ deg f` (Schinzel, Example 4, p. 23). -/
theorem ritt_counterexample_isCompleteDecomposition :
    IsCompleteDecomposition ((X ^ 3 : (ZMod 2)[X]).comp ((X ^ 2 + X).comp (X ^ 2 - X)))
        [X ^ 3, X ^ 2 + X, X ^ 2 - X] ∧
      IsCompleteDecomposition ((X ^ 3 : (ZMod 2)[X]).comp ((X ^ 2 + X).comp (X ^ 2 - X)))
        [X ^ 4 - X ^ 3 - X ^ 2 + X, X ^ 3] := by
  sorry

/-- `x⁴ + x² + x` is indecomposable over `𝔽₂` (Schinzel, Example 3, p. 21). -/
theorem indecomposable_X_pow_four_add_X_sq_add_X :
    Indecomposable (X ^ 4 + X ^ 2 + X : (ZMod 2)[X]) := by
  sorry

/-- If `c` lies in a field of characteristic `2` and `c³ + c + 1 = 0`, then
`x⁴ + x² + x = (x² + cx)² + c⁻¹ (x² + cx)` (Schinzel, Example 3, p. 21, with `c ∈ 𝔽₈`). -/
theorem X_pow_four_add_X_sq_add_X_eq_comp {K : Type*} [Field K] [CharP K 2] {c : K}
    (hc : c ^ 3 + c + 1 = 0) :
    (X ^ 4 + X ^ 2 + X : K[X]) = (X ^ 2 + C c⁻¹ * X).comp (X ^ 2 + C c * X) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have key : c ^ 2 + c⁻¹ = 1 := by
    field_simp
    linear_combination hc - c * h2
  have h2' : (2 : K[X]) = 0 := by rw [← map_ofNat C 2, h2, C_0]
  have key' : C c ^ 2 + C c⁻¹ = 1 := by simpa using congrArg C key
  have hinv : C c⁻¹ * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
  simp only [add_comp, pow_comp, mul_comp, X_comp, C_comp]
  linear_combination (-(C c * X ^ 3)) * h2' - X ^ 2 * key' - X * hinv

/-- `x⁴ + x² + x` decomposes over `𝔽₈`, although it is indecomposable over `𝔽₂`; the
hypothesis `char F ∤ deg f` cannot be dropped from `POLY.Polynomial.Indecomposable.map`
(Schinzel, Example 3, p. 21). -/
theorem not_indecomposable_map_X_pow_four_add_X_sq_add_X :
    ¬ Indecomposable ((X ^ 4 + X ^ 2 + X : (ZMod 2)[X]).map
      (algebraMap (ZMod 2) (GaloisField 2 3))) := by
  sorry

end Polynomial

namespace RatFunc

variable {F : Type*} [Field F]

/-- The image of a polynomial in the field of rational functions. -/
local notation "↑ₚ" p => algebraMap F[X] (_root_.RatFunc F) p

/-- **Engstrom's theorem.** Let `G, H ∈ F[x]` be nonconstant, and suppose `F(G) ∩ F(H)`
contains a nonconstant polynomial whose degree is not divisible by `char F`. Then
`F(G) ∩ F(H) = F(A)` and `F(G, H) = F(B)` for polynomials `A, B` with
`deg A = lcm(deg G, deg H)` and `deg B = gcd(deg G, deg H)` (Schinzel, Theorem 5, p. 18). -/
theorem engstrom {G H : F[X]} (hG : 0 < G.natDegree) (hH : 0 < H.natDegree)
    (hP : ∃ P : F[X], 0 < P.natDegree ∧ (P.natDegree : F) ≠ 0 ∧
      (↑ₚ P) ∈ F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯) :
    ∃ A B : F[X], F⟮↑ₚ G⟯ ⊓ F⟮↑ₚ H⟯ = F⟮↑ₚ A⟯ ∧ F⟮↑ₚ G, ↑ₚ H⟯ = F⟮↑ₚ B⟯ ∧
      A.natDegree = Nat.lcm G.natDegree H.natDegree ∧
      B.natDegree = Nat.gcd G.natDegree H.natDegree := by
  sorry

end RatFunc

end POLY
