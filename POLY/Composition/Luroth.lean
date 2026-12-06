/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import POLY.Composition.Basic

/-!
# Lüroth's theorem for polynomials and the intermediate fields of `F(t)/F(f)`

Let `F` be a field and `t` an indeterminate. Mathlib proves Lüroth's theorem: every
intermediate field `F ⊊ K ⊆ F(t)` is `F(u)` for a rational function `u`
(`RatFunc.Luroth.eq_adjoin_generator`). This file states its polynomial refinement and the
correspondence between decompositions of a polynomial `f` and the intermediate fields of
`F(t)/F(f)`:

* if `K` contains a nonconstant polynomial, then `K = F(u)` for a nonconstant polynomial `u`;
* a polynomial lies in `F(f)` exactly when it is `g ∘ f` for a polynomial `g`;
* the fields between `F(f)` and `F(t)` are exactly the `F(h)` with `f = g ∘ h`;
* `F(h) = F(h')` for polynomials exactly when `h' = λ ∘ h` with `λ` linear;
* hence `h ↦ F(h)` is a bijection from the normalized right components of `f` (monic with
  `h(0) = 0`) onto the intermediate fields of `F(t)/F(f)`, and `f` is indecomposable exactly
  when there is no field strictly between `F(f)` and `F(t)`.

Polynomials are viewed in `F(t)` through `algebraMap F[X] (RatFunc F)`.

## Main results

* `POLY.RatFunc.exists_polynomial_eq_adjoin`: the polynomial generator in Lüroth's theorem.
* `POLY.RatFunc.mem_adjoin_polynomial_iff`: `p ∈ F(f) ↔ p = g ∘ f` for some `g`.
* `POLY.RatFunc.le_iff_exists_comp_eq`: the intermediate fields of `F(t)/F(f)`.
* `POLY.RatFunc.adjoin_polynomial_eq_iff`: `F(h) = F(h') ↔ h' = λ ∘ h` with `λ` linear.
* `POLY.RatFunc.bijOn_adjoin_rightComponents`: decompositions up to linear normalization
  correspond to intermediate fields.
* `POLY.RatFunc.indecomposable_iff_forall_le`: `f` is indecomposable iff no field lies strictly
  between `F(f)` and `F(t)`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 2 (Lüroth), p. 13, Theorem 4, p. 16, Lemmas 1 and 2, p. 18, and Corollary 3,
  p. 20.
* S. Roman, *Field Theory*, 2nd ed., Springer GTM 158 (2006), Theorem 4.4.1, p. 105.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace RatFunc

variable {F : Type*} [Field F]

/-- The image of a polynomial in the field of rational functions. -/
local notation "↑ₚ" p => algebraMap F[X] (_root_.RatFunc F) p

/-- **Lüroth's theorem, polynomial form.** If an intermediate field `K` of `F(t)/F` contains a
nonconstant polynomial, then `K = F(u)` for a nonconstant polynomial `u` (Schinzel, Theorem 4,
p. 16). -/
theorem exists_polynomial_eq_adjoin {K : IntermediateField F (_root_.RatFunc F)}
    (hK : ∃ p : F[X], 0 < p.natDegree ∧ (↑ₚ p) ∈ K) :
    ∃ u : F[X], 0 < u.natDegree ∧ K = F⟮↑ₚ u⟯ := by
  sorry

/-- A polynomial `p` lies in `F(f)`, for a nonconstant polynomial `f`, exactly when `p = g ∘ f`
for a polynomial `g` (Schinzel, Lemma 1, p. 18). -/
theorem mem_adjoin_polynomial_iff {f : F[X]} (hf : 0 < f.natDegree) (p : F[X]) :
    (↑ₚ p) ∈ F⟮↑ₚ f⟯ ↔ ∃ g : F[X], p = g.comp f := by
  sorry

/-- **Intermediate fields of `F(t)/F(f)`.** For a nonconstant polynomial `f`, the intermediate
fields `K` of `F(t)/F` containing `F(f)` are exactly the fields `F(h)` with `h` a polynomial
and `f = g ∘ h` for some polynomial `g` (Schinzel, Theorem 4, p. 16, and Lemma 1, p. 18, as in
the proof of Corollary 3, p. 20). -/
theorem le_iff_exists_comp_eq {f : F[X]} (hf : 0 < f.natDegree)
    (K : IntermediateField F (_root_.RatFunc F)) :
    F⟮↑ₚ f⟯ ≤ K ↔ ∃ g h : F[X], f = g.comp h ∧ K = F⟮↑ₚ h⟯ := by
  sorry

/-- For polynomials `h, h'`, the fields `F(h)` and `F(h')` coincide exactly when
`h' = λ ∘ h` for a linear polynomial `λ`; this follows from Lemma 1 and the degree formula
`[F(t) : F(h)] = deg h` of Lemma 2 in Schinzel, p. 18. This includes the case of constant
`h, h'`, where both fields are `F`. -/
theorem adjoin_polynomial_eq_iff (h h' : F[X]) :
    F⟮↑ₚ h⟯ = F⟮↑ₚ h'⟯ ↔ ∃ l : F[X], l.natDegree = 1 ∧ h' = l.comp h := by
  sorry

/-- The **normalized right components** of `f`: the monic polynomials `h` with `h(0) = 0` such
that `f = g ∘ h` for some polynomial `g`. -/
def rightComponents (f : F[X]) : Set F[X] :=
  {h | h.Monic ∧ h.coeff 0 = 0 ∧ ∃ g : F[X], f = g.comp h}

/-- Membership in the set of normalized right components. -/
theorem mem_rightComponents_iff {f h : F[X]} :
    h ∈ rightComponents f ↔ h.Monic ∧ h.coeff 0 = 0 ∧ ∃ g : F[X], f = g.comp h :=
  Iff.rfl

/-- `X` is a normalized right component of every polynomial. -/
theorem X_mem_rightComponents (f : F[X]) : X ∈ rightComponents f :=
  ⟨monic_X, coeff_X_zero, f, (comp_X).symm⟩

/-- **Decompositions and intermediate fields.** For a nonconstant polynomial `f`, the map
`h ↦ F(h)` is a bijection from the normalized right components of `f` onto the intermediate
fields of `F(t)/F` that contain `F(f)` (Schinzel, Theorem 4, p. 16, and Lemmas 1 and 2,
p. 18). -/
theorem bijOn_adjoin_rightComponents {f : F[X]} (hf : 0 < f.natDegree) :
    Set.BijOn (fun h : F[X] ↦ F⟮↑ₚ h⟯) (rightComponents f) (Set.Ici F⟮↑ₚ f⟯) := by
  sorry

/-- **Indecomposability and intermediate fields.** A polynomial `f` of degree at least `2` is
indecomposable exactly when no field lies strictly between `F(f)` and `F(t)`
(Schinzel, Corollary 3, p. 20). -/
theorem indecomposable_iff_forall_le {f : F[X]} (hf : 2 ≤ f.natDegree) :
    Polynomial.Indecomposable f ↔
      ∀ K : IntermediateField F (_root_.RatFunc F), F⟮↑ₚ f⟯ ≤ K → K = F⟮↑ₚ f⟯ ∨ K = ⊤ := by
  sorry

end RatFunc

end POLY
