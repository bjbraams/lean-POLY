/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Algebraic.Defs

import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Characterizations of real closed fields and uniqueness of the real closure

Mathlib's class `IsRealClosed R` is the real closedness of a field without a chosen order. Over
an ordered real closed field TauCeti proves the intermediate value property for polynomials
(`Polynomial.exists_root_Ioo_of_mul_neg`) and the existence of a real closure of every ordered
field (`TauCeti.RealClosure.exists_realClosure`). This file states the converse of the
intermediate value theorem, the characterization of real closed fields as the maximal real
(semireal) fields, and the uniqueness of the real closure (synopsis item 7.1).

## Main definitions

* `POLY.HasPolynomialIntermediateValue R`: the intermediate value property for polynomials
  over an ordered field.
* `POLY.IsRealClosure K R`: `R` is a real closure of the ordered field `K`, that is, a real
  closed algebraic extension whose unique ordering extends that of `K`.

## Main results

* `POLY.isRealClosed_iff_hasPolynomialIntermediateValue`: an ordered field is real closed if
  and only if it has the intermediate value property for polynomials.
* `POLY.isRealClosed_iff_isSemireal_and_maximal`: a field is real closed if and only if `-1`
  is not a sum of squares in it and in none of its proper algebraic extensions.
* `POLY.IsRealClosure.exists`: every ordered field has a real closure.
* `POLY.IsRealClosure.nonempty_algEquiv`, `POLY.IsRealClosure.subsingleton_algHom`: two real
  closures of `K` are isomorphic over `K`, by a unique isomorphism.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, §2.1, p. 34
  (Theorem 2.11).
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Definition 1.2.1 and
  Theorem 1.2.2, p. 9, and Theorem 1.3.2, p. 15.
* A. Prestel, C. N. Delzell, *Positive Polynomials*, Theorem 1.2.10, pp. 14–15.
-/

public section

open Polynomial

namespace POLY

universe u

section IntermediateValue

variable (R : Type*) [Field R] [LinearOrder R]

/-- An ordered field `R` has the *intermediate value property for polynomials* if every
polynomial `f ∈ R[x]` with `f(a) f(b) < 0` for some `a < b` has a root in the open interval
`(a, b)`. -/
def HasPolynomialIntermediateValue : Prop :=
  ∀ (f : R[X]) {a b : R}, a < b → f.eval a * f.eval b < 0 → ∃ c ∈ Set.Ioo a b, f.IsRoot c

variable {R}

theorem hasPolynomialIntermediateValue_def :
    HasPolynomialIntermediateValue R ↔
      ∀ (f : R[X]) {a b : R}, a < b → f.eval a * f.eval b < 0 →
        ∃ c ∈ Set.Ioo a b, f.IsRoot c :=
  Iff.rfl

/-- Elimination rule for the intermediate value property. -/
theorem HasPolynomialIntermediateValue.exists_isRoot (h : HasPolynomialIntermediateValue R)
    (f : R[X]) {a b : R} (hab : a < b) (hf : f.eval a * f.eval b < 0) :
    ∃ c ∈ Set.Ioo a b, f.IsRoot c :=
  h f hab hf

variable [IsStrictOrderedRing R]

/-- An ordered real closed field has the intermediate value property for polynomials
(Bochnak–Coste–Roy, Proposition 1.2.4, p. 11). This is TauCeti's
`Polynomial.exists_root_Ioo_of_mul_neg`. -/
theorem hasPolynomialIntermediateValue_of_isRealClosed [IsRealClosed R] :
    HasPolynomialIntermediateValue R :=
  fun f _ _ hab hf => f.exists_root_Ioo_of_mul_neg hab hf

/-- **Real closed fields and the intermediate value property.** An ordered field is real closed
if and only if every polynomial that takes values of opposite signs at two points `a < b` has a
root between them (Basu–Pollack–Roy, Theorem 2.11, p. 34). -/
theorem isRealClosed_iff_hasPolynomialIntermediateValue :
    IsRealClosed R ↔ HasPolynomialIntermediateValue R := by
  refine ⟨fun _ => hasPolynomialIntermediateValue_of_isRealClosed, fun h => ?_⟩
  sorry

end IntermediateValue

/-- **Real closed fields are the maximal real fields** (Artin–Schreier). A field `R` is real
closed if and only if `-1` is not a sum of squares in `R` and no proper algebraic extension of
`R` has this property: every algebraic extension `L` of `R` in which `-1` is not a sum of
squares is equal to `R` (Basu–Pollack–Roy, Theorem 2.11, p. 34; Bochnak–Coste–Roy,
Definition 1.2.1 and Theorem 1.2.2, p. 9; Prestel–Delzell, Theorem 1.2.10, pp. 14–15). The
extensions range over the universe of `R`. -/
theorem isRealClosed_iff_isSemireal_and_maximal {R : Type u} [Field R] :
    IsRealClosed R ↔ IsSemireal R ∧
      ∀ (L : Type u) [Field L] [Algebra R L], Algebra.IsAlgebraic R L → IsSemireal L →
        Function.Surjective (algebraMap R L) := by
  sorry

section RealClosure

variable (K R : Type*) [Field K] [LinearOrder K] [Field R] [Algebra K R]

/-- A field `R` with a `K`-algebra structure is a *real closure* of the ordered field `K` if `R`
is real closed, algebraic over `K`, and the unique ordering of `R` extends that of `K`: the
image of every nonnegative element of `K` is a square in `R`. -/
structure IsRealClosure : Prop where
  /-- The field `R` is real closed. -/
  isRealClosed : IsRealClosed R
  /-- The field `R` is algebraic over `K`. -/
  isAlgebraic : Algebra.IsAlgebraic K R
  /-- The ordering of `R`, whose nonnegative elements are the squares, extends that of `K`. -/
  isSquare_algebraMap_of_nonneg : ∀ x : K, 0 ≤ x → IsSquare (algebraMap K R x)

variable {K R}

theorem isRealClosure_iff :
    IsRealClosure K R ↔ IsRealClosed R ∧ Algebra.IsAlgebraic K R ∧
      ∀ x : K, 0 ≤ x → IsSquare (algebraMap K R x) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- For a real closure `R` of `K` and any ordering of `R` compatible with its ring structure,
the embedding of `K` into `R` is strictly monotone. -/
theorem IsRealClosure.strictMono_algebraMap [IsStrictOrderedRing K] [LinearOrder R]
    [IsStrictOrderedRing R] (h : IsRealClosure K R) : StrictMono (algebraMap K R) := by
  refine Monotone.strictMono_of_injective (fun x y hxy => ?_) (algebraMap K R).injective
  have := (h.isSquare_algebraMap_of_nonneg _ (sub_nonneg.2 hxy)).nonneg
  rwa [map_sub, sub_nonneg] at this

/-- **Existence of the real closure.** Every ordered field `K` has a real closure in its own
universe (Bochnak–Coste–Roy, Theorem 1.3.2, p. 15). This restates TauCeti's
`TauCeti.RealClosure.exists_realClosure`. -/
theorem IsRealClosure.exists (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (R : Type u) (_ : Field R) (_ : Algebra K R), IsRealClosure K R := by
  obtain ⟨R, field, order, hso, hrc, ι, hmono, halg⟩ := TauCeti.RealClosure.exists_realClosure K
  let := field
  let := order
  let := ι.toAlgebra
  exact ⟨R, field, ι.toAlgebra, hrc, halg, fun x hx =>
    IsRealClosed.nonneg_iff_isSquare.1 (by
      have h := hmono.monotone hx
      rw [map_zero] at h
      exact h)⟩

variable [IsStrictOrderedRing K]

/-- **Uniqueness of the real closure: existence of an isomorphism.** Two real closures of an
ordered field `K` are isomorphic as `K`-algebras (Bochnak–Coste–Roy, Theorem 1.3.2, p. 15). -/
theorem IsRealClosure.nonempty_algEquiv {R₁ R₂ : Type*} [Field R₁] [Field R₂] [Algebra K R₁]
    [Algebra K R₂] (h₁ : IsRealClosure K R₁) (h₂ : IsRealClosure K R₂) :
    Nonempty (R₁ ≃ₐ[K] R₂) := by
  sorry

/-- **Uniqueness of the real closure: rigidity.** There is at most one `K`-algebra
homomorphism from a real closure of `K` to another; in particular the isomorphism of
`IsRealClosure.nonempty_algEquiv` is unique (Bochnak–Coste–Roy, Theorem 1.3.2, p. 15). -/
theorem IsRealClosure.subsingleton_algHom {R₁ R₂ : Type*} [Field R₁] [Field R₂] [Algebra K R₁]
    [Algebra K R₂] (h₁ : IsRealClosure K R₁) (h₂ : IsRealClosure K R₂) :
    Subsingleton (R₁ →ₐ[K] R₂) := by
  sorry

/-- Two real closures of `K` are isomorphic over `K` by a unique isomorphism. -/
theorem IsRealClosure.existsUnique_algEquiv {R₁ R₂ : Type*} [Field R₁] [Field R₂]
    [Algebra K R₁] [Algebra K R₂] (h₁ : IsRealClosure K R₁) (h₂ : IsRealClosure K R₂) :
    ∃! _ : R₁ ≃ₐ[K] R₂, True := by
  obtain ⟨e⟩ := h₁.nonempty_algEquiv h₂
  have := h₁.subsingleton_algHom h₂
  exact ⟨e, trivial, fun e' _ => AlgEquiv.coe_toAlgHom_injective (Subsingleton.elim _ _)⟩

end RealClosure

end POLY
