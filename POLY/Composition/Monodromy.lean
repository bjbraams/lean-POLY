/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import POLY.Composition.SeparatedDifference
public import POLY.Composition.Luroth

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.GaloisGroups.Blocks
import TauCeti.FieldTheory.GaloisGroups.MultipleTransitivity

/-!
# The monodromy group of a polynomial

For a polynomial `f` over a field `L` and an indeterminate `t`, the **monodromy group** of `f`
is the Galois group of `f(Y) - t` over the rational function field `L(t)`, acting on the roots
(Schinzel, §1.5, Convention 1). This file sets up the polynomial `f(Y) - t`
(`POLY.Polynomial.monodromyPoly`), shows that it is irreducible, and separable when
`deg f` is invertible in `L`, and proves the half of Schinzel's Lemma 5 used in Fried's
theorem: if the monodromy group is doubly transitive, then `(f(x) - f(y)) / (x - y)` is
irreducible.

The proof of the last statement uses TauCeti's criterion
`TauCeti.is_two_pretransitive_iff_irreducible_divByMonic`: double transitivity is the
irreducibility of `(f(Y) - t) / (Y - ξ)` over `L(t)(ξ)` for a root `ξ`. The separated difference
specializes to this quotient under `x ↦ Y`, `y ↦ ξ`, and a factor of the separated difference
of positive degree in `x` stays of positive degree under any such specialization, because the
leading coefficient in `x` of the separated difference is the constant leading coefficient of
`f`.

## Main definitions

* `POLY.Polynomial.monodromyPoly f`: the polynomial `f(Y) - t` over `L(t)`.

## Main results

* `POLY.Polynomial.irreducible_monodromyPoly`: `f(Y) - t` is irreducible (Gauss's lemma: it is
  linear in `t`).
* `POLY.Polynomial.separable_monodromyPoly`: it is separable if `deg f ≠ 0` in `L`.
* `POLY.Polynomial.irreducible_separatedDifference_of_isMultiplyPretransitive`: double
  transitivity of the monodromy group implies irreducibility of the separated difference.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.5, Convention 1 and Lemma 5, p. 55.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- The polynomial `f(Y) - t` over the rational function field `L(t)`, whose Galois group is the
monodromy group of `f`. -/
noncomputable def monodromyPoly (f : L[X]) : (RatFunc L)[X] :=
  f.map (algebraMap L (RatFunc L)) - C RatFunc.X

/-- The defining formula of `f(Y) - t`. -/
theorem monodromyPoly_def (f : L[X]) :
    monodromyPoly f = f.map (algebraMap L (RatFunc L)) - C RatFunc.X := by
  rw [monodromyPoly]

/-- Evaluation of `f(Y) - t` at an element of an `L(t)`-algebra. -/
theorem aeval_monodromyPoly (f : L[X]) {A : Type*} [CommRing A] [Algebra (RatFunc L) A]
    (y : A) : aeval y (monodromyPoly f) =
      f.eval₂ ((algebraMap (RatFunc L) A).comp (algebraMap L (RatFunc L))) y -
        algebraMap (RatFunc L) A RatFunc.X := by
  rw [monodromyPoly, map_sub, aeval_C, aeval_def, eval₂_map]

/-- The image of `f(Y) - t` under a ring homomorphism out of `L(t)`. -/
theorem map_monodromyPoly (f : L[X]) {A : Type*} [CommRing A] (φ : RatFunc L →+* A) :
    (monodromyPoly f).map φ = f.map (φ.comp (algebraMap L (RatFunc L))) - C (φ RatFunc.X) := by
  rw [monodromyPoly, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]

/-- `f(Y) - t` has the degree of `f`. -/
theorem natDegree_monodromyPoly (f : L[X]) :
    (monodromyPoly f).natDegree = f.natDegree := by
  rw [monodromyPoly, natDegree_sub_C, natDegree_map]

/-- **`f(Y) - t` is irreducible over `L(t)`** for nonconstant `f`: as a polynomial over `L[Y]`
in `t` it is linear with coprime coefficients, and Gauss's lemma passes to `L(t)`. -/
theorem irreducible_monodromyPoly {f : L[X]} (hf : 0 < f.natDegree) :
    Irreducible (monodromyPoly f) := by
  set P₀ : L[X][X] := f.map C - C X
  have hP₀ : P₀.map (algebraMap L[X] (RatFunc L)) = monodromyPoly f := by
    rw [Polynomial.map_sub, Polynomial.map_map, map_C, RatFunc.algebraMap_X, monodromyPoly,
      ← algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hprim : P₀.IsPrimitive := by
    intro r hr
    have h := (C_dvd_iff_dvd_coeff r P₀).1 hr f.natDegree
    rw [coeff_sub, coeff_map, coeff_C, ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)),
      sub_zero, coeff_natDegree] at h
    exact isUnit_of_dvd_unit h
      (isUnit_C.2 (isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hf))))
  have hirr : Irreducible P₀ := by
    refine (MulEquiv.irreducible_iff (Bivariate.swap (R := L)).toMulEquiv).1 ?_
    have hs : (Bivariate.swap (R := L)).toMulEquiv P₀ = Bivariate.swap P₀ := rfl
    rw [hs, map_sub, Bivariate.swap_map_C, Bivariate.swap_X, ← neg_sub]
    exact (Associated.refl _).neg_right.irreducible (irreducible_X_sub_C f)
  rw [← hP₀]
  exact hprim.irreducible_iff_irreducible_map_fraction_map.1 hirr

/-- **`f(Y) - t` is separable** when `deg f` is nonzero in `L`. -/
theorem separable_monodromyPoly {f : L[X]} (hf : 0 < f.natDegree) (hn : (f.natDegree : L) ≠ 0) :
    (monodromyPoly f).Separable := by
  rw [separable_iff_derivative_ne_zero (irreducible_monodromyPoly hf), monodromyPoly,
    derivative_sub, derivative_C, sub_zero, derivative_map, Ne,
    Polynomial.map_eq_zero_iff (algebraMap L (RatFunc L)).injective]
  intro h
  have := congrArg (·.coeff (f.natDegree - 1)) h
  simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel hf] at this
  rw [Nat.cast_sub hf, Nat.cast_one, sub_add_cancel, coeff_natDegree, mul_eq_zero] at this
  exact this.elim (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hf)) hn

section Specialization

/-- The separated difference as a polynomial in `x` over `L[y]`, via
`MvPolynomial.finSuccEquiv`: then `x` is the outer variable and `y` is `X 0`. -/
theorem finSuccEquiv_separatedDifference_mul (f : L[X]) :
    MvPolynomial.finSuccEquiv L 1 (separatedDifference f) * (X - C (MvPolynomial.X 0)) =
      f.map (algebraMap L (MvPolynomial (Fin 1) L)) - C (aeval (MvPolynomial.X 0) f) := by
  have e : ∀ v : MvPolynomial (Fin 2) L, f.eval₂ MvPolynomial.C v = aeval v f := fun v ↦ by
    rw [aeval_def, MvPolynomial.algebraMap_eq]
  have h := congrArg (MvPolynomial.finSuccEquiv L 1) (separatedDifference_mul f)
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [e, e, map_mul, map_sub, map_sub, ← aeval_algHom_apply, ← aeval_algHom_apply,
    MvPolynomial.finSuccEquiv_X_zero, h1,
    MvPolynomial.finSuccEquiv_X_succ, ← algebraMap_eq, aeval_algebraMap_apply,
    ← aeval_map_algebraMap (MvPolynomial (Fin 1) L), aeval_X_left_apply, algebraMap_eq] at h
  exact h

/-- The leading coefficient in `x` of the separated difference is the leading coefficient of
`f`, a constant. -/
theorem leadingCoeff_finSuccEquiv_separatedDifference {f : L[X]} (hf : 0 < f.natDegree) :
    (MvPolynomial.finSuccEquiv L 1 (separatedDifference f)).leadingCoeff =
      MvPolynomial.C f.leadingCoeff := by
  have h := congrArg leadingCoeff (finSuccEquiv_separatedDifference_mul f)
  rw [leadingCoeff_mul_monic (monic_X_sub_C _), leadingCoeff_sub_of_degree_lt,
    MvPolynomial.algebraMap_eq, leadingCoeff_map_of_injective (MvPolynomial.C_injective _ _)] at h
  · exact h
  · refine degree_C_le.trans_lt ?_
    rw [degree_map_eq_of_injective (algebraMap L _).injective,
      degree_eq_natDegree (ne_zero_of_natDegree_gt hf)]
    exact_mod_cast hf

/-- **Factors of the separated difference stay nonconstant under specialization of `y`.** If
`A ∣ sd(f)` and the image of `A` under `x ↦ X`, `y ↦ ρ(y)` (for a ring homomorphism `ρ` to a
field) is a unit, then `A` is a unit. -/
theorem isUnit_of_isUnit_map_finSuccEquiv {f : L[X]} (hf : 0 < f.natDegree)
    {A B : MvPolynomial (Fin 2) L} (hAB : A * B = separatedDifference f) {M : Type*} [Field M]
    (ρ : MvPolynomial (Fin 1) L →+* M)
    (hu : IsUnit ((MvPolynomial.finSuccEquiv L 1 A).map ρ)) : IsUnit A := by
  set Ψ := MvPolynomial.finSuccEquiv L 1
  have hlc := congrArg leadingCoeff (congrArg Ψ hAB)
  rw [map_mul, leadingCoeff_mul, leadingCoeff_finSuccEquiv_separatedDifference hf] at hlc
  have hA : IsUnit (Ψ A).leadingCoeff := isUnit_of_mul_isUnit_left (hlc ▸ (isUnit_iff_ne_zero.2
    (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hf))).map MvPolynomial.C)
  have hdeg := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_map_of_leadingCoeff_ne_zero ρ (hA.map ρ).ne_zero] at hdeg
  rw [← Ψ.symm_apply_apply A, eq_C_of_natDegree_eq_zero hdeg]
  rw [leadingCoeff, hdeg] at hA
  exact (isUnit_C.2 hA).map Ψ.symm

end Specialization

/-- **Double transitivity of the monodromy group implies irreducibility of the separated
difference** (Schinzel, Lemma 5, p. 55, one direction). -/
theorem irreducible_separatedDifference_of_isMultiplyPretransitive {f : L[X]}
    (hf : 2 ≤ f.natDegree) (hsep : (monodromyPoly f).Separable)
    (h2 : MulAction.IsMultiplyPretransitive (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) 2) :
    Irreducible (separatedDifference f) := by
  set K := RatFunc L
  have hirr := irreducible_monodromyPoly (f := f) (by omega)
  have hdeg : 1 < (monodromyPoly f).natDegree := by
    rw [natDegree_monodromyPoly]; omega
  obtain ⟨x⟩ : Nonempty ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) := by
    rw [← Fintype.card_pos_iff, card_rootSet_eq_natDegree hsep (SplittingField.splits _)]
    omega
  have hq := (TauCeti.is_two_pretransitive_iff_irreducible_divByMonic hirr hsep hdeg x).1 h2
  set E := (monodromyPoly f).SplittingField
  set M := IntermediateField.adjoin K {(x : E)}
  set g := IntermediateField.AdjoinSimple.gen K (x : E)
  let ρ : MvPolynomial (Fin 1) L →+* M :=
    MvPolynomial.eval₂Hom ((algebraMap K M).comp (algebraMap L K)) ![g]
  let Φ : MvPolynomial (Fin 2) L →+* M[X] :=
    (mapRingHom ρ).comp (MvPolynomial.finSuccEquiv L 1).toRingEquiv.toRingHom
  have hroot : f.eval₂ ((algebraMap K M).comp (algebraMap L K)) g = algebraMap K M RatFunc.X := by
    have hx := (mem_rootSet'.1 x.2).2
    rw [aeval_monodromyPoly, sub_eq_zero] at hx
    apply (algebraMap M E).injective
    rw [hom_eval₂, IntermediateField.AdjoinSimple.algebraMap_gen, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq, hx, ← IsScalarTower.algebraMap_apply]
  have hΦ : Φ (separatedDifference f) * (X - C g) = (monodromyPoly f).map (algebraMap K M) := by
    have h := congrArg (mapRingHom ρ) (finSuccEquiv_separatedDifference_mul f)
    rw [map_mul, map_sub, map_sub, coe_mapRingHom, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_map, aeval_def, hom_eval₂] at h
    simp only [ρ, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_comp_C, hroot] at h
    rw [map_monodromyPoly]
    exact h
  have hΦ' : Φ (separatedDifference f) = (monodromyPoly f).map (algebraMap K M) /ₘ (X - C g) := by
    refine mul_right_cancel₀ (X_sub_C_ne_zero g) ?_
    rw [hΦ, mul_comm (_ /ₘ _), mul_divByMonic_eq_iff_isRoot.2]
    rw [IsRoot, ← hΦ, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]
  refine ⟨fun hu ↦ ?_, fun A B hAB ↦ ?_⟩
  · have := natDegree_le_one_of_isUnit_separatedDifference hu
    omega
  · rw [hAB, map_mul] at hΦ'
    rcases hq.isUnit_or_isUnit hΦ'.symm with h | h
    · exact Or.inl (isUnit_of_isUnit_map_finSuccEquiv (by omega) hAB.symm ρ h)
    · exact Or.inr (isUnit_of_isUnit_map_finSuccEquiv (by omega) ((mul_comm A B) ▸ hAB.symm) ρ h)

section Primitive

variable {E : Type*} [Field E] [Algebra L E]

/-- The embedding `L(T) → E`, `T ↦ x`, for `x` transcendental over `L`. -/
noncomputable def ratFuncLift {x : E} (hx : Transcendental L x) : RatFunc L →ₐ[L] E :=
  RatFunc.liftAlgHom (aeval x) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    ((injective_iff_map_eq_zero _).2 fun _ h ↦ by_contra fun h0 ↦ hx ⟨_, h0, h⟩))

/-- The embedding `L(T) → E`, `T ↦ x`, on polynomials. -/
theorem ratFuncLift_algebraMap {x : E} (hx : Transcendental L x) (p : L[X]) :
    ratFuncLift hx (algebraMap L[X] (RatFunc L) p) = aeval x p := by
  simpa [ratFuncLift] using RatFunc.liftAlgHom_apply_div (aeval x) _ p 1

variable [Algebra (RatFunc L) E] [IsScalarTower L (RatFunc L) E]

/-- A root `x` of `f(Y) - t` in an extension of `L(t)` is transcendental over `L`, since
`f(x) = t` is. -/
theorem transcendental_of_aeval_eq {f : L[X]} {x : E}
    (hx : aeval x f = algebraMap (RatFunc L) E RatFunc.X) : Transcendental L x := by
  have h : Transcendental L (aeval x f) := by
    rw [hx, transcendental_algebraMap_iff (algebraMap (RatFunc L) E).injective]
    exact RatFunc.transcendental_X
  exact (transcendental_aeval_iff.1 h).1

/-- **Indecomposability and intermediate fields of the monodromy extension**: if `f` is
indecomposable and `x` is a root of `f(Y) - t` in an extension `E` of `L(t)`, then no field lies
strictly between `L(t)` and `L(t, x)`. The fields between `L(t) = L(f(x))` and `L(t, x) = L(x)`
correspond to the fields between `L(f(T))` and `L(T)` under `T ↦ x`, and Lüroth's theorem
(`POLY.RatFunc.indecomposable_iff_forall_le`) applies. -/
theorem eq_bot_or_eq_adjoin_of_indecomposable {f : L[X]} (hf : 2 ≤ f.natDegree)
    (hI : Indecomposable f) {x : E} (hx : aeval x f = algebraMap (RatFunc L) E RatFunc.X)
    {M : IntermediateField (RatFunc L) E} (hM : M ≤ IntermediateField.adjoin (RatFunc L) {x}) :
    M = ⊥ ∨ M = IntermediateField.adjoin (RatFunc L) {x} := by
  set K := RatFunc L
  have ht := transcendental_of_aeval_eq hx
  set ψ := ratFuncLift ht
  have hψX : ψ RatFunc.X = x := by
    rw [← RatFunc.algebraMap_X, ratFuncLift_algebraMap, aeval_X]
  have hψf : ψ (algebraMap L[X] K f) = algebraMap K E RatFunc.X := by
    rw [ratFuncLift_algebraMap, hx]
  -- the image of `K` lies in the range of `ψ`
  have hK : ∀ r : K, algebraMap K E r ∈ ψ.fieldRange := by
    intro r
    have hle : IntermediateField.adjoin L {(RatFunc.X : K)} ≤
        ψ.fieldRange.comap (IsScalarTower.toAlgHom L K E) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨_, hψf⟩
    rw [RatFunc.adjoin_X] at hle
    exact hle (IntermediateField.mem_top (x := r))
  set S : IntermediateField K E := ψ.fieldRange.toSubfield.toIntermediateField hK
  have hxS : IntermediateField.adjoin K {x} ≤ S := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨_, hψX⟩
  have hcomap : ∀ (N : IntermediateField L E) (r : K), r ∈ N.comap ψ ↔ ψ r ∈ N :=
    fun _ _ ↦ Iff.rfl
  set M' := (M.restrictScalars L).comap ψ
  have hfM' : IntermediateField.adjoin L {algebraMap L[X] K f} ≤ M' := by
    rw [IntermediateField.adjoin_simple_le_iff]
    rw [hcomap, IntermediateField.mem_restrictScalars, hψf]
    exact M.algebraMap_mem _
  rcases (RatFunc.indecomposable_iff_forall_le hf).1 hI M' hfM' with h | h
  · refine Or.inl (eq_bot_iff.2 fun m hm ↦ ?_)
    obtain ⟨r, rfl⟩ := hxS (hM hm)
    have hr : r ∈ IntermediateField.adjoin L {algebraMap L[X] K f} := h ▸ hm
    have hle : IntermediateField.adjoin L {algebraMap L[X] K f} ≤
        ((⊥ : IntermediateField K E).restrictScalars L).comap ψ := by
      rw [IntermediateField.adjoin_simple_le_iff]
      rw [hcomap, IntermediateField.mem_restrictScalars, hψf]
      exact IntermediateField.algebraMap_mem _ _
    exact hle hr
  · refine Or.inr (le_antisymm hM ?_)
    rw [IntermediateField.adjoin_simple_le_iff, ← hψX]
    exact (h ▸ IntermediateField.mem_top : RatFunc.X ∈ M')

end Primitive

/-- **The monodromy group of an indecomposable polynomial is primitive** (Schinzel, Lemma 4,
p. 54, one direction), via the Galois correspondence between blocks and intermediate fields
(`TauCeti.isPreprimitive_iff_isAtom_adjoin_simple`). -/
theorem isPreprimitive_monodromy {f : L[X]} (hf : 2 ≤ f.natDegree) (hI : Indecomposable f)
    (hsep : (monodromyPoly f).Separable) :
    MulAction.IsPreprimitive (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) := by
  have hirr := irreducible_monodromyPoly (f := f) (by omega)
  have hdeg : 1 < (monodromyPoly f).natDegree := by rw [natDegree_monodromyPoly]; omega
  obtain ⟨x⟩ : Nonempty ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) := by
    rw [← Fintype.card_pos_iff, card_rootSet_eq_natDegree hsep (SplittingField.splits _)]
    omega
  have hx := (mem_rootSet'.1 x.2).2
  have hx' : aeval (x : (monodromyPoly f).SplittingField) f =
      algebraMap (RatFunc L) _ RatFunc.X := by
    rwa [aeval_monodromyPoly, sub_eq_zero, ← IsScalarTower.algebraMap_eq, ← aeval_def] at hx
  rw [TauCeti.isPreprimitive_iff_isAtom_adjoin_simple hirr hsep hdeg x]
  refine ⟨fun hbot ↦ ?_, fun M hM ↦ ?_⟩
  · obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1
      (IntermediateField.adjoin_simple_eq_bot_iff.1 hbot)
    rw [← hr, aeval_algebraMap_apply,
      map_eq_zero_iff _ (algebraMap (RatFunc L) (monodromyPoly f).SplittingField).injective,
      coe_aeval_eq_eval] at hx
    have := degree_eq_one_of_irreducible_of_root hirr hx
    rw [degree_eq_natDegree hirr.ne_zero] at this
    norm_cast at this
    omega
  · exact (eq_bot_or_eq_adjoin_of_indecomposable hf hI hx' hM.le).resolve_right hM.ne

end Polynomial

end POLY
