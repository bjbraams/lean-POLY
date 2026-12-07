/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic
public import POLY.Galois.Radical

import Mathlib.RingTheory.Polynomial.Vieta
import POLY.Galois.QuinticExamples
import POLY.Galois.SplittingField
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# The general polynomial and the theorem of Abel and Ruffini

Let `F` be a field, `t₁, …, tₙ` independent indeterminates and `s₁, …, sₙ` their elementary
symmetric polynomials, and let `K = F(t₁, …, tₙ)` be the field of rational functions, the
fraction field of `MvPolynomial (Fin n) F`. The symmetric group `Sₙ` acts on `K` by permuting
the `tᵢ` (`POLY.MvPolynomial.permAlgEquivHom`). Then:

* the fixed field of `Sₙ` is `F(s₁, …, sₙ)`, so `K / F(s₁, …, sₙ)` is Galois with group `Sₙ`;
* the general polynomial `∏ᵢ (x - tᵢ)` has coefficients in `F(s₁, …, sₙ)`, is irreducible over
  it and has Galois group `Sₙ`;
* equivalently, for independent indeterminates `a₁, …, aₙ`, the polynomial
  `xⁿ + a₁ xⁿ⁻¹ + ⋯ + aₙ` has Galois group `Sₙ` over `F(a₁, …, aₙ)`
  (`POLY.Polynomial.genericPolynomial`);
* (**Abel–Ruffini**) in characteristic `0` and for `n ≥ 5` the general polynomial is not solvable
  by radicals over `F(a₁, …, aₙ)`;
* `x⁵ - 4x + 2`, `x⁵ - 6x + 3` and `x⁵ - 10x + 5` have Galois group `S₅` over `ℚ` and are not
  solvable by radicals.

"Galois group `Sₙ`" is TauCeti's `Polynomial.HasFullSymmetricGaloisGroup`: the polynomial is
separable and every permutation of its roots in a splitting field comes from a Galois
automorphism. The algebraic independence of `s₁, …, sₙ` is TauCeti's
`MvPolynomial.algebraicIndependent_esymm`. The fixed field of `Sₙ` is identified by counting
degrees, without the fundamental theorem on symmetric functions: `F(t)` is a splitting field over
`F(s)` of `∏ᵢ (x - tᵢ)`, so `[F(t) : F(s)] ∣ n!`
(`POLY.Polynomial.IsSplittingField.finrank_dvd_factorial_natDegree`), while
`[F(t) : F(t)^{Sₙ}] = n!` by Artin's theorem (Mathlib's `FixedPoints.finrank_eq_card`) and
`F(s) ⊆ F(t)^{Sₙ}`. Irreducibility follows from the transitivity of the Galois action (TauCeti's
`TauCeti.isPretransitive_iff_irreducible`), and the criterion for irreducible polynomials of
prime degree over `ℚ` with exactly two nonreal roots is Mathlib's
`Polynomial.Gal.galActionHom_bijective_of_prime_degree`, applied to the three quintics through
`POLY.Polynomial.hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C`.

## Main definitions

* `POLY.MvPolynomial.permAlgEquivHom`: the action of `Sₙ` on `F(t₁, …, tₙ)`.
* `POLY.MvPolynomial.symmetricSubfield`: the subfield `F(s₁, …, sₙ)`.
* `POLY.Polynomial.genericPolynomial`: `xⁿ + a₁ xⁿ⁻¹ + ⋯ + aₙ` over `F(a₁, …, aₙ)`.
* `POLY.MvPolynomial.genericEquiv`: the isomorphism `F(a₁, …, aₙ) ≃ F(s₁, …, sₙ)`,
  `aᵢ ↦ (-1)^{i+1} s_{i+1}`, carrying the general polynomial to `∏ᵢ (x - tᵢ)`.

## Main results

* `POLY.MvPolynomial.fixedField_range_permAlgEquivHom`: the fixed field of `Sₙ` is
  `F(s₁, …, sₙ)`.
* `POLY.MvPolynomial.isGalois_symmetricSubfield`, `POLY.MvPolynomial.natCard_algEquiv`: the
  extension `F(t)/F(s)` is Galois of degree `n!`.
* `POLY.MvPolynomial.exists_irreducible_hasFullSymmetricGaloisGroup`: `∏ᵢ (x - tᵢ)` is
  irreducible over `F(s)` with Galois group `Sₙ`.
* `POLY.Polynomial.hasFullSymmetricGaloisGroup_map_iff`: Galois group `Sₙ` is invariant under
  isomorphisms of the base field.
* `POLY.Polynomial.hasFullSymmetricGaloisGroup_genericPolynomial`,
  `POLY.Polynomial.irreducible_genericPolynomial`.
* `POLY.Polynomial.not_solvableByRadicals_of_hasFullSymmetricGaloisGroup`: a polynomial of
  degree at least `5` with Galois group `Sₙ` is not solvable by radicals in characteristic `0`.
* `POLY.Polynomial.not_solvableByRadicals_genericPolynomial`: the Abel–Ruffini theorem.
* `POLY.Polynomial.hasFullSymmetricGaloisGroup_X_pow_five_sub_four_mul_X_add_two` and the two
  other quintic examples.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), Lemma 18.13 and Theorem 18.15,
  p. 210, Theorem 18.16, p. 211, Lemma 15.9, p. 176, and Theorem 15.10, p. 177.
* S. Lang, *Algebra*, revised 3rd ed., Springer GTM 211 (2002), Chapter VI, §2, Examples 4,
  p. 272, and 6, p. 273.
* J.-P. Escofier, *Galois Theory*, Springer GTM 204 (2001), §12.3, pp. 209–210, and §12.5.4,
  p. 211.
* S. Roman, *Field Theory*, 2nd ed., Springer GTM 158 (2006), Theorem 7.2.3, p. 176.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace MvPolynomial

variable (F : Type*) [Field F] (n : ℕ)

/-- The field `F(t₁, …, tₙ)` of rational functions. -/
local notation "E" => FractionRing (MvPolynomial (Fin n) F)

/-- The action of `Sₙ` on `MvPolynomial (Fin n) F` by renaming the variables. -/
noncomputable def renameEquivHom : Equiv.Perm (Fin n) →* (MvPolynomial (Fin n) F ≃ₐ[F]
    MvPolynomial (Fin n) F) where
  toFun σ := _root_.MvPolynomial.renameEquiv F σ
  map_one' := _root_.MvPolynomial.renameEquiv_refl F
  map_mul' σ τ := by
    rw [Equiv.Perm.mul_def, ← _root_.MvPolynomial.renameEquiv_trans]
    rfl

/-- The action of `Sₙ` on the field `F(t₁, …, tₙ)` of rational functions by permuting the
variables `tᵢ`. -/
noncomputable def permAlgEquivHom : Equiv.Perm (Fin n) →*
    (FractionRing (MvPolynomial (Fin n) F) ≃ₐ[F] FractionRing (MvPolynomial (Fin n) F)) :=
  (IsFractionRing.fieldEquivOfAlgEquivHom F (FractionRing (MvPolynomial (Fin n) F))).comp
    (renameEquivHom F n)

/-- The subfield `F(s₁, …, sₙ)` of `F(t₁, …, tₙ)` generated by the elementary symmetric
polynomials `s₁, …, sₙ`. -/
noncomputable def symmetricSubfield : IntermediateField F (FractionRing (MvPolynomial (Fin n) F)) :=
  adjoin F (Set.range fun i : Fin n ↦
    algebraMap (MvPolynomial (Fin n) F) _ (_root_.MvPolynomial.esymm (Fin n) F (i + 1)))

/-- The action of `Sₙ` on `F(t₁, …, tₙ)` renames the variables of a polynomial. -/
theorem permAlgEquivHom_algebraMap (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) F) :
    permAlgEquivHom F n σ (algebraMap _ E p) = algebraMap _ E (_root_.MvPolynomial.rename σ p) := by
  simp [permAlgEquivHom, renameEquivHom]

/-- The action of `Sₙ` on `F(t₁, …, tₙ)` is faithful. -/
theorem permAlgEquivHom_injective : Function.Injective (permAlgEquivHom F n) := by
  refine (IsFractionRing.fieldEquivOfAlgEquivHom_injective F _ F E).comp fun σ τ h ↦ ?_
  ext i
  have := congrArg (fun e : MvPolynomial (Fin n) F ≃ₐ[F] _ ↦ e (_root_.MvPolynomial.X i)) h
  simp only [renameEquivHom, MonoidHom.coe_mk, OneHom.coe_mk, _root_.MvPolynomial.renameEquiv_apply,
    _root_.MvPolynomial.rename_X, _root_.MvPolynomial.X_inj] at this
  rw [this]

/-- The variable `tᵢ` of `F(t₁, …, tₙ)`. -/
noncomputable abbrev var (i : Fin n) : E :=
  algebraMap (MvPolynomial (Fin n) F) E (_root_.MvPolynomial.X i)

/-- The variable `tᵢ` of `F(t₁, …, tₙ)`. -/
noncomputable abbrev ratVar (i : Fin n) : FractionRing (MvPolynomial (Fin n) F) :=
  algebraMap (MvPolynomial (Fin n) F) _ (_root_.MvPolynomial.X i)

/-- Evaluating a polynomial at the variables `tᵢ` of `F(t₁, …, tₙ)` is the inclusion. -/
theorem aeval_ratVar (p : MvPolynomial (Fin n) F) :
    _root_.MvPolynomial.aeval (ratVar F n) p = algebraMap _ E p := by
  induction p using _root_.MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n) F) E]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The elementary symmetric polynomials `s_j`, `j ≤ n`, lie in `F(s₁, …, sₙ)`. -/
theorem algebraMap_esymm_mem {j : ℕ} (hj : j ≤ n) :
    algebraMap _ E (_root_.MvPolynomial.esymm (Fin n) F j) ∈ symmetricSubfield F n := by
  rcases j with _ | j
  · simp
  · exact subset_adjoin _ _ ⟨⟨j, by omega⟩, rfl⟩

/-- The general polynomial `∏ᵢ (x - tᵢ)` has degree `n`. -/
theorem natDegree_prod_X_sub_C_ratVar : (∏ i : Fin n, (X - C (ratVar F n i))).natDegree = n := by
  rw [natDegree_prod _ _ fun i _ ↦ X_sub_C_ne_zero _]
  simp

/-- The coefficients of `∏ᵢ (x - tᵢ)` lie in `F(s₁, …, sₙ)`: they are `± s_j`. -/
theorem coeff_prod_X_sub_C_ratVar_mem (k : ℕ) :
    (∏ i : Fin n, (X - C (ratVar F n i))).coeff k ∈ symmetricSubfield F n := by
  have hprod : (∏ i : Fin n, (X - C (ratVar F n i))) =
      ((Finset.univ.val.map (ratVar F n)).map fun t ↦ X - C t).prod := by
    rw [Multiset.map_map]; rfl
  rcases le_or_gt k n with hk | hk
  · rw [hprod, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
    have hcard : (Multiset.map (ratVar F n) Finset.univ.val).card = n := by simp
    rw [hcard, ← _root_.MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin n) F (n - k)
      (ratVar F n), aeval_ratVar]
    exact algebraMap_esymm_mem F n (Nat.sub_le n k)
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_prod_X_sub_C_ratVar])]
    exact zero_mem _

/-- `∏ᵢ (x - tᵢ)` is the image of a polynomial over `F(s₁, …, sₙ)`. -/
theorem exists_map_eq_prod : ∃ f : (symmetricSubfield F n)[X],
    f.map (algebraMap (symmetricSubfield F n) E) = ∏ i : Fin n, (X - C (ratVar F n i)) :=
  (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun k ↦
    ⟨⟨_, coeff_prod_X_sub_C_ratVar_mem F n k⟩, rfl⟩)

/-- `F(t₁, …, tₙ)` is generated by the `tᵢ` over `F(s₁, …, sₙ)`. -/
theorem adjoin_range_ratVar : adjoin (symmetricSubfield F n) (Set.range (ratVar F n)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) F) z
  have key : ∀ p : MvPolynomial (Fin n) F,
      algebraMap _ E p ∈ adjoin (symmetricSubfield F n) (Set.range (ratVar F n)) := by
    intro p
    induction p using _root_.MvPolynomial.induction_on with
    | C a =>
      rw [← _root_.MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ (⟨_, (symmetricSubfield F n).algebraMap_mem a⟩ :
        symmetricSubfield F n)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (subset_adjoin _ _ ⟨i, rfl⟩)
  exact div_mem (key a) (key b)

/-- `F(t₁, …, tₙ)` is a splitting field over `F(s₁, …, sₙ)` of the general polynomial. -/
theorem isSplittingField_of_map_eq_prod {f : (symmetricSubfield F n)[X]}
    (hf : f.map (algebraMap (symmetricSubfield F n) E) = ∏ i : Fin n, (X - C (ratVar F n i))) :
    IsSplittingField (symmetricSubfield F n) E f := by
  rw [isSplittingField_iff_intermediateField]
  refine ⟨hf ▸ Splits.prod fun i _ ↦ Splits.X_sub_C _, ?_⟩
  rw [eq_top_iff, ← adjoin_range_ratVar]
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨i, rfl⟩
  rw [mem_rootSet, aeval_def, eval₂_eq_eval_map, hf, eval_prod]
  refine ⟨fun h ↦ ?_, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)⟩
  have := congrArg natDegree (congrArg (Polynomial.map (algebraMap _ E)) h)
  rw [hf, Polynomial.map_zero, natDegree_prod_X_sub_C_ratVar, natDegree_zero] at this
  exact (Fin.pos i).ne' this

/-- The elementary symmetric polynomials are fixed by `Sₙ`. -/
theorem symmetricSubfield_le_fixedField :
    symmetricSubfield F n ≤ fixedField (permAlgEquivHom F n).range := by
  rw [symmetricSubfield, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_fixedField_iff]
  rintro _ ⟨σ, rfl⟩
  rw [permAlgEquivHom_algebraMap, _root_.MvPolynomial.rename_esymm]

/-- By Artin's theorem, `F(t₁, …, tₙ)` has degree `n!` over the fixed field of `Sₙ`. -/
theorem finrank_fixedField_range_permAlgEquivHom :
    Module.finrank (fixedField (permAlgEquivHom F n).range) E = n.factorial := by
  classical
  have h := FixedPoints.finrank_eq_card (permAlgEquivHom F n).range E
  rw [Fintype.card_eq_nat_card,
    ← Nat.card_congr (MonoidHom.ofInjective (permAlgEquivHom_injective F n)).toEquiv,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

/-- **The fixed field of the symmetric group.** The elements of `F(t₁, …, tₙ)` fixed by all
permutations of the variables form the subfield `F(s₁, …, sₙ)` (Stewart, Lemma 18.13 and
Theorem 18.15, p. 210). -/
theorem fixedField_range_permAlgEquivHom :
    fixedField (permAlgEquivHom F n).range = symmetricSubfield F n := by
  obtain ⟨f, hf⟩ := exists_map_eq_prod F n
  have := isSplittingField_of_map_eq_prod F n hf
  have := IsSplittingField.finiteDimensional E f
  have hdeg : f.natDegree = n := by
    rw [← natDegree_map (algebraMap (symmetricSubfield F n) E), hf, natDegree_prod_X_sub_C_ratVar]
  have hdvd := POLY.Polynomial.IsSplittingField.finrank_dvd_factorial_natDegree
    (L := FractionRing (MvPolynomial (Fin n) F)) f
  rw [hdeg] at hdvd
  refine (eq_of_le_of_finrank_le' (symmetricSubfield_le_fixedField F n) ?_).symm
  rw [finrank_fixedField_range_permAlgEquivHom]
  exact Nat.le_of_dvd (Nat.factorial_pos n) hdvd

/-- `F(t₁, …, tₙ)` is a Galois extension of `F(s₁, …, sₙ)` (Stewart, Theorem 18.15, p. 210). -/
theorem isGalois_symmetricSubfield :
    IsGalois (symmetricSubfield F n) (FractionRing (MvPolynomial (Fin n) F)) := by
  have : Finite (permAlgEquivHom F n).range :=
    Finite.of_surjective _ (permAlgEquivHom F n).rangeRestrict_surjective
  rw [← fixedField_range_permAlgEquivHom F n]
  exact IsGalois.of_fixed_field E (permAlgEquivHom F n).range

/-- `F(t₁, …, tₙ)` has degree `n!` over `F(s₁, …, sₙ)`. -/
theorem finrank_symmetricSubfield : Module.finrank (symmetricSubfield F n) E = n.factorial := by
  rw [← fixedField_range_permAlgEquivHom, finrank_fixedField_range_permAlgEquivHom]

/-- The Galois group of `F(t₁, …, tₙ) / F(s₁, …, sₙ)` has order `n!`; it is the image of the
symmetric group under `POLY.MvPolynomial.permAlgEquivHom` (Stewart, Theorem 18.15, p. 210). -/
theorem natCard_algEquiv :
    Nat.card (FractionRing (MvPolynomial (Fin n) F) ≃ₐ[symmetricSubfield F n]
      FractionRing (MvPolynomial (Fin n) F)) = n.factorial := by
  obtain ⟨f, hf⟩ := exists_map_eq_prod F n
  have := isSplittingField_of_map_eq_prod F n hf
  have := IsSplittingField.finiteDimensional E f
  have := isGalois_symmetricSubfield F n
  rw [IsGalois.card_aut_eq_finrank, finrank_symmetricSubfield]

/-- A polynomial splits in its splitting field. -/
local instance {K : Type*} [Field K] (f : K[X]) :
    Fact ((f.map (algebraMap K f.SplittingField)).Splits) :=
  ⟨SplittingField.splits f⟩

/-- A polynomial over `F(s₁, …, sₙ)` with image `∏ᵢ (x - tᵢ)` has degree `n`. -/
theorem natDegree_of_map_eq_prod {f : (symmetricSubfield F n)[X]}
    (hf : f.map (algebraMap (symmetricSubfield F n) E) = ∏ i : Fin n, (X - C (ratVar F n i))) :
    f.natDegree = n := by
  rw [← natDegree_map (algebraMap (symmetricSubfield F n) E), hf, natDegree_prod_X_sub_C_ratVar]

/-- A polynomial over `F(s₁, …, sₙ)` with image `∏ᵢ (x - tᵢ)` is separable. -/
theorem separable_of_map_eq_prod {f : (symmetricSubfield F n)[X]}
    (hf : f.map (algebraMap (symmetricSubfield F n) E) = ∏ i : Fin n, (X - C (ratVar F n i))) :
    f.Separable := by
  rw [← separable_map (algebraMap (symmetricSubfield F n) E), hf, separable_prod_X_sub_C_iff]
  intro i j hij
  exact _root_.MvPolynomial.X_injective ((IsFractionRing.injective (MvPolynomial (Fin n) F) E) hij)

/-- A polynomial over `F(s₁, …, sₙ)` with image `∏ᵢ (x - tᵢ)` has Galois group `Sₙ`. -/
theorem hasFullSymmetricGaloisGroup_of_map_eq_prod {f : (symmetricSubfield F n)[X]}
    (hf : f.map (algebraMap (symmetricSubfield F n) E) = ∏ i : Fin n, (X - C (ratVar F n i))) :
    f.HasFullSymmetricGaloisGroup := by
  have := isSplittingField_of_map_eq_prod F n hf
  have hsep := separable_of_map_eq_prod F n hf
  rw [hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hsep,
    natDegree_of_map_eq_prod F n hf, Gal.card_of_separable hsep,
    ← (IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq, finrank_symmetricSubfield]

/-- For `n ≥ 1`, a polynomial over `F(s₁, …, sₙ)` with image `∏ᵢ (x - tᵢ)` is irreducible: its
Galois group acts transitively on its roots. -/
theorem irreducible_of_map_eq_prod (hn : 1 ≤ n) {f : (symmetricSubfield F n)[X]}
    (hf : f.map (algebraMap (symmetricSubfield F n) E) = ∏ i : Fin n, (X - C (ratVar F n i))) :
    Irreducible f := by
  classical
  have hfull := hasFullSymmetricGaloisGroup_of_map_eq_prod F n hf
  have : MulAction.IsPretransitive f.Gal (f.rootSet f.SplittingField) := ⟨fun x y ↦ by
    obtain ⟨g, hg⟩ := hfull.surjective_galActionHom (Equiv.swap x y)
    exact ⟨g, (congrArg (· x) hg).trans (Equiv.swap_apply_left x y)⟩⟩
  refine (TauCeti.isPretransitive_iff_irreducible f.SplittingField
    (separable_of_map_eq_prod F n hf) ?_).1 this
  rw [natDegree_of_map_eq_prod F n hf]
  exact hn

/-- **The general polynomial over `F(s₁, …, sₙ)`.** The polynomial `∏ᵢ (x - tᵢ)` has its
coefficients in `F(s₁, …, sₙ)`; for `n ≥ 1` it is irreducible over `F(s₁, …, sₙ)`, with Galois
group `Sₙ` (Stewart, Theorem 18.16, p. 211; Roman, Theorem 7.2.3, p. 176). -/
theorem exists_irreducible_hasFullSymmetricGaloisGroup (hn : 1 ≤ n) :
    ∃ f : (symmetricSubfield F n)[X],
      f.map (algebraMap (symmetricSubfield F n) (FractionRing (MvPolynomial (Fin n) F))) =
          ∏ i : Fin n,
            (X - C (algebraMap (MvPolynomial (Fin n) F) _ (_root_.MvPolynomial.X i))) ∧
        Irreducible f ∧ f.HasFullSymmetricGaloisGroup := by
  obtain ⟨f, hf⟩ := exists_map_eq_prod F n
  exact ⟨f, hf, irreducible_of_map_eq_prod F n hn hf,
    hasFullSymmetricGaloisGroup_of_map_eq_prod F n hf⟩

/-- The coefficient `(-1)^{i+1} s_{i+1}` of `x^{n-1-i}` in `∏ⱼ (x - tⱼ)`. -/
noncomputable def signedEsymm (i : Fin n) : MvPolynomial (Fin n) F :=
  (-1) ^ (i.val + 1) * _root_.MvPolynomial.esymm (Fin n) F (i + 1)

/-- The defining formula of `POLY.MvPolynomial.signedEsymm`. -/
theorem signedEsymm_def (i : Fin n) :
    signedEsymm F n i = (-1) ^ (i.val + 1) * _root_.MvPolynomial.esymm (Fin n) F (i + 1) := by
  rw [signedEsymm]

/-- The `(-1)^{i+1} s_{i+1}` are algebraically independent over `F`, by TauCeti's
`MvPolynomial.algebraicIndependent_esymm`. -/
theorem injective_aeval_signedEsymm :
    Function.Injective (_root_.MvPolynomial.aeval (R := F) (signedEsymm F n)) := by
  set s := _root_.MvPolynomial.aeval (R := F)
    (fun i : Fin n ↦ ((-1) ^ (i.val + 1) * _root_.MvPolynomial.X i : MvPolynomial (Fin n) F))
  have hs : s.comp s = AlgHom.id F _ := by
    refine _root_.MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [s, AlgHom.comp_apply, _root_.MvPolynomial.aeval_X, map_mul, map_pow, map_neg,
      map_one, AlgHom.id_apply]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hcomp : _root_.MvPolynomial.aeval (R := F) (signedEsymm F n) =
      (_root_.MvPolynomial.aeval (R := F) fun i : Fin n ↦
        _root_.MvPolynomial.esymm (Fin n) F (i + 1)).comp s := by
    refine _root_.MvPolynomial.algHom_ext fun i ↦ ?_
    simp [s, signedEsymm_def]
  have hind := (_root_.MvPolynomial.algebraicIndependent_esymm F (σ := Fin n) (n := n)
    (by simp))
  rw [algebraicIndependent_iff_injective_aeval] at hind
  rw [hcomp]
  exact hind.comp (Function.LeftInverse.injective (g := s) fun x ↦ by
    simpa using DFunLike.congr_fun hs x)

/-- The map `F[a₁, …, aₙ] → F(t₁, …, tₙ)`, `aᵢ ↦ (-1)^{i+1} s_{i+1}`, is injective. -/
theorem injective_algebraMap_comp_aeval_signedEsymm :
    Function.Injective ((IsScalarTower.toAlgHom F (MvPolynomial (Fin n) F) E).comp
      (_root_.MvPolynomial.aeval (R := F) (signedEsymm F n))) :=
  (IsFractionRing.injective (MvPolynomial (Fin n) F) E).comp (injective_aeval_signedEsymm F n)

/-- The embedding `F(a₁, …, aₙ) → F(t₁, …, tₙ)`, `aᵢ ↦ (-1)^{i+1} s_{i+1}`. -/
noncomputable def genericEmbedding : E →ₐ[F] E :=
  IsFractionRing.liftAlgHom (injective_algebraMap_comp_aeval_signedEsymm F n)

/-- The embedding `F(a₁, …, aₙ) → F(t₁, …, tₙ)` on polynomials. -/
theorem genericEmbedding_algebraMap (p : MvPolynomial (Fin n) F) :
    genericEmbedding F n (algebraMap _ E p) =
      algebraMap _ E (_root_.MvPolynomial.aeval (R := F) (signedEsymm F n) p) := by
  rw [genericEmbedding, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

/-- The image of `F(a₁, …, aₙ)` in `F(t₁, …, tₙ)` is `F(s₁, …, sₙ)`. -/
theorem fieldRange_genericEmbedding :
    (genericEmbedding F n).fieldRange = symmetricSubfield F n := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) F) z
    have key : ∀ p : MvPolynomial (Fin n) F,
        genericEmbedding F n (algebraMap _ E p) ∈ symmetricSubfield F n := by
      intro p
      rw [genericEmbedding_algebraMap]
      induction p using _root_.MvPolynomial.induction_on with
      | C a =>
        rw [_root_.MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
        exact IntermediateField.algebraMap_mem _ a
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul, _root_.MvPolynomial.aeval_X, signedEsymm_def, map_mul]
        refine mul_mem hp (mul_mem ?_ (algebraMap_esymm_mem F n (by omega)))
        rw [map_pow, map_neg, map_one]
        exact pow_mem (neg_mem (one_mem _)) _
    rw [map_div₀]
    exact div_mem (key a) (key b)
  · rw [symmetricSubfield, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine ⟨algebraMap _ E ((-1) ^ (i.val + 1) * _root_.MvPolynomial.X i : MvPolynomial (Fin n) F),
      ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, genericEmbedding_algebraMap, map_mul,
      _root_.MvPolynomial.aeval_X, signedEsymm_def,
      ← mul_assoc, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The expansion `∏ᵢ (x - tᵢ) = xⁿ + ∑ᵢ (-1)^{i+1} s_{i+1} x^{n-1-i}`. -/
theorem prod_X_sub_C_ratVar_eq :
    ∏ i : Fin n, (X - C (ratVar F n i)) = X ^ n + ∑ i : Fin n,
      C (algebraMap _ E (signedEsymm F n i)) * X ^ (n - 1 - i) := by
  have hprod : (∏ i : Fin n, (X - C (ratVar F n i))) =
      ((Finset.univ.val.map (ratVar F n)).map fun t ↦ X - C t).prod := by
    rw [Multiset.map_map]; rfl
  have hesymm : ∀ j, (Finset.univ.val.map (ratVar F n)).esymm j =
      algebraMap _ E (_root_.MvPolynomial.esymm (Fin n) F j) := fun j ↦ by
    rw [← _root_.MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin n) F j (ratVar F n),
      aeval_ratVar]
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin, Finset.sum_range_succ', Finset.sum_range, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hesymm, signedEsymm_def, map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_neg,
      map_one, Nat.sub_sub, add_comm 1 (i : ℕ)]
    ring

/-- The isomorphism `F(a₁, …, aₙ) ≃ F(s₁, …, sₙ)`, `aᵢ ↦ (-1)^{i+1} s_{i+1}`. -/
noncomputable def genericEquiv : E ≃ₐ[F] symmetricSubfield F n :=
  (AlgEquiv.ofInjectiveField (genericEmbedding F n)).trans
    (IntermediateField.equivOfEq (fieldRange_genericEmbedding F n))

end MvPolynomial

namespace Polynomial

/-- Having Galois group `Sₙ` is invariant under an isomorphism of the base fields. -/
theorem hasFullSymmetricGaloisGroup_map_iff {A B : Type*} [Field A] [Field B] (e : A ≃+* B)
    (g : A[X]) :
    (g.map (e : A →+* B)).HasFullSymmetricGaloisGroup ↔ g.HasFullSymmetricGaloisGroup := by
  by_cases hsep : g.Separable
  · have hsep' : (g.map (e : A →+* B)).Separable := (separable_map _).2 hsep
    rw [hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hsep',
      hasFullSymmetricGaloisGroup_iff_natCard_gal_eq_factorial_natDegree hsep, natDegree_map,
      Gal.card_of_separable hsep, Gal.card_of_separable hsep']
    obtain ⟨τ, hτ⟩ := IsSplittingField.exists_ringEquiv_extend (L := g.SplittingField)
      (L' := (g.map (e : A →+* B)).SplittingField) e g
    rw [Algebra.finrank_eq_of_equiv_equiv e τ (RingHom.ext fun x ↦ (hτ x).symm)]
  · exact iff_of_false (fun h ↦ hsep ((separable_map _).1 h.separable))
      (fun h ↦ hsep h.separable)

/-- Irreducibility is invariant under an isomorphism of the base fields. -/
theorem irreducible_map_iff {A B : Type*} [Field A] [Field B] (e : A ≃+* B) (g : A[X]) :
    Irreducible (g.map (e : A →+* B)) ↔ Irreducible g :=
  MulEquiv.irreducible_iff (mapEquiv e).toMulEquiv

/-- **A polynomial with Galois group `Sₙ`, `n ≥ 5`, is not solvable by radicals** in
characteristic `0`, because `Sₙ` is not solvable (Stewart, Theorem 15.10, p. 177). -/
theorem not_solvableByRadicals_of_hasFullSymmetricGaloisGroup {F : Type*} [Field F]
    [CharZero F] {f : F[X]} (hf : f.HasFullSymmetricGaloisGroup)
    (h5 : 5 ≤ f.natDegree) : ¬ SolvableByRadicals f := by
  intro h
  have hs := (solvableByRadicals_iff_isSolvable (solvableByRadicals_iff.mp h).1).mp h
  obtain ⟨e⟩ := hf.nonempty_mulEquiv
  refine Equiv.Perm.not_isSolvable (Fin f.natDegree) ?_
    (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
  rw [Cardinal.mk_fin]
  exact_mod_cast h5

variable (F : Type*) [Field F] (n : ℕ)

/-- The field `F(a₁, …, aₙ)` of rational functions. -/
local notation "E" => FractionRing (MvPolynomial (Fin n) F)

/-- The **general polynomial** `xⁿ + a₁ xⁿ⁻¹ + ⋯ + aₙ` of degree `n` over the field
`F(a₁, …, aₙ)` of rational functions in independent indeterminates `aᵢ`; the variable `aᵢ₊₁` is
`MvPolynomial.X i` for `i : Fin n`. -/
noncomputable def genericPolynomial : (FractionRing (MvPolynomial (Fin n) F))[X] :=
  X ^ n + ∑ i : Fin n,
    C (algebraMap (MvPolynomial (Fin n) F) _ (_root_.MvPolynomial.X i)) * X ^ (n - 1 - i)

/-- The defining formula of the general polynomial. -/
theorem genericPolynomial_def :
    genericPolynomial F n = X ^ n + ∑ i : Fin n,
      C (algebraMap (MvPolynomial (Fin n) F) _ (_root_.MvPolynomial.X i)) * X ^ (n - 1 - i) := by
  rw [genericPolynomial]

/-- The sum of the lower terms of the general polynomial has degree less than `n`. -/
theorem degree_genericPolynomial_sub_X_pow_lt :
    (∑ i : Fin n, C (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
      (_root_.MvPolynomial.X i)) * X ^ (n - 1 - i)).degree < (n : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ ?_
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  have := i.isLt
  exact Nat.cast_lt.mpr (by omega)

/-- The general polynomial is monic. -/
theorem monic_genericPolynomial : (genericPolynomial F n).Monic := by
  rw [genericPolynomial]
  exact monic_X_pow_add (degree_genericPolynomial_sub_X_pow_lt F n)

/-- The general polynomial of degree `n` has degree `n`. -/
@[simp]
theorem natDegree_genericPolynomial : (genericPolynomial F n).natDegree = n := by
  rw [genericPolynomial, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_genericPolynomial_sub_X_pow_lt F n

/-- The general polynomial `xⁿ + a₁ xⁿ⁻¹ + ⋯ + aₙ` becomes `∏ᵢ (x - tᵢ)` under
`aᵢ ↦ (-1)^{i+1} s_{i+1}`. -/
theorem map_genericPolynomial_genericEmbedding :
    (genericPolynomial F n).map (MvPolynomial.genericEmbedding F n : E →+* E) =
      ∏ i : Fin n, (X - C (MvPolynomial.ratVar F n i)) := by
  rw [MvPolynomial.prod_X_sub_C_ratVar_eq, genericPolynomial_def, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    RingHom.coe_coe, MvPolynomial.genericEmbedding_algebraMap, _root_.MvPolynomial.aeval_X]

/-- The general polynomial corresponds to `∏ᵢ (x - tᵢ)` under `F(a₁, …, aₙ) ≃ F(s₁, …, sₙ)`. -/
theorem map_genericPolynomial_genericEquiv :
    ((genericPolynomial F n).map
        (MvPolynomial.genericEquiv F n : E →+* MvPolynomial.symmetricSubfield F n)).map
      (algebraMap (MvPolynomial.symmetricSubfield F n) E) =
        ∏ i : Fin n, (X - C (MvPolynomial.ratVar F n i)) := by
  rw [Polynomial.map_map, ← map_genericPolynomial_genericEmbedding]
  rfl

/-- **The general polynomial has Galois group `Sₙ`** over `F(a₁, …, aₙ)` (Stewart,
Theorem 18.16, p. 211; Lang, Chapter VI, §2, Example 4, p. 272). -/
theorem hasFullSymmetricGaloisGroup_genericPolynomial :
    (genericPolynomial F n).HasFullSymmetricGaloisGroup := by
  rw [← hasFullSymmetricGaloisGroup_map_iff (MvPolynomial.genericEquiv F n).toRingEquiv]
  exact MvPolynomial.hasFullSymmetricGaloisGroup_of_map_eq_prod F n
    (map_genericPolynomial_genericEquiv F n)

/-- The general polynomial of degree `n ≥ 1` is irreducible over `F(a₁, …, aₙ)`
(Stewart, Theorem 18.16, p. 211). -/
theorem irreducible_genericPolynomial (hn : 1 ≤ n) : Irreducible (genericPolynomial F n) := by
  rw [← irreducible_map_iff (MvPolynomial.genericEquiv F n).toRingEquiv]
  exact MvPolynomial.irreducible_of_map_eq_prod F n hn (map_genericPolynomial_genericEquiv F n)

/-- **The theorem of Abel and Ruffini.** In characteristic `0` and for `n ≥ 5`, the general
polynomial of degree `n` is not solvable by radicals over `F(a₁, …, aₙ)` (Stewart,
Theorem 18.16, p. 211; Escofier, §12.5.4, p. 211). -/
theorem not_solvableByRadicals_genericPolynomial [CharZero F] (hn : 5 ≤ n) :
    ¬ SolvableByRadicals (genericPolynomial F n) :=
  not_solvableByRadicals_of_hasFullSymmetricGaloisGroup
    (hasFullSymmetricGaloisGroup_genericPolynomial F n) (by rwa [natDegree_genericPolynomial])

/-- `x⁵ - 4x + 2` has Galois group `S₅` over `ℚ`: it is irreducible by Eisenstein's criterion
at `2` and has exactly two nonreal roots (Lang, Chapter VI, §2, Example 6, p. 273). -/
theorem hasFullSymmetricGaloisGroup_X_pow_five_sub_four_mul_X_add_two :
    (X ^ 5 - 4 * X + 2 : ℚ[X]).HasFullSymmetricGaloisGroup := by
  have h := hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C (a := 4) (b := 2)
    (p := 2) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [map_ofNat] using h

/-- `x⁵ - 6x + 3` has Galois group `S₅` over `ℚ` (Stewart, Theorem 15.10, p. 177). -/
theorem hasFullSymmetricGaloisGroup_X_pow_five_sub_six_mul_X_add_three :
    (X ^ 5 - 6 * X + 3 : ℚ[X]).HasFullSymmetricGaloisGroup := by
  have h := hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C (a := 6) (b := 3)
    (p := 3) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [map_ofNat] using h

/-- `x⁵ - 10x + 5` has Galois group `S₅` over `ℚ` (Escofier, §12.3, pp. 209–210). -/
theorem hasFullSymmetricGaloisGroup_X_pow_five_sub_ten_mul_X_add_five :
    (X ^ 5 - 10 * X + 5 : ℚ[X]).HasFullSymmetricGaloisGroup := by
  have h := hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C (a := 10) (b := 5)
    (p := 5) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [map_ofNat] using h

/-- `x⁵ - 4x + 2`, `x⁵ - 6x + 3` and `x⁵ - 10x + 5` are not solvable by radicals over `ℚ`, since
`S₅` is not solvable (Stewart, Theorem 15.10, p. 177; Escofier, §12.3, pp. 209–210). -/
theorem not_solvableByRadicals_quintic_examples :
    ¬ SolvableByRadicals (X ^ 5 - 4 * X + 2 : ℚ[X]) ∧
      ¬ SolvableByRadicals (X ^ 5 - 6 * X + 3 : ℚ[X]) ∧
      ¬ SolvableByRadicals (X ^ 5 - 10 * X + 5 : ℚ[X]) :=
  ⟨not_solvableByRadicals_of_hasFullSymmetricGaloisGroup
      hasFullSymmetricGaloisGroup_X_pow_five_sub_four_mul_X_add_two
      (Eq.ge (by compute_degree! : (X ^ 5 - 4 * X + 2 : ℚ[X]).natDegree = 5)),
    not_solvableByRadicals_of_hasFullSymmetricGaloisGroup
      hasFullSymmetricGaloisGroup_X_pow_five_sub_six_mul_X_add_three
      (Eq.ge (by compute_degree! : (X ^ 5 - 6 * X + 3 : ℚ[X]).natDegree = 5)),
    not_solvableByRadicals_of_hasFullSymmetricGaloisGroup
      hasFullSymmetricGaloisGroup_X_pow_five_sub_ten_mul_X_add_five
      (Eq.ge (by compute_degree! : (X ^ 5 - 10 * X + 5 : ℚ[X]).natDegree = 5))⟩

end Polynomial

end POLY
