/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Invariants.FormInvariants
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Finite generation of the invariants of forms

Over a field `K` of characteristic `0`, the invariants of forms of degree `d` in `n` variables
under `SLₙ(K)` form a finitely generated algebra (Gordan, Hilbert). The proof identifies them with
the coinvariants of a comodule algebra over the coordinate Hopf algebra `O(SLₙ)` and applies
TauCeti's theorem of Hilbert and Nagata (`TauCeti.ComoduleAlgebra.finiteType_coinvariants`)
together with the linear reductivity of `SLₙ` in characteristic `0`
(`TauCeti.SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra`).

* The forms of degree `d` are a subcomodule of the polynomial functions on the standard
  representation of `SLₙ` (`TauCeti.Comodule.polynomialHomogeneousSubcomodule`), with the monomial
  basis. The polynomials in their coefficients are the polynomial functions on this comodule
  (`TauCeti.Comodule.polynomial`), a comodule algebra, on which a point `g` of `SLₙ(K)` acts by the
  substitution `POLY.formAction` of its matrix.
* Over an infinite field the points of `SLₙ(K)` separate the functions on `SLₙ`. This follows
  from the density of `GLₙ(K)` (`TauCeti.GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq`)
  through the retraction `g ↦ g diag(det g⁻¹, 1, …, 1)` of `GLₙ` onto `SLₙ`. Hence the
  coinvariants are exactly the polynomials fixed by every point of `SLₙ(K)`, that is, the
  invariants.

## Main results

* `POLY.eq_zero_of_forall_specialLinearPoint_apply_eq_zero`: points of `SLₙ(K)` separate the
  functions on `SLₙ` over an infinite field.
* `POLY.basePointsRepresentation_formsPolynomial`: points act by `POLY.formAction`.
* `POLY.coact_eq_tmul_one_iff_mem_formInvariants`: the coinvariants are the invariants.
* `POLY.fg_formInvariants_of_charZero`: finite generation.

## References

* B. Sturmfels, *Algorithms in Invariant Theory*, Theorem 4.3.1, p. 155.
* S. Mukai, *An Introduction to Invariants and Moduli*, §4.3.
-/

public section

open TauCeti WithConv MvPolynomial
open scoped TensorProduct

namespace POLY

variable (K : Type*) [Field K] (n : ℕ)

local notation "OGL" => GeneralLinear.coordinateHopfAlgebra K n
local notation "OSL" => SpecialLinear.coordinateHopfAlgebra K n

/-- The determinant-one matrix over `O(GLₙ)` obtained from the generic matrix by dividing the
first column by the determinant. -/
private noncomputable def retractionMatrix : Matrix.SpecialLinearGroup (Fin n) OGL :=
  ⟨GeneralLinear.genericMatrix K n * Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) = 0 then (↑(GeneralLinear.isUnit_det_genericMatrix K n).unit⁻¹ : OGL) else 1, by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    rcases n with _ | m
    · simp
    · rw [Fin.prod_univ_succ]
      simp⟩

/-- The entries of the retraction matrix. -/
private theorem coe_retractionMatrix : (retractionMatrix K n : Matrix (Fin n) (Fin n) OGL) =
    GeneralLinear.genericMatrix K n * Matrix.diagonal fun i : Fin n ↦
      if (i : ℕ) = 0 then (↑(GeneralLinear.isUnit_det_genericMatrix K n).unit⁻¹ : OGL) else 1 :=
  rfl

/-- The retraction `O(SLₙ) → O(GLₙ)` of the closed embedding `SLₙ ⊆ GLₙ`, given by
`g ↦ g diag(det g⁻¹, 1, …, 1)`. -/
private noncomputable def slRetraction : OSL →ₐ[K] OGL :=
  ((SpecialLinear.pointsMulEquiv (A := OGL) K n).symm (retractionMatrix K n)).ofConv

/-- The retraction is a retraction: composed with the restriction `O(GLₙ) → O(SLₙ)` it is the
identity. -/
private theorem coordinateMap_comp_slRetraction :
    ((SpecialLinear.coordinateMap K n).hom : OGL →ₐ[K] OSL).comp (slRetraction K n) =
      AlgHom.id K OSL := by
  set f : OGL →ₐ[K] OSL := ↑(SpecialLinear.coordinateMap K n).hom
  have hdet : f (GeneralLinear.genericMatrix K n).det = 1 := by
    rw [AlgHom.map_det]
    exact SpecialLinear.det_map_genericMatrix_coordinateMap K n
  have hinv : f (↑(GeneralLinear.isUnit_det_genericMatrix K n).unit⁻¹ : OGL) = 1 := by
    have h1 := congrArg f ((GeneralLinear.isUnit_det_genericMatrix K n).unit.inv_mul)
    rwa [map_mul, IsUnit.unit_spec, hdet, mul_one, map_one] at h1
  apply toConv_injective
  apply (SpecialLinear.pointsMulEquiv (A := OSL) K n).injective
  have h : toConv (f.comp (slRetraction K n)) = AlgHom.mapValue f
      ((SpecialLinear.pointsMulEquiv (A := OGL) K n).symm (retractionMatrix K n)) := by
    rw [AlgHom.mapValue_apply, slRetraction]
  rw [h, SpecialLinear.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
  ext i j
  rw [SpecialLinear.coe_pointsMulEquiv_apply, ofConv_toConv, AlgHom.id_apply]
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    coe_retractionMatrix, Matrix.mul_diagonal, map_mul, Matrix.map_apply]
  split_ifs
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hinv, mul_one]
    rfl
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one, mul_one]
    rfl

/-- **Points of `SLₙ(K)` separate the functions on `SLₙ`** over an infinite field: a function
on `SLₙ` vanishing at every point of `SLₙ(K)` is zero. -/
theorem eq_zero_of_forall_specialLinearPoint_apply_eq_zero [Infinite K] {x : OSL}
    (h : ∀ g : WithConv (OSL →ₐ[K] K), g.ofConv x = 0) : x = 0 := by
  have hρ : slRetraction K n x = 0 :=
    GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ by
      rw [map_zero]
      exact h (toConv ((GeneralLinear.generalLinearToPoint n g).ofConv.comp (slRetraction K n)))
  have h' := congrArg (((SpecialLinear.coordinateMap K n).hom : OGL →ₐ[K] OSL)) hρ
  rwa [map_zero, ← AlgHom.comp_apply, coordinateMap_comp_slRetraction, AlgHom.id_apply] at h'

/-- Over an infinite field, the points of `SLₙ(K)` separate `M ⊗ O(SLₙ)`. -/
theorem tensor_eq_zero_of_forall_specialLinearPoint [Infinite K] {M : Type*} [AddCommGroup M]
    [Module K M] (T : M ⊗[K] OSL)
    (h : ∀ g : WithConv (OSL →ₐ[K] K), g.ofConv.toLinearMap.lTensor M T = 0) : T = 0 := by
  have hc : TensorProduct.comm K M OSL T = 0 := by
    refine tensor_eq_zero_of_forall_rTensor_eq_zero
      (fun g : WithConv (OSL →ₐ[K] K) ↦ g.ofConv.toLinearMap)
      (fun x hx ↦ eq_zero_of_forall_specialLinearPoint_apply_eq_zero K n hx) _ fun g ↦ ?_
    have key (u : M ⊗[K] OSL) : g.ofConv.toLinearMap.rTensor M (TensorProduct.comm K M OSL u) =
        TensorProduct.comm K M K (g.ofConv.toLinearMap.lTensor M u) := by
      induction u using TensorProduct.inductionOn with
      | tmul m a => simp
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [key, h g, map_zero]
  simpa using congrArg (TensorProduct.comm K M OSL).symm hc

/-- Over `K` itself, the identification `K ⊗ K[X] ≃ K[X]` is the left unitor. -/
private theorem algebraTensorAlgEquiv_self_apply {σ : Type*} (x : K ⊗[K] MvPolynomial σ K) :
    MvPolynomial.algebraTensorAlgEquiv K K x = TensorProduct.lid K _ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => simp [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.map_id]
  | add u v hu hv => simp only [map_add, hu, hv]

attribute [local instance] SpecialLinear.standardComodule

/-- The polynomial functions on the standard representation of `SLₙ`, as a comodule. -/
@[instance_reducible]
noncomputable def standardPolynomialComodule : Comodule K OSL (MvPolynomial (Fin n) K) :=
  Comodule.polynomial OSL (Pi.basisFun K (Fin n))

attribute [local instance] standardPolynomialComodule

variable (d : ℕ)

/-- The forms of degree `d` in `n` variables, as a subcomodule of the polynomial functions on
the standard representation of `SLₙ`. -/
noncomputable def formsSubcomodule : Subcomodule K OSL (MvPolynomial (Fin n) K) :=
  Comodule.polynomialHomogeneousSubcomodule OSL (Pi.basisFun K (Fin n)) d

/-- The monomial basis of the forms of degree `d`. -/
noncomputable def formsBasis : Module.Basis (FormIndex n d) K (formsSubcomodule K n d) :=
  .ofEquivFun
    { toFun v := formCoeffs K n d v
      map_add' v w := funext fun e ↦ by simp [formCoeffs_apply]
      map_smul' c v := funext fun e ↦ by simp [formCoeffs_apply]
      invFun c := ⟨formOf K n d c, (Comodule.mem_polynomialHomogeneousSubcomodule _).2
        ((mem_homogeneousSubmodule _ _).1 (formOf_mem_homogeneousSubmodule c))⟩
      left_inv v := Subtype.ext (formOf_formCoeffs ((mem_homogeneousSubmodule _ _).2
        ((Comodule.mem_polynomialHomogeneousSubcomodule _).1 v.2)))
      right_inv c := formCoeffs_formOf c }

/-- The coordinate functionals of the monomial basis are the coefficients. -/
theorem formsBasis_coord (e : FormIndex n d) :
    (formsBasis K n d).coord e =
      (lcoeff K e.1).comp (Subcomodule.subtype (formsSubcomodule K n d)).toLinearMap := by
  ext v
  simp [formsBasis, formCoeffs_apply]


/-- The monomial basis consists of the monomials. -/
theorem coe_formsBasis (e : FormIndex n d) :
    ((formsBasis K n d e : formsSubcomodule K n d) : MvPolynomial (Fin n) K) =
      monomial e.1 1 := by
  classical
  simp only [formsBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk', formOf_def]
  rw [Finset.sum_eq_single e (fun e' _ he' ↦ by rw [Pi.single_eq_of_ne he', map_zero])
    (fun h ↦ absurd (Finset.mem_univ e) h), Pi.single_eq_same]

/-- A point of `SLₙ(K)` acts on the polynomial functions on the standard representation by the
substitution of its inverse. -/
theorem basePointsRepresentation_polynomialComodule (g : WithConv (OSL →ₐ[K] K))
    (f : MvPolynomial (Fin n) K) :
    Comodule.basePointsRepresentation (MvPolynomial (Fin n) K) g f =
      linearSubst K n ↑((SpecialLinear.pointsMulEquiv (A := K) K n g)⁻¹) f := by
  rw [Comodule.basePointsRepresentation_apply, ← algebraTensorAlgEquiv_self_apply,
    standardPolynomialComodule, Comodule.algebraTensorAlgEquiv_endOfPoint_polynomial]
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) f
  rw [aeval_X, linearSubst_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Comodule.coefficientMatrix_apply, ← WithConv.algHom_inv_apply,
    SpecialLinear.ofConv_coefficientMatrix, map_inv]

/-- A point of `SLₙ(K)` evaluated at the antipode of a matrix coefficient of the forms of
degree `d` is a coefficient of the substituted monomial. -/
theorem apply_antipode_matrixCoefficient_formsBasis (g : WithConv (OSL →ₐ[K] K))
    (e e' : FormIndex n d) :
    g.ofConv (HopfAlgebra.antipode K (Comodule.matrixCoefficient (C := OSL)
      ((formsBasis K n d).coord e) (formsBasis K n d e'))) =
      (linearSubst K n ↑(SpecialLinear.pointsMulEquiv (A := K) K n g)
        (monomial e'.1 1)).coeff e.1 := by
  rw [← WithConv.algHom_inv_apply, formsBasis_coord, ← Comodule.matrixCoefficient_map,
    Comodule.apply_matrixCoefficient, basePointsRepresentation_polynomialComodule, map_inv,
    inv_inv, lcoeff_apply]
  rw [Subcomodule.subtype_apply, coe_formsBasis]

/-- A point of `SLₙ(K)` acts on the polynomials in the coefficients of forms of degree `d` by
`POLY.formAction` of its matrix. -/
theorem basePointsRepresentation_formsPolynomial (g : WithConv (OSL →ₐ[K] K))
    (P : MvPolynomial (FormIndex n d) K) :
    letI := Comodule.polynomial OSL (formsBasis K n d)
    Comodule.basePointsRepresentation (MvPolynomial (FormIndex n d) K) g P =
      formAction K n d ↑(SpecialLinear.pointsMulEquiv (A := K) K n g) P := by
  let _ := Comodule.polynomial OSL (formsBasis K n d)
  rw [Comodule.basePointsRepresentation_apply, ← algebraTensorAlgEquiv_self_apply,
    Comodule.algebraTensorAlgEquiv_endOfPoint_polynomial]
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun e ↦ ?_) P
  rw [aeval_X, formAction_X]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [apply_antipode_matrixCoefficient_formsBasis]

/-- Over a field of characteristic `0`, a polynomial in the coefficients of forms of degree `d`
is fixed by the coaction of `O(SLₙ)` exactly when it is an invariant. -/
theorem coact_eq_tmul_one_iff_mem_formInvariants [CharZero K]
    (P : MvPolynomial (FormIndex n d) K) :
    letI := Comodule.polynomial OSL (formsBasis K n d)
    Comodule.coact (R := K) (C := OSL) P = P ⊗ₜ[K] (1 : OSL) ↔ P ∈ formInvariants K n d := by
  let _ := Comodule.polynomial OSL (formsBasis K n d)
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  rw [mem_formInvariants_iff_formAction]
  constructor
  · intro h N
    obtain ⟨g, rfl⟩ := (SpecialLinear.pointsMulEquiv (A := K) K n).surjective N
    rw [← basePointsRepresentation_formsPolynomial]
    exact Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one P h g
  · intro h
    rw [← sub_eq_zero]
    refine tensor_eq_zero_of_forall_specialLinearPoint K n _ fun g ↦ ?_
    rw [map_sub, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one]
    apply (TensorProduct.comm K _ K).injective
    rw [map_sub, Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation,
      basePointsRepresentation_formsPolynomial, h, TensorProduct.comm_tmul, sub_self, map_zero]

/-- The polynomials in the coefficients of forms of degree `d`, as a comodule algebra over
`O(SLₙ)`: the polynomial functions on the forms of degree `d`. -/
@[instance_reducible]
noncomputable def formsComoduleAlgebra :
    ComoduleAlgebra K OSL (MvPolynomial (FormIndex n d) K) where
  toComodule := Comodule.polynomial OSL (formsBasis K n d)
  coact_one := by rw [Comodule.polynomial_coact_apply, map_one]
  coact_mul x y := by
    rw [Comodule.polynomial_coact_apply, Comodule.polynomial_coact_apply,
      Comodule.polynomial_coact_apply, map_mul]

/-- **Finite generation (Gordan, Hilbert).** Over a field of characteristic `0`, the invariants
of forms of degree `d` in `n` variables form a finitely generated algebra. -/
theorem fg_formInvariants_of_charZero [CharZero K] : (formInvariants K n d).FG := by
  let _ := formsComoduleAlgebra K n d
  have hH : Coalgebra.IsLinearlyReductive K OSL :=
    (linearlyReductiveCommHopfAlgProperty_iff K _).1
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra K n)
  have heq : formInvariants K n d =
      ComoduleAlgebra.coinvariants K OSL (MvPolynomial (FormIndex n d) K) := by
    ext P
    rw [ComoduleAlgebra.mem_coinvariants, ← coact_eq_tmul_one_iff_mem_formInvariants]
  rw [heq, Subalgebra.fg_iff_finiteType]
  exact ComoduleAlgebra.finiteType_coinvariants hH

end POLY
