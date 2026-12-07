/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.MvPolynomial.Basic
public import POLY.Composition.DicksonFactor

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# The separated difference `(f(x) - f(y)) / (x - y)`

For `f ∈ R[x]` the **separated difference** is the polynomial
`(f(x) - f(y)) / (x - y) ∈ R[x, y]`; it is
`∑ᵢ aᵢ (xⁱ⁻¹ + xⁱ⁻²y + ⋯ + yⁱ⁻¹)` for `f = ∑ᵢ aᵢ xⁱ`. This file develops its basic algebra, used
in Fried's theorem (`POLY.Polynomial.fried`). The bivariate polynomial ring is
`MvPolynomial (Fin 2) R`, with `x = X 0` and `y = X 1`.

## Main definitions

* `POLY.Polynomial.separatedDifference`: the polynomial `(f(x) - f(y)) / (x - y)`.
* `POLY.Polynomial.compSubst h`: the substitution `x ↦ h(x)`, `y ↦ h(y)` on `R[x, y]`.

## Main results

* `POLY.Polynomial.separatedDifference_mul`: `(x - y) · sd(f) = f(x) - f(y)`.
* `POLY.Polynomial.separatedDifference_comp`: `sd(g ∘ h) = sd(g)(h(x), h(y)) · sd(h)`.
* `POLY.Polynomial.not_irreducible_separatedDifference_comp`: a decomposable polynomial has
  reducible separated difference.
* `POLY.Polynomial.not_irreducible_separatedDifference_dickson_one`: over a field containing a
  primitive `n`-th root of unity, `n = 2m + 1 ≥ 3`, the separated difference of `Dₙ(x, a)` is
  reducible (for `n = 3` when `a = 0`).
* `POLY.Polynomial.irreducible_of_irreducible_map`: irreducibility descends along field
  embeddings.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.5, Lemma 1, p. 52.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The **separated difference** `(f(x) - f(y)) / (x - y)` of a polynomial `f = ∑ᵢ aᵢ xⁱ`,
defined as `∑ᵢ aᵢ ∑_{j < i} xʲ y^{i-1-j}` in `R[x, y] = MvPolynomial (Fin 2) R`. -/
noncomputable def separatedDifference (f : R[X]) : MvPolynomial (Fin 2) R :=
  f.sum fun i a ↦
    MvPolynomial.C a * ∑ j ∈ Finset.range i, MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (i - 1 - j)

/-- The defining formula of the separated difference. -/
theorem separatedDifference_def (f : R[X]) :
    separatedDifference f = f.sum fun i a ↦
      MvPolynomial.C a *
        ∑ j ∈ Finset.range i, MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (i - 1 - j) := by
  rw [separatedDifference]

/-- The separated difference is the quotient of `f(x) - f(y)` by `x - y`:
`sd(f) · (x - y) = f(x) - f(y)`. -/
theorem separatedDifference_mul (f : R[X]) :
    separatedDifference f * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      f.eval₂ MvPolynomial.C (MvPolynomial.X 0) - f.eval₂ MvPolynomial.C (MvPolynomial.X 1) := by
  rw [separatedDifference, Polynomial.sum, Finset.sum_mul, eval₂_eq_sum, eval₂_eq_sum,
    Polynomial.sum, Polynomial.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

section Domain

variable {S : Type*} [CommRing S] [IsDomain S]

/-- `x - y ≠ 0` in `S[x, y]`. -/
theorem X_zero_sub_X_one_ne_zero :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ≠ 0 := by
  rw [sub_ne_zero, Ne, (MvPolynomial.X_injective (R := S)).eq_iff]
  decide

/-- Over a domain the separated difference is the unique `P` with
`P · (x - y) = f(x) - f(y)`. -/
theorem eq_separatedDifference_of_mul_eq {f : S[X]} {P : MvPolynomial (Fin 2) S}
    (h : P * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      f.eval₂ MvPolynomial.C (MvPolynomial.X 0) - f.eval₂ MvPolynomial.C (MvPolynomial.X 1)) :
    P = separatedDifference f :=
  mul_right_cancel₀ X_zero_sub_X_one_ne_zero (h.trans (separatedDifference_mul f).symm)

/-- An algebra map out of `R[x, y]` sends `p(u)` to `p` evaluated at the image of `u`. -/
theorem algHom_eval₂_C {A : Type*} [CommRing A] [Algebra R A]
    (φ : MvPolynomial (Fin 2) R →ₐ[R] A) (p : R[X]) (u : MvPolynomial (Fin 2) R) :
    φ (p.eval₂ MvPolynomial.C u) = aeval (φ u) p := by
  rw [← MvPolynomial.algebraMap_eq, ← aeval_def, aeval_algHom_apply]

/-- Evaluation of a polynomial at an element of `R[x, y]`, as `aeval`. -/
theorem aeval_eq_eval₂_C (p : R[X]) (u : MvPolynomial (Fin 2) R) :
    aeval u p = p.eval₂ MvPolynomial.C u := by
  rw [aeval_def, MvPolynomial.algebraMap_eq]

/-- The separated difference commutes with coefficient maps into a domain. -/
theorem separatedDifference_map (φ : R →+* S) (f : R[X]) :
    (separatedDifference f).map φ = separatedDifference (f.map φ) := by
  refine eq_separatedDifference_of_mul_eq ?_
  have h := congrArg (MvPolynomial.map φ) (separatedDifference_mul f)
  simp only [map_mul, map_sub, MvPolynomial.map_X, Polynomial.hom_eval₂,
    MvPolynomial.map_comp_C] at h
  rw [h, eval₂_map, eval₂_map]

/-- The substitution `x ↦ h(x)`, `y ↦ h(y)` on `R[x, y]`. -/
noncomputable def compSubst (h : R[X]) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval
    ![h.eval₂ MvPolynomial.C (MvPolynomial.X 0), h.eval₂ MvPolynomial.C (MvPolynomial.X 1)]

/-- `compSubst h` sends the variable `xᵢ` to `h(xᵢ)`. -/
theorem compSubst_X (h : R[X]) (i : Fin 2) :
    compSubst h (MvPolynomial.X i) = h.eval₂ MvPolynomial.C (MvPolynomial.X i) := by
  fin_cases i <;> simp [compSubst]

/-- `compSubst h` sends `p(xᵢ)` to `p(h(xᵢ))`. -/
theorem compSubst_eval₂_C (h p : R[X]) (i : Fin 2) :
    compSubst h (p.eval₂ MvPolynomial.C (MvPolynomial.X i)) =
      (p.comp h).eval₂ MvPolynomial.C (MvPolynomial.X i) := by
  rw [algHom_eval₂_C, compSubst_X, aeval_eq_eval₂_C, eval₂_comp]

/-- The identity `sd(g)(h(x), h(y)) · (h(x) - h(y)) = g(h(x)) - g(h(y))`. -/
theorem compSubst_separatedDifference_mul (g h : R[X]) :
    compSubst h (separatedDifference g) *
        (h.eval₂ MvPolynomial.C (MvPolynomial.X 0) - h.eval₂ MvPolynomial.C (MvPolynomial.X 1)) =
      (g.comp h).eval₂ MvPolynomial.C (MvPolynomial.X 0) -
        (g.comp h).eval₂ MvPolynomial.C (MvPolynomial.X 1) := by
  have hg := congrArg (compSubst h) (separatedDifference_mul g)
  rwa [map_mul, map_sub, map_sub, compSubst_X, compSubst_X, compSubst_eval₂_C,
    compSubst_eval₂_C] at hg

/-- **Separated difference of a composition**: with `u = h(x)` and `v = h(y)`,
`(g(h(x)) - g(h(y))) / (x - y) = ((g(u) - g(v)) / (u - v)) · ((h(x) - h(y)) / (x - y))`. -/
theorem separatedDifference_comp (g h : S[X]) :
    separatedDifference (g.comp h) =
      compSubst h (separatedDifference g) * separatedDifference h := by
  refine (eq_separatedDifference_of_mul_eq ?_).symm
  rw [mul_assoc, separatedDifference_mul h]
  exact compSubst_separatedDifference_mul g h

/-- The evaluation `x ↦ X`, `y ↦ 0` from `R[x, y]` to `R[X]`. -/
private noncomputable abbrev evalY0 : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
  MvPolynomial.aeval ![X, C 0]

private theorem evalY0_eval₂_X_zero (p : R[X]) :
    evalY0 (p.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = p := by
  rw [algHom_eval₂_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, aeval_X_left_apply]

private theorem evalY0_eval₂_X_one (p : R[X]) :
    evalY0 (p.eval₂ MvPolynomial.C (MvPolynomial.X 1)) = C (aeval 0 p) := by
  rw [algHom_eval₂_C, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
    ← algebraMap_eq, aeval_algebraMap_apply, algebraMap_eq]

/-- A polynomial in `S[x, y]` whose image under some algebra map to `S[X]` is nonconstant is not
a unit. -/
theorem not_isUnit_of_natDegree_algHom_ne_zero {P : MvPolynomial (Fin 2) S}
    (ψ : MvPolynomial (Fin 2) S →ₐ[S] S[X]) (h : (ψ P).natDegree ≠ 0) : ¬ IsUnit P :=
  fun hu ↦ h (natDegree_eq_zero_of_isUnit (hu.map ψ))

/-- If `P · (h(x) - h(y)) = g(h(x)) - g(h(y))` with `P` a unit and `h` nonconstant, then
`deg g ≤ 1`. -/
theorem natDegree_le_one_of_isUnit_of_mul_eq {g h : S[X]} {P : MvPolynomial (Fin 2) S}
    (hP : P * (h.eval₂ MvPolynomial.C (MvPolynomial.X 0) -
        h.eval₂ MvPolynomial.C (MvPolynomial.X 1)) =
      (g.comp h).eval₂ MvPolynomial.C (MvPolynomial.X 0) -
        (g.comp h).eval₂ MvPolynomial.C (MvPolynomial.X 1))
    (hu : IsUnit P) (hh : 1 ≤ h.natDegree) : g.natDegree ≤ 1 := by
  have h0 := natDegree_eq_zero_of_isUnit (hu.map evalY0)
  have hP' := congrArg evalY0 hP
  rw [map_mul, map_sub, map_sub, evalY0_eval₂_X_zero, evalY0_eval₂_X_zero, evalY0_eval₂_X_one,
    evalY0_eval₂_X_one] at hP'
  have hcomp : (g.comp h).natDegree ≤ h.natDegree := by
    rw [← sub_add_cancel (g.comp h) (C (aeval 0 (g.comp h))), ← hP']
    refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
    · rw [h0, zero_add, natDegree_sub_C]
    · rw [natDegree_C]
      exact Nat.zero_le _
  rw [natDegree_comp] at hcomp
  exact Nat.le_of_mul_le_mul_right (by rwa [one_mul]) hh

/-- If the separated difference of `f` is a unit, then `deg f ≤ 1`. -/
theorem natDegree_le_one_of_isUnit_separatedDifference {f : S[X]}
    (hu : IsUnit (separatedDifference f)) : f.natDegree ≤ 1 := by
  refine natDegree_le_one_of_isUnit_of_mul_eq (h := X) ?_ hu (by rw [natDegree_X])
  rw [eval₂_X, eval₂_X, comp_X]
  exact separatedDifference_mul f

/-- **Decomposable polynomials have reducible separated difference**: if `g, h` have degree at
least `2`, then `(g(h(x)) - g(h(y))) / (x - y)` is divisible by `(h(x) - h(y)) / (x - y)` with a
nonconstant cofactor. -/
theorem not_irreducible_separatedDifference_comp {g h : S[X]} (hg : 2 ≤ g.natDegree)
    (hh : 2 ≤ h.natDegree) : ¬ Irreducible (separatedDifference (g.comp h)) := by
  rw [separatedDifference_comp]
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have := natDegree_le_one_of_isUnit_of_mul_eq (compSubst_separatedDifference_mul g h) hu
      (by omega)
    omega
  · have := natDegree_le_one_of_isUnit_separatedDifference hu
    omega

/-- The separated difference of an affine image: `sd(α p + c) = α · sd(p)`. -/
theorem separatedDifference_C_mul_add_C (α c : S) (p : S[X]) :
    separatedDifference (C α * p + C c) = MvPolynomial.C α * separatedDifference p := by
  refine (eq_separatedDifference_of_mul_eq ?_).symm
  rw [mul_assoc, separatedDifference_mul]
  simp only [eval₂_add, eval₂_mul, eval₂_C]
  ring

/-- The separated difference of `x + b` is `1`. -/
theorem separatedDifference_X_add_C (b : S) : separatedDifference (X + C b) = 1 := by
  refine (eq_separatedDifference_of_mul_eq ?_).symm
  simp only [eval₂_add, eval₂_X, eval₂_C]
  ring

/-- Composition of substitutions: `compSubst g ∘ compSubst h = compSubst (h ∘ g)`. -/
theorem compSubst_comp_compSubst (g h : R[X]) :
    (compSubst g).comp (compSubst h) = compSubst (h.comp g) :=
  MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, compSubst_X, compSubst_eval₂_C, compSubst_X]

/-- The substitution `x ↦ x`, `y ↦ y` is the identity. -/
theorem compSubst_X_eq_id : compSubst (X : R[X]) = AlgHom.id R _ :=
  MvPolynomial.algHom_ext fun i ↦ by rw [compSubst_X, eval₂_X, AlgHom.id_apply]

/-- The translation `x ↦ x + b`, `y ↦ y + b` as an algebra automorphism of `R[x, y]`. -/
noncomputable def translate (b : R) : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (compSubst (X + C b)) (compSubst (X - C b))
    (by rw [compSubst_comp_compSubst, sub_comp, X_comp, C_comp, add_sub_cancel_right,
      compSubst_X_eq_id])
    (by rw [compSubst_comp_compSubst, add_comp, X_comp, C_comp, sub_add_cancel,
      compSubst_X_eq_id])

/-- The underlying map of `translate b` is `compSubst (X + C b)`. -/
theorem translate_apply (b : R) (P : MvPolynomial (Fin 2) R) :
    translate b P = compSubst (X + C b) P := by
  rw [translate, AlgEquiv.ofAlgHom_apply]

/-- The separated difference of `α Dₙ(x + b, a) + c` is reducible if and only if that of
`Dₙ(x, a)` is, for `α ≠ 0`; more generally this holds for any `p` in place of `Dₙ(x, a)`. -/
theorem irreducible_separatedDifference_affine_iff {α : S} (hα : IsUnit α) (b c : S)
    (p : S[X]) :
    Irreducible (separatedDifference (C α * p.comp (X + C b) + C c)) ↔
      Irreducible (separatedDifference p) := by
  rw [show C α * p.comp (X + C b) + C c = (C α * p + C c).comp (X + C b) by
      rw [add_comp, mul_comp, C_comp, C_comp],
    separatedDifference_comp, separatedDifference_X_add_C, mul_one,
    separatedDifference_C_mul_add_C, ← translate_apply, MulEquiv.irreducible_iff (translate b),
    irreducible_isUnit_mul (hα.map MvPolynomial.C)]

end Domain

section Field

variable {K : Type*} [Field K]

/-- The quadratic `x² - (c + c⁻¹) x y + y² + (c - c⁻¹)² a` is not a unit. -/
theorem not_isUnit_dicksonQuadratic (a c : K) : ¬ IsUnit (dicksonQuadratic a c) := by
  refine not_isUnit_of_natDegree_algHom_ne_zero evalY0 ?_
  simp only [dicksonQuadratic_def, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq, C_0,
    mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [← C_sub, ← C_pow, ← C_mul, natDegree_X_pow_add_C]
  norm_num

/-- The linear form `x - c y` is not a unit. -/
theorem not_isUnit_X_zero_sub_C_mul_X_one (c : K) :
    ¬ IsUnit (MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := by
  refine not_isUnit_of_natDegree_algHom_ne_zero evalY0 ?_
  simp

/-- For `a = 0` the quadratic factors: `x² - (c + c⁻¹) x y + y² = (x - c y)(x - c⁻¹ y)`. -/
theorem dicksonQuadratic_zero {c : K} (hc : c ≠ 0) :
    dicksonQuadratic 0 c = (MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1) *
      (MvPolynomial.X 0 - MvPolynomial.C c⁻¹ * MvPolynomial.X 1) := by
  have hcc : (MvPolynomial.C c * MvPolynomial.C c⁻¹ : MvPolynomial (Fin 2) K) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  rw [dicksonQuadratic_def, mul_zero, map_zero, add_zero, map_add]
  linear_combination (-(MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K)) * hcc

/-- The separated difference of the Dickson polynomial `Dₙ(x, a)`, `n = 2m + 1`, is the
product of the quadratics `dicksonQuadratic a (ζᵏ)`, `1 ≤ k ≤ m`, for `ζ` a primitive `n`-th
root of unity. -/
theorem separatedDifference_dickson_one {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ (2 * m + 1))
    (a : K) :
    separatedDifference (dickson 1 a (2 * m + 1)) =
      ∏ k ∈ Finset.Icc 1 m, dicksonQuadratic a (ζ ^ k) := by
  refine (eq_separatedDifference_of_mul_eq ?_).symm
  rw [mul_comm]
  exact (dickson_one_sub_dickson_one_eq_prod a hζ).symm

/-- If `K` contains a primitive `n`-th root of unity, `n = 2m + 1 ≥ 3`, then the separated
difference of `Dₙ(x, a)` is reducible over `K`, provided `a = 0` when `n = 3`. -/
theorem not_irreducible_separatedDifference_dickson_one {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) (hm : 1 ≤ m) {a : K} (ha : m = 1 → a = 0) :
    ¬ Irreducible (separatedDifference (dickson 1 a (2 * m + 1))) := by
  rw [separatedDifference_dickson_one hζ]
  intro hirr
  rcases Nat.lt_or_ge 1 m with hm2 | hm1
  · rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · exact not_isUnit_dicksonQuadratic a _ hu
    · refine not_isUnit_dicksonQuadratic a (ζ ^ 2) (IsUnit.prod_iff.1 hu 2 ?_)
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
      omega
  · obtain rfl : m = 1 := by omega
    have hζ0 : ζ ^ 1 ≠ 0 := pow_ne_zero 1 (hζ.ne_zero (by omega))
    rw [ha rfl, Finset.Icc_self, Finset.prod_singleton, dicksonQuadratic_zero hζ0] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu <;>
      exact not_isUnit_X_zero_sub_C_mul_X_one _ hu

/-- Irreducibility of a multivariate polynomial descends along field embeddings. -/
theorem irreducible_of_irreducible_map {σ L : Type*} [Field L] (φ : K →+* L)
    {P : MvPolynomial σ K} (h : Irreducible (P.map φ)) : Irreducible P := by
  have key : ∀ Q : MvPolynomial σ K, IsUnit (Q.map φ) → IsUnit Q := by
    intro Q hQ
    obtain ⟨r, hr, hQr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hQ
    have h0 : φ (Q.coeff 0) = r := by
      rw [← MvPolynomial.coeff_map, hQr, MvPolynomial.coeff_zero_C]
    have hQ' : Q = MvPolynomial.C (Q.coeff 0) := by
      refine MvPolynomial.map_injective φ φ.injective ?_
      rw [hQr, MvPolynomial.map_C, h0]
    rw [hQ']
    refine (isUnit_iff_ne_zero.2 fun h0' ↦ ?_).map MvPolynomial.C
    rw [h0', map_zero] at h0
    exact hr.ne_zero h0.symm
  refine ⟨fun hu ↦ h.not_isUnit (hu.map _), fun a b hab ↦ ?_⟩
  exact (h.isUnit_or_isUnit (by rw [hab, map_mul])).imp (key a) (key b)

end Field

end Polynomial

end POLY
