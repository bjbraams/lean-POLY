/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import POLY.FactorizationAlgorithms.Basic

/-!
# The Chinese remainder isomorphism for a squarefree polynomial

Let `K` be a field and `f ∈ K[x]` monic and squarefree, with monic irreducible factors
`f₁, …, f_r`. This file constructs the Chinese remainder isomorphism
`K[x]/(f) ≅ K[x]/(f₁) × ⋯ × K[x]/(f_r)` of `K`-algebras. Injectivity holds because distinct
monic irreducible polynomials are coprime; surjectivity follows by comparing dimensions.

## Main definitions

* `POLY.Polynomial.crtAlgHom f`: the reduction map `K[x]/(f) → ∏ᵢ K[x]/(fᵢ)`.
* `POLY.Polynomial.crtAlgEquiv hf hsq`: the Chinese remainder isomorphism for monic squarefree `f`.

## Main results

* `POLY.Polynomial.crtAlgHom_injective`: the reduction map is injective for squarefree `f`.
* `POLY.Polynomial.finrank_pi_adjoinRoot`: `∑ᵢ deg fᵢ = deg f`, as a dimension count.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The **Chinese remainder map** `K[x]/(f) → ∏ᵢ K[x]/(fᵢ)`, where `fᵢ` runs over the monic
irreducible factors of `f`. -/
noncomputable def crtAlgHom (f : K[X]) :
    AdjoinRoot f →ₐ[K] ((g : (normalizedFactors f).toFinset) → AdjoinRoot (g : K[X])) :=
  AlgHom.pi fun g ↦ AdjoinRoot.algHomOfDvd K f g
    (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp g.2))

/-- The components of the Chinese remainder map are the reductions modulo the factors. -/
@[simp]
theorem crtAlgHom_mk (f h : K[X]) (g : (normalizedFactors f).toFinset) :
    crtAlgHom f (AdjoinRoot.mk f h) g = AdjoinRoot.mk g h := by
  rw [crtAlgHom, AlgHom.pi_apply, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply,
    AdjoinRoot.algHomOfDvd_root, AdjoinRoot.aeval_eq]

/-- For squarefree `f` the Chinese remainder map is injective. -/
theorem crtAlgHom_injective {f : K[X]} (hsq : Squarefree f) :
    Function.Injective (crtAlgHom f) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using AdjoinRoot.induction_on with
  | ih h =>
    rw [AdjoinRoot.mk_eq_zero]
    have hall : ∀ g ∈ normalizedFactors f, g ∣ h := fun g hg ↦ by
      have := congrFun hx ⟨g, Multiset.mem_toFinset.mpr hg⟩
      rwa [crtAlgHom_mk, Pi.zero_apply, AdjoinRoot.mk_eq_zero] at this
    classical
    have key := prod_filter_normalizedFactors_dvd hsq h
    rw [Multiset.filter_eq_self.mpr hall] at key
    exact (prod_normalizedFactors hsq.ne_zero).symm.dvd.trans key

/-- Each quotient `K[x]/(fᵢ)` is finite-dimensional over `K`. -/
theorem finite_adjoinRoot_of_mem {f : K[X]} (g : (normalizedFactors f).toFinset) :
    Module.Finite K (AdjoinRoot (g : K[X])) :=
  (AdjoinRoot.powerBasis (irreducible_of_normalized_factor _
    (Multiset.mem_toFinset.mp g.2)).ne_zero).finite

/-- **Dimension count**: for monic squarefree `f`, `∑ᵢ dim K[x]/(fᵢ) = deg f`. -/
theorem finrank_pi_adjoinRoot {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    Module.finrank K ((g : (normalizedFactors f).toFinset) → AdjoinRoot (g : K[X])) =
      f.natDegree := by
  have := finite_adjoinRoot_of_mem (f := f)
  rw [Module.finrank_pi_fintype, Finset.sum_coe_sort (normalizedFactors f).toFinset
    fun g ↦ Module.finrank K (AdjoinRoot g)]
  have hdim : ∀ g ∈ (normalizedFactors f).toFinset,
      Module.finrank K (AdjoinRoot g) = g.natDegree := fun g _ ↦
    finrank_quotient_span_eq_natDegree
  rw [Finset.sum_congr rfl hdim, Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
    ((squarefree_iff_nodup_normalizedFactors hsq.ne_zero).mp hsq).dedup,
    ← natDegree_multiset_prod_of_monic _ fun g hg ↦ monic_of_mem_normalizedFactors hg,
    prod_normalizedFactors_eq hsq.ne_zero, hf.normalize_eq_self]

/-- For monic squarefree `f` the Chinese remainder map is surjective. -/
theorem crtAlgHom_surjective {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    Function.Surjective (crtAlgHom f) := by
  have := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have := finite_adjoinRoot_of_mem (f := f)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (crtAlgHom f).toLinearMap)
    ?_).mp (crtAlgHom_injective hsq)
  rw [finrank_pi_adjoinRoot hf hsq]
  exact finrank_quotient_span_eq_natDegree

/-- The **Chinese remainder isomorphism** `K[x]/(f) ≅ ∏ᵢ K[x]/(fᵢ)` for monic squarefree `f`. -/
noncomputable def crtAlgEquiv {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((g : (normalizedFactors f).toFinset) → AdjoinRoot (g : K[X])) :=
  AlgEquiv.ofBijective (crtAlgHom f) ⟨crtAlgHom_injective hsq, crtAlgHom_surjective hf hsq⟩

/-- The Chinese remainder isomorphism is the Chinese remainder map. -/
@[simp]
theorem coe_crtAlgEquiv {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    ⇑(crtAlgEquiv hf hsq) = crtAlgHom f := by
  ext x
  rw [crtAlgEquiv]
  rfl

end Polynomial

end POLY
