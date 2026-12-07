/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Invariants.GradedRegular
public import POLY.Invariants.HomogeneousRegular
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import TauCeti.LinearAlgebra.SymmetricAlgebra.HilbertSeries
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A polynomial ring is free over a homogeneous system of parameters

Let `W` be a finite-dimensional vector space over a field `K`, `S = Sym W`, `n = dim W`, and let
`θ₁, …, θₙ` be algebraically independent homogeneous elements of degrees `d₁, …, dₙ` with
`S ⧸ (θ)` finite-dimensional. Then `S` is a free module of rank `d₁ ⋯ dₙ` over `K[θ]`.

The `θᵢ` form a regular sequence on `S` (`POLY.SymmetricAlgebra.isWeaklyRegular_of_finite`), so
homogeneous lifts of a basis of `S ⧸ (θ)` form a basis of `S` over `K[θ]`
(`POLY.GradedAlgebra.linearIndependent_of_isWeaklyRegular`). If the basis elements have degrees
`eⱼ`, then `∑ⱼ t ^ eⱼ = H_S(t) ∏ᵢ (1 - t ^ dᵢ) = ∏ᵢ (1 + t + ⋯ + t ^ (dᵢ - 1))`, using TauCeti's
Hilbert series `(1 - t)⁻ⁿ` of `S` (`TauCeti.SymmetricAlgebra.mk_finrank_mul_one_sub_X_pow`), and
setting `t = 1` counts the basis.

## Main results

* `POLY.bijective_aeval_adjoin_of_algebraicIndependent`: an algebraically independent family
  generates a polynomial subalgebra.
* `POLY.SymmetricAlgebra.finrank_adjoin_eq_prod`: the rank of `S` over `K[θ]` is `∏ᵢ dᵢ`.
-/

public section

open Module TauCeti.SymmetricAlgebra

namespace POLY

/-- An algebraically independent family `x` is a polynomial generating system of the subalgebra
`K[x]` it generates. -/
theorem bijective_aeval_adjoin_of_algebraicIndependent {K A ι : Type*} [CommRing K] [CommRing A]
    [Algebra K A] {x : ι → A} (hx : AlgebraicIndependent K x) :
    Function.Bijective (MvPolynomial.aeval (R := K)
      fun i ↦ (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin K (Set.range x))) := by
  have h : MvPolynomial.aeval (R := K)
      (fun i ↦ (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin K (Set.range x))) =
      hx.aevalEquiv.toAlgHom :=
    MvPolynomial.algHom_ext fun i ↦ Subtype.ext (by simp)
  rw [h]
  exact hx.aevalEquiv.bijective

namespace SymmetricAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The number of elements of a homogeneous basis of `Sym W` over `K[θ]` is `∏ᵢ dᵢ`: if
`H_S(t) ∏ᵢ (1 - t ^ dᵢ) = ∑ⱼ t ^ eⱼ`, then the sum has `∏ᵢ dᵢ` terms. -/
theorem card_eq_prod_of_mk_finrank_mul_prod_eq_sum {n : ℕ} (hn : n = finrank K W)
    {d : Fin n → ℕ} {J : Type*} [Fintype J] {e : J → ℕ}
    (h : PowerSeries.mk (fun k ↦ (finrank K (homogeneousSubmodule K W k) : ℤ)) *
      ∏ i, (1 - PowerSeries.X ^ d i) = ∑ j, PowerSeries.X ^ e j) :
    Fintype.card J = ∏ i, d i := by
  -- Both sides of `∑ⱼ tᵉʲ = ∏ᵢ (1 + ⋯ + t ^ (dᵢ - 1))` are polynomials; evaluate at `1`.
  have hS := mk_finrank_mul_one_sub_X_pow K W ℤ
  rw [← hn] at hS
  set c := (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ)
  have hc : c Polynomial.X = PowerSeries.X := Polynomial.coe_X
  have hgeom (i : Fin n) : (1 - (PowerSeries.X : PowerSeries ℤ) ^ d i) =
      (∑ k ∈ Finset.range (d i), PowerSeries.X ^ k) * (1 - PowerSeries.X) :=
    (geom_sum_mul_neg _ _).symm
  have hpoly : c (∑ j, Polynomial.X ^ e j) =
      c (∏ i, ∑ k ∈ Finset.range (d i), Polynomial.X ^ k) := by
    simp only [map_sum, map_prod, map_pow, hc]
    rw [← h]
    simp_rw [hgeom, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    linear_combination (∏ i, ∑ k ∈ Finset.range (d i), (PowerSeries.X : PowerSeries ℤ) ^ k) * hS
  have := congrArg (Polynomial.eval 1) (Polynomial.coe_injective ℤ hpoly)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_univ, Polynomial.eval_prod, Finset.card_range,
    nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

omit [FiniteDimensional K W] in
/-- The homogeneous elements of degree zero of `Sym W` are scalars. -/
theorem mem_bot_of_mem_homogeneousSubmodule_zero (x : SymmetricAlgebra K W)
    (hx : x ∈ homogeneousSubmodule K W 0) : x ∈ (⊥ : Subalgebra K (SymmetricAlgebra K W)) :=
  Algebra.mem_bot.2 ⟨homogeneousSubmoduleZeroEquiv K W ⟨x, hx⟩,
    algebraMap_homogeneousSubmoduleZeroEquiv_apply K W ⟨x, hx⟩⟩

/-- **The rank of a polynomial ring over a homogeneous system of parameters.** If `n = dim W`
algebraically independent homogeneous elements `θᵢ ∈ Sym W` of degrees `dᵢ` generate an ideal of
finite codimension, then `Sym W` has rank `∏ᵢ dᵢ` over `K[θ]`. -/
theorem finrank_adjoin_eq_prod {n : ℕ} {θ : Fin n → SymmetricAlgebra K W} {d : Fin n → ℕ}
    (hn : n = finrank K W) (hθ : ∀ i, θ i ∈ homogeneousSubmodule K W (d i))
    (hind : AlgebraicIndependent K θ)
    [Module.Finite K (SymmetricAlgebra K W ⧸ Ideal.ofList (List.ofFn θ))] :
    finrank (Algebra.adjoin K (Set.range θ)) (SymmetricAlgebra K W) = ∏ i, d i := by
  classical
  have hd := TauCeti.GradedAlgebra.ne_zero_of_injective_aeval _
    mem_bot_of_mem_homogeneousSubmodule_zero hθ (algebraicIndependent_iff_injective_aeval.1 hind)
  have hreg := isWeaklyRegular_of_finite (K := K) hn fun i ↦ ⟨d i, Nat.pos_of_ne_zero (hd i), hθ i⟩
  have h1 := POLY.GradedAlgebra.one_notMem_ofList (homogeneousSubmodule K W)
    (l := List.ofFn θ) fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
      exact ⟨d i, Nat.pos_of_ne_zero (hd i), hθ i⟩
  obtain ⟨s, η, e, -, hηe, hli, hspan⟩ :=
    POLY.GradedAlgebra.exists_homogeneous_lift_basis (homogeneousSubmodule K W) h1
  have hbij := bijective_aeval_adjoin_of_algebraicIndependent hind
  obtain ⟨hliA, hspA⟩ := POLY.GradedAlgebra.linearIndependent_of_isWeaklyRegular _ hθ hbij
    mem_bot_of_mem_homogeneousSubmodule_zero hreg hηe hli hspan
  have hH := POLY.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow_eq_sum _ ℤ hθ hbij
    mem_bot_of_mem_homogeneousSubmodule_zero (POLY.GradedAlgebra.isHomogeneous_adjoin_range _ hθ)
    hηe hliA hspA
  rw [Module.finrank_eq_card_basis (Basis.mk hliA hspA.ge)]
  exact card_eq_prod_of_mk_finrank_mul_prod_eq_sum hn hH

end SymmetricAlgebra

end POLY
