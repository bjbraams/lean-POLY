/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.KrullDimension
import TauCeti.RepresentationTheory.SymmetricAlgebra.KrullDimension
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral
import POLY.Invariants.GradedFree
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import POLY.Invariants.GradedRegular
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.CohenMacaulay.Flat
import POLY.Invariants.HomogeneousRegular
import POLY.Invariants.DirectSummand
import POLY.Invariants.SymmetricFree
import POLY.Invariants.PrimaryInvariants
import POLY.Invariants.Dickson
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.RepresentationTheory.SymmetricAlgebra.Galois
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.SymmetricAlgebra.Reynolds
import TauCeti.RepresentationTheory.SymmetricAlgebra.FiniteType

/-!
# The Cohen–Macaulay property of invariant rings and the Hironaka decomposition

Let `K` be a field and `G` a finite group acting linearly on a finite-dimensional `K`-vector
space `V`, with `|G|` invertible in `K`, and let `R = K[x]^G = Sym(V*)^G` be the ring of
polynomial invariants, `n = dim V`. Then (synopsis item 14.7):

* (Hochster–Eagon) `R` is a Cohen–Macaulay ring;
* homogeneous primary invariants `θ₁, …, θₙ` of positive degree exist, over whose subalgebra
  `K[θ]` the ring `R` is a finitely generated module;
* any such `θ₁, …, θₙ` are algebraically independent and `R` is a free `K[θ]`-module,
  `R = ⨁ⱼ K[θ] ηⱼ`, with homogeneous secondary invariants `η₀ = 1, η₁, …, η_s`;
* if the action is faithful, with `dᵢ = deg θᵢ` and `eⱼ = deg ηⱼ`, the number of secondary
  invariants is `d₁ ⋯ dₙ / |G|` and `∑ⱼ t ^ eⱼ = H_G(t) ∏ᵢ (1 - t ^ dᵢ)`, where
  `H_G(t) = ∑ₖ dim_K R_k tᵏ` is the Hilbert series of `R`.

The sources state the last item in characteristic `0`; it holds whenever `|G|` is invertible
(the Hilbert series identity is a consequence of the homogeneous basis, and the count compares
the ranks of `K[x]` and `R` over `K[θ]` with `[K(x) : K(x)^G] = |G|`).

The primary invariants are taken inside the type `R`, so that `K[θ] = Algebra.adjoin K (range θ)`
is a subalgebra of `R` and `R` is a module over it. Homogeneity refers to TauCeti's grading
`TauCeti.SymmetricAlgebra.homogeneousSubmodule` of the symmetric algebra, and the Cohen–Macaulay
property is TauCeti's `TauCeti.Ring.IsCohenMacaulay`.

Algebraic independence of primary invariants uses only Krull dimension: TauCeti shows that the
invariant ring has the dimension `dim V` of `Sym(V*)`
(`Representation.ringKrullDim_symmetricAlgebraInvariants`), that integral extensions preserve
dimension (`TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul`), and that a surjection from a
polynomial ring onto a ring of at least its dimension is injective
(`RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial`). Neither the degrees
of the `θᵢ` nor the invertibility of `|G|` are needed for it.

Primary invariants come from graded Noether normalization: over an infinite field from TauCeti's
linear Noether normalization (`TauCeti.exists_linear_normalization_of_finite`, see
`POLY.GradedAlgebra.exists_homogeneous_normalization`), over a finite field from the Dickson
invariants (`POLY.Dickson`). The primary invariants are a regular sequence on `Sym(V*)`
(`POLY.SymmetricAlgebra.isWeaklyRegular_of_finite`, using TauCeti's Cohen–Macaulay property of
regular rings `TauCeti.IsRegularLocalRing.isCohenMacaulay`), hence on `R` by the Reynolds
operator (`Representation.symmetricAlgebraReynolds`, `POLY.isWeaklyRegular_of_retraction`), and
homogeneous lifts of a basis of `R ⧸ (θ)` form a basis of `R` over `K[θ]`
(`POLY.GradedAlgebra.linearIndependent_of_isWeaklyRegular`). Since `R` is then free over the
regular ring `K[θ]` with fibres of dimension `0`, TauCeti's flat ascent
`TauCeti.Ring.IsCohenMacaulay.of_flat` gives Hochster–Eagon. The degree identity follows from
TauCeti's Hilbert series of a graded free module
(`TauCeti.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow`), and the count from the rank
`∏ᵢ dᵢ` of `Sym(V*)` over `K[θ]` (`POLY.SymmetricAlgebra.finrank_adjoin_eq_prod`) and TauCeti's
Galois rank `Representation.finrank_symmetricAlgebraInvariants`.

## Main results

* `POLY.Representation.isCohenMacaulay_symmetricAlgebraInvariants_dual`: Hochster–Eagon.
* `POLY.Representation.exists_primaryInvariants`: existence of primary invariants.
* `POLY.Representation.algebraicIndependent_of_primaryInvariants`: they are algebraically
  independent.
* `POLY.algebraicIndependent_of_finite_adjoin`: `n` elements over which an algebra of Krull
  dimension at least `n` is finite are algebraically independent.
* `POLY.Representation.exists_hironakaDecomposition` and
  `POLY.Representation.free_of_primaryInvariants`: the Hironaka decomposition.
* `POLY.Representation.card_mul_card_secondary_eq_prod` and
  `POLY.Representation.sum_X_pow_degree_secondary_eq`: the number and degrees of the secondary
  invariants.

## References

* D. J. Benson, *Polynomial Invariants of Finite Groups*, Theorem 2.2.7, p. 17, and
  Theorems 4.3.5 and 4.3.6, p. 51.
* B. Sturmfels, *Algorithms in Invariant Theory*, Theorem 2.3.1, p. 38, Theorem 2.3.5, p. 40,
  and Proposition 2.3.6, p. 41.
-/

public section

universe u

open Module TauCeti.SymmetricAlgebra

namespace POLY

/-- Elements `θ₁, …, θₙ` of a `K`-algebra `R` of Krull dimension at least `n`, over whose
subalgebra `R` is a finite module, are a polynomial generating system of that subalgebra: `K[θ]`
has the Krull dimension of `R`, and a proper quotient of a polynomial ring in `n` variables has
smaller dimension. -/
theorem bijective_aeval_of_finite_adjoin {K R ι : Type*} [Field K] [CommRing R]
    [Algebra K R] [Finite ι] {θ : ι → R}
    (hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) R)
    (hdim : Nat.card ι ≤ ringKrullDim R) :
    Function.Bijective (MvPolynomial.aeval (R := K)
      fun i ↦ (⟨θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin K (Set.range θ))) := by
  set A := Algebra.adjoin K (Set.range θ)
  set θ' : ι → A := fun i ↦ ⟨θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hθ' : A.val ∘ θ' = θ := rfl
  have htop : Algebra.adjoin K (Set.range θ') = ⊤ := by
    refine Subalgebra.map_injective (f := A.val) Subtype.val_injective ?_
    rw [AlgHom.map_adjoin, ← Set.range_comp, hθ', Algebra.map_top, Subalgebra.range_val]
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := K) θ') := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, htop]
  have hA : ringKrullDim A = ringKrullDim R :=
    (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A) (S := R)).symm
  exact ⟨RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial
      (MvPolynomial.aeval (R := K) θ').toRingHom hsurj (hA ▸ hdim), hsurj⟩

/-- Elements `θ₁, …, θₙ` of a `K`-algebra `R` of Krull dimension at least `n`, over whose
subalgebra `R` is a finite module, are algebraically independent: `K[θ]` has the Krull dimension
of `R`, and a proper quotient of a polynomial ring in `n` variables has smaller dimension. -/
theorem algebraicIndependent_of_finite_adjoin {K R ι : Type*} [Field K] [CommRing R]
    [Algebra K R] [Finite ι] {θ : ι → R}
    (hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) R)
    (hdim : Nat.card ι ≤ ringKrullDim R) : AlgebraicIndependent K θ := by
  set A := Algebra.adjoin K (Set.range θ)
  set θ' : ι → A := fun i ↦ ⟨θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hθ' : A.val ∘ θ' = θ := rfl
  rw [← hθ']
  exact AlgebraicIndependent.map' (bijective_aeval_of_finite_adjoin hfin hdim).1
    Subtype.val_injective

/-- A Noetherian algebra which is a finite free module over a Cohen–Macaulay ring is
Cohen–Macaulay: it is flat, and its fibres are finite over fields, hence of dimension zero. -/
theorem isCohenMacaulay_of_free_of_finite (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    [TauCeti.Ring.IsCohenMacaulay A] [IsNoetherianRing R] [Module.Free A R] [Module.Finite A R] :
    TauCeti.Ring.IsCohenMacaulay R := by
  refine TauCeti.Ring.IsCohenMacaulay.of_flat (R := A) (S := R) fun p _ ↦ ?_
  have : IsArtinianRing (p.Fiber R) := IsArtinianRing.of_finite p.ResidueField _
  exact TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero

namespace Representation

variable {K G V : Type*} [Field K] [Group G] [Fintype G] [Invertible (Fintype.card G : K)]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : _root_.Representation K G V)

omit [Fintype G] [Invertible (Fintype.card G : K)] in
/-- The invariants of degree zero are scalars. -/
theorem mem_bot_of_mem_grading_zero {W : Type*} [AddCommGroup W] [Module K W]
    (σ : _root_.Representation K G W) (x : σ.symmetricAlgebraInvariants)
    (hx : x ∈ σ.symmetricAlgebraInvariants.grading (homogeneousSubmodule K W) 0) :
    x ∈ (⊥ : Subalgebra K σ.symmetricAlgebraInvariants) := by
  rw [Subalgebra.mem_grading_iff] at hx
  refine Algebra.mem_bot.2 ⟨homogeneousSubmoduleZeroEquiv K W ⟨(x : _), hx⟩, Subtype.ext ?_⟩
  exact algebraMap_homogeneousSubmoduleZeroEquiv_apply K W ⟨_, hx⟩

omit [Invertible (Fintype.card G : K)] in
/-- The ring of polynomial invariants has Krull dimension `dim V`. -/
theorem natCard_le_ringKrullDim_dual :
    (Nat.card (Fin (finrank K V)) : WithBot ℕ∞) ≤
      ringKrullDim ρ.dual.symmetricAlgebraInvariants := by
  rw [ρ.dual.ringKrullDim_symmetricAlgebraInvariants, ringKrullDim_eq_finrank,
    Subspace.dual_finrank_eq, Nat.card_fin]

omit [Fintype G] [Invertible (Fintype.card G : K)] in
/-- **Primary invariants over a finite field.** Over a finite field `K` with `q` elements the
Dickson invariants `a_{n,i}`, the coefficients of
`∏_{v ∈ V*} (T - v) = ∑_{i ≤ n} a_{n,i} T ^ (q ^ i)`, are `n = dim V` invariants of `GL(V)`,
hence of `G`, of degrees `q ^ n - q ^ i`, and every linear form is a root of this monic
polynomial. Benson, §8.1, p. 93. -/
theorem exists_primaryInvariants_of_finite [Finite K] :
    ∃ θ : Fin (finrank K V) → ρ.dual.symmetricAlgebraInvariants,
      (∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
        homogeneousSubmodule K (Dual K V) d) ∧
        Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants := by
  classical
  have := Fintype.ofFinite K
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  set m := finrank K V
  let b := Module.finBasisOfFinrankEq K (Dual K V) (Subspace.dual_finrank_eq (K := K) (V := V))
  let ι := SymmetricAlgebra.ι K (Dual K V)
  let w : ℕ → SymmetricAlgebra K (Dual K V) := fun j ↦ if h : j < m then ι (b ⟨j, h⟩) else 0
  have hwj (j : Fin m) : w j = ι (b j) := by simp only [w, j.2, ↓reduceDIte, Fin.eta]
  have hw1 (j : ℕ) : w j ∈ homogeneousSubmodule K (Dual K V) 1 := by
    by_cases h : j < m
    · simp only [w, h, ↓reduceDIte]
      exact ι_mem_homogeneousSubmodule K _ _
    · simp only [w, h, ↓reduceDIte]
      exact zero_mem _
  set P := POLY.Dickson.poly (Fintype.card K) w m
  -- `P` vanishes on all linear forms, which make up a set of `q ^ m` elements.
  have hzero (u : Dual K V) : P.eval (ι u) = 0 := by
    refine POLY.Dickson.eval_poly_eq_zero_of_mem_span (K := K) w ?_
    rw [← b.sum_repr u, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, ← hwj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : Finite (Dual K V) := Module.finite_of_finite K
  have := Fintype.ofFinite (Dual K V)
  let s : Finset (SymmetricAlgebra K (Dual K V)) := Finset.univ.image ι
  have hs : s.card = Fintype.card K ^ m := by
    rw [Finset.card_image_of_injective _ (SymmetricAlgebra.ι_injective K _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := K), Subspace.dual_finrank_eq]
  have hzero' (v) (hv : v ∈ s) : P.eval v = 0 := by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    exact hzero u
  -- The coefficients of `P` are invariant.
  have hinv (i : ℕ) : POLY.Dickson.coeff (Fintype.card K) w m i ∈
      ρ.dual.symmetricAlgebraInvariants := by
    refine (ρ.dual.mem_symmetricAlgebraInvariants _).2 fun g ↦ ?_
    rw [Representation.symmetricAlgebra_apply]
    refine POLY.Dickson.map_coeff_eq w hq (SymmetricAlgebra.map K (ρ.dual g)).toRingHom s hs
      hzero' (fun v hv ↦ ?_) i
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨ι (ρ.dual g⁻¹ u), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, SymmetricAlgebra.map_apply_ι,
      Representation.self_inv_apply]
  let θ : Fin m → ρ.dual.symmetricAlgebraInvariants := fun i ↦ ⟨_, hinv i⟩
  refine ⟨θ, fun i ↦ ⟨Fintype.card K ^ m - Fintype.card K ^ (i : ℕ),
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.2),
    POLY.Dickson.coeff_mem w (homogeneousSubmodule K (Dual K V)) hq.le hw1 i.2.le⟩, ?_⟩
  -- Every linear form is integral over `K[θ]`, so `Sym(V*)` and `Sym(V*)^G` are finite over it.
  set A := Algebra.adjoin K (Set.range θ)
  have hR (i : ℕ) : POLY.Dickson.coeff (Fintype.card K) w m i ∈
      (algebraMap A (SymmetricAlgebra K (Dual K V))).rangeS := by
    rcases lt_trichotomy i m with h | rfl | h
    · exact ⟨⟨θ ⟨i, h⟩, Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩⟩, rfl⟩
    · rw [POLY.Dickson.coeff_self w (by omega)]
      exact one_mem _
    · rw [POLY.Dickson.coeff_of_lt w (by omega) h]
      exact zero_mem _
  have hlifts : P ∈ Polynomial.lifts (algebraMap A (SymmetricAlgebra K (Dual K V))) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun k ↦ ?_
    rw [← RingHom.coe_rangeS, SetLike.mem_coe]
    simp only [P, POLY.Dickson.poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Subsemiring.sum_mem _ fun i _ ↦ ?_
    split_ifs
    · exact hR i
    · exact zero_mem _
  obtain ⟨Pl, hmap, -, hmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlifts (POLY.Dickson.poly_monic w hq m)
  have hint (u : Dual K V) : IsIntegral A (ι u) :=
    ⟨Pl, hmonic, by rw [← Polynomial.eval_map, hmap]; exact hzero u⟩
  have : Algebra.IsIntegral A (SymmetricAlgebra K (Dual K V)) := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ Algebra.adjoin K (Set.range ι) := by
      rw [SymmetricAlgebra.adjoin_range_ι]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      exact hint u
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply K A]
      exact isIntegral_algebraMap
    | add _ _ _ _ hx hy => exact hx.add hy
    | mul _ _ _ _ hx hy => exact hx.mul hy
  have : Algebra.FiniteType A (SymmetricAlgebra K (Dual K V)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K A _
  have : Module.Finite A (SymmetricAlgebra K (Dual K V)) :=
    @Algebra.IsIntegral.finite A _ A.toCommRing _ _ _ _
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range θ)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherian A (SymmetricAlgebra K (Dual K V)) :=
    @isNoetherian_of_isNoetherianRing_of_finite A _ A.toCommRing.toRing _ _ _ _
  exact Module.Finite.of_injective
    (IsScalarTower.toAlgHom A ρ.dual.symmetricAlgebraInvariants
      (SymmetricAlgebra K (Dual K V))).toLinearMap Subtype.val_injective

omit [Invertible (Fintype.card G : K)] in
/-- **Existence of primary invariants** (graded Noether normalization). There are `dim V`
homogeneous invariants of positive degree over whose subalgebra the ring of polynomial
invariants is a finitely generated module. Benson, Theorem 2.2.7, p. 17; Sturmfels,
Theorem 2.3.1, p. 38. -/
theorem exists_primaryInvariants :
    ∃ θ : Fin (finrank K V) → ρ.dual.symmetricAlgebraInvariants,
      (∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
        homogeneousSubmodule K (Dual K V) d) ∧
        Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants := by
  classical
  let := Subalgebra.gradedAlgebra ρ.dual.isHomogeneous_symmetricAlgebraInvariants
  rcases finite_or_infinite K with hK | hK
  · exact exists_primaryInvariants_of_finite ρ
  · obtain ⟨d, θ, hθ, hfin, hdim⟩ := POLY.GradedAlgebra.exists_homogeneous_normalization
      (ρ.dual.symmetricAlgebraInvariants.grading (homogeneousSubmodule K (Dual K V)))
      (mem_bot_of_mem_grading_zero ρ.dual)
    rw [ρ.dual.ringKrullDim_symmetricAlgebraInvariants, ringKrullDim_eq_finrank,
      Subspace.dual_finrank_eq] at hdim
    obtain rfl : d = finrank K V := by exact_mod_cast hdim.symm
    refine ⟨θ, fun i ↦ ?_, hfin⟩
    obtain ⟨k, hk, hθk⟩ := hθ i
    exact ⟨k, hk, (Subalgebra.mem_grading_iff _ _).1 hθk⟩

variable {ρ} {θ : Fin (finrank K V) → ρ.dual.symmetricAlgebraInvariants}

omit [Invertible (Fintype.card G : K)] in
/-- Primary invariants are algebraically independent: `dim V` homogeneous invariants of positive
degree over which the invariant ring is a finite module generate a polynomial subalgebra.
Sturmfels, Theorem 2.3.1, p. 38. -/
theorem algebraicIndependent_of_primaryInvariants
    (_hθ : ∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
      homogeneousSubmodule K (Dual K V) d)
    (hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants) :
    AlgebraicIndependent K θ := by
  refine algebraicIndependent_of_finite_adjoin hfin ?_
  rw [ρ.dual.ringKrullDim_symmetricAlgebraInvariants, ringKrullDim_eq_finrank,
    Subspace.dual_finrank_eq, Nat.card_fin]

/-- **The Hironaka decomposition.** If `θ₁, …, θₙ` are primary invariants, then the ring of
polynomial invariants is a free module over `K[θ]` with a basis of homogeneous secondary
invariants `η₀ = 1, η₁, …, η_s`. Benson, Theorems 4.3.5 and 4.3.6, p. 51; Sturmfels,
Theorem 2.3.5, p. 40. -/
theorem exists_hironakaDecomposition
    (hθ : ∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
      homogeneousSubmodule K (Dual K V) d)
    (hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants) :
    ∃ (s : ℕ) (η : Fin (s + 1) → ρ.dual.symmetricAlgebraInvariants) (e : Fin (s + 1) → ℕ),
      η 0 = 1 ∧
        (∀ j, (η j : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (e j)) ∧
        LinearIndependent (Algebra.adjoin K (Set.range θ)) η ∧
        Submodule.span (Algebra.adjoin K (Set.range θ)) (Set.range η) = ⊤ := by
  classical
  choose d hd hθd using hθ
  let := Subalgebra.gradedAlgebra ρ.dual.isHomogeneous_symmetricAlgebraInvariants
  have : ∀ n, Module.Finite K (ρ.dual.symmetricAlgebraInvariants.grading
      (homogeneousSubmodule K (Dual K V)) n) := fun n ↦ POLY.GradedAlgebra.finite_grading _ n
  have hθR (i : Fin (finrank K V)) :
      θ i ∈ ρ.dual.symmetricAlgebraInvariants.grading (homogeneousSubmodule K (Dual K V)) (d i) :=
    (Subalgebra.mem_grading_iff _ _).2 (hθd i)
  have hbij := bijective_aeval_of_finite_adjoin hfin (natCard_le_ringKrullDim_dual ρ)
  -- `Sym(V*) ⧸ (θ)` is finite-dimensional, so the `θ i` are regular on `Sym(V*)`, and then, by the
  -- Reynolds operator, on the invariants.
  have hQR : Module.Finite K
      (ρ.dual.symmetricAlgebraInvariants ⧸ Ideal.ofList (List.ofFn θ)) :=
    POLY.GradedAlgebra.finite_quotient_of_finite_adjoin hfin
  have hQS : Module.Finite K (SymmetricAlgebra K (Dual K V) ⧸
      Ideal.ofList (List.ofFn fun i ↦ (θ i : SymmetricAlgebra K (Dual K V)))) := by
    have := POLY.GradedAlgebra.finite_quotient_map_of_finite (K := K)
      (B := SymmetricAlgebra K (Dual K V))
      (Ideal.ofList (List.ofFn θ))
    rwa [Ideal.map_ofList, List.map_ofFn] at this
  have hregS := POLY.SymmetricAlgebra.isWeaklyRegular_of_finite
    (Subspace.dual_finrank_eq (K := K) (V := V)).symm fun i ↦ ⟨d i, hd i, hθd i⟩
  have hregR : RingTheory.Sequence.IsWeaklyRegular ρ.dual.symmetricAlgebraInvariants
      (List.ofFn θ) :=
    POLY.isWeaklyRegular_of_retraction ρ.dual.symmetricAlgebraReynolds
      (fun r ↦ ρ.dual.symmetricAlgebraReynolds_coe r) (by rw [List.map_ofFn]; exact hregS)
  have h1 : (1 : ρ.dual.symmetricAlgebraInvariants) ∉ Ideal.ofList (List.ofFn θ) :=
    POLY.GradedAlgebra.one_notMem_ofList _ fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
      exact ⟨d i, hd i, hθR i⟩
  obtain ⟨s, η, e, hη0, hηe, hli, hspan⟩ := POLY.GradedAlgebra.exists_homogeneous_lift_basis
    (ρ.dual.symmetricAlgebraInvariants.grading (homogeneousSubmodule K (Dual K V))) h1
  obtain ⟨hliA, hspA⟩ := POLY.GradedAlgebra.linearIndependent_of_isWeaklyRegular _ hθR hbij
    (mem_bot_of_mem_grading_zero ρ.dual) hregR hηe hli hspan
  exact ⟨s, η, e, hη0, fun j ↦ (Subalgebra.mem_grading_iff _ _).1 (hηe j), hliA, hspA⟩

/-- The ring of polynomial invariants is a free module over the subalgebra generated by any
system of primary invariants. Benson, Theorems 4.3.5 and 4.3.6, p. 51. -/
theorem free_of_primaryInvariants
    (hθ : ∀ i, ∃ d, 0 < d ∧ (θ i : SymmetricAlgebra K (Dual K V)) ∈
      homogeneousSubmodule K (Dual K V) d)
    (hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants) :
    Module.Free (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants := by
  obtain ⟨s, η, -, -, -, hli, hsp⟩ := exists_hironakaDecomposition hθ hfin
  exact Module.Free.of_basis (Basis.mk hli hsp.ge)

/-- **The Hochster–Eagon theorem.** For a finite group acting linearly on a finite-dimensional
vector space `V` over a field in which `|G|` is invertible, the ring of polynomial invariants
`Sym(V*)^G` is Cohen–Macaulay. Benson, Theorem 4.3.6, p. 51. -/
theorem isCohenMacaulay_symmetricAlgebraInvariants_dual :
    TauCeti.Ring.IsCohenMacaulay ρ.dual.symmetricAlgebraInvariants := by
  obtain ⟨θ, hθ, hfin⟩ := exists_primaryInvariants ρ
  set A := Algebra.adjoin K (Set.range θ)
  -- `R` is free over the polynomial ring `K[θ]`, which is Cohen–Macaulay.
  have : Module.Free A ρ.dual.symmetricAlgebraInvariants := free_of_primaryInvariants hθ hfin
  have hbij := bijective_aeval_of_finite_adjoin hfin (natCard_le_ringKrullDim_dual ρ)
  have : TauCeti.Ring.IsCohenMacaulay A :=
    (AlgEquiv.ofBijective _ hbij).toRingEquiv.isCohenMacaulay
  have : IsNoetherianRing ρ.dual.symmetricAlgebraInvariants :=
    Algebra.FiniteType.isNoetherianRing K _
  have : Module.Finite A ρ.dual.symmetricAlgebraInvariants := hfin
  exact isCohenMacaulay_of_free_of_finite A ρ.dual.symmetricAlgebraInvariants

variable {d : Fin (finrank K V) → ℕ} {s : ℕ} {η : Fin (s + 1) → ρ.dual.symmetricAlgebraInvariants}
  {e : Fin (s + 1) → ℕ}

omit [Invertible (Fintype.card G : K)] in
/-- **The number of secondary invariants.** For a faithful action, if primary invariants `θᵢ`
of degrees `dᵢ` and homogeneous secondary invariants `η₀, …, η_s` form a Hironaka
decomposition, then `|G| (s + 1) = d₁ ⋯ dₙ`. Sturmfels, Proposition 2.3.6, p. 41. -/
theorem card_mul_card_secondary_eq_prod (hρ : Function.Injective ρ)
    (hθ : ∀ i, (θ i : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (d i))
    (_hη : ∀ j, (η j : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (e j))
    (hli : LinearIndependent (Algebra.adjoin K (Set.range θ)) η)
    (hsp : Submodule.span (Algebra.adjoin K (Set.range θ)) (Set.range η) = ⊤) :
    Fintype.card G * (s + 1) = ∏ i, d i := by
  classical
  have hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants :=
    ⟨⟨Finset.univ.image η, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hsp]⟩⟩
  have hind := algebraicIndependent_of_finite_adjoin hfin (natCard_le_ringKrullDim_dual ρ)
  -- `Sym(V*)` has rank `∏ᵢ dᵢ` over `K[θ]`.
  have hQS : Module.Finite K (SymmetricAlgebra K (Dual K V) ⧸
      Ideal.ofList (List.ofFn fun i ↦ (θ i : SymmetricAlgebra K (Dual K V)))) := by
    have : Module.Finite K
        (ρ.dual.symmetricAlgebraInvariants ⧸ Ideal.ofList (List.ofFn θ)) :=
      POLY.GradedAlgebra.finite_quotient_of_finite_adjoin hfin
    have := POLY.GradedAlgebra.finite_quotient_map_of_finite (K := K)
      (B := SymmetricAlgebra K (Dual K V)) (Ideal.ofList (List.ofFn θ))
    rwa [Ideal.map_ofList, List.map_ofFn] at this
  have hS := POLY.SymmetricAlgebra.finrank_adjoin_eq_prod
    (Subspace.dual_finrank_eq (K := K) (V := V)).symm hθ
    (hind.map' (f := ρ.dual.symmetricAlgebraInvariants.val) Subtype.val_injective)
  have hmap : (Algebra.adjoin K (Set.range θ)).map ρ.dual.symmetricAlgebraInvariants.val =
      Algebra.adjoin K (Set.range fun i ↦ (θ i : SymmetricAlgebra K (Dual K V))) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hAS : finrank (Algebra.adjoin K (Set.range θ)) (SymmetricAlgebra K (Dual K V)) =
      finrank (Algebra.adjoin K (Set.range fun i ↦ (θ i : SymmetricAlgebra K (Dual K V))))
        (SymmetricAlgebra K (Dual K V)) :=
    Algebra.finrank_eq_of_equiv_equiv (((Algebra.adjoin K (Set.range θ)).equivMapOfInjective _
      Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ hmap)).toRingEquiv
      (RingEquiv.refl _) (by ext; rfl)
  -- The tower `K[θ] ⊆ Sym(V*)^G ⊆ Sym(V*)`.
  have : StrongRankCondition (Algebra.adjoin K (Set.range θ)) :=
    @commRing_strongRankCondition _ (Algebra.adjoin K (Set.range θ)).toCommRing _
  have htower := Module.IsTorsionFree.finrank_mul_finrank (Algebra.adjoin K (Set.range θ))
    ρ.dual.symmetricAlgebraInvariants (SymmetricAlgebra K (Dual K V))
  rw [Module.finrank_eq_card_basis (Basis.mk hli hsp.ge), Fintype.card_fin,
    ρ.dual.finrank_symmetricAlgebraInvariants (ρ.dual_injective_iff.2 hρ), Nat.card_eq_fintype_card,
    hAS, hS] at htower
  rw [← htower, mul_comm]

omit [Invertible (Fintype.card G : K)] in
/-- **The degrees of the secondary invariants.** If primary invariants `θᵢ` of degrees `dᵢ` and
homogeneous secondary invariants `ηⱼ` of degrees `eⱼ` form a Hironaka decomposition, then
`∑ⱼ t ^ eⱼ = H_G(t) ∏ᵢ (1 - t ^ dᵢ)`, where `H_G(t) = ∑ₖ dim_K (Sym(V*)^G)ₖ tᵏ`. Sturmfels,
Proposition 2.3.6, p. 41. -/
theorem sum_X_pow_degree_secondary_eq
    (hθ : ∀ i, (θ i : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (d i))
    (hη : ∀ j, (η j : SymmetricAlgebra K (Dual K V)) ∈ homogeneousSubmodule K (Dual K V) (e j))
    (hli : LinearIndependent (Algebra.adjoin K (Set.range θ)) η)
    (hsp : Submodule.span (Algebra.adjoin K (Set.range θ)) (Set.range η) = ⊤) :
    ∑ j, (PowerSeries.X : PowerSeries ℤ) ^ e j =
      PowerSeries.mk (fun k ↦ (finrank K
          ↥(Subalgebra.toSubmodule ρ.dual.symmetricAlgebraInvariants ⊓
            homogeneousSubmodule K (Dual K V) k) : ℤ)) *
        ∏ i, (1 - PowerSeries.X ^ d i) := by
  classical
  let := Subalgebra.gradedAlgebra ρ.dual.isHomogeneous_symmetricAlgebraInvariants
  have : ∀ n, Module.Finite K (ρ.dual.symmetricAlgebraInvariants.grading
      (homogeneousSubmodule K (Dual K V)) n) := fun n ↦ POLY.GradedAlgebra.finite_grading _ n
  have hθR (i : Fin (finrank K V)) :
      θ i ∈ ρ.dual.symmetricAlgebraInvariants.grading (homogeneousSubmodule K (Dual K V)) (d i) :=
    (Subalgebra.mem_grading_iff _ _).2 (hθ i)
  have hfin : Module.Finite (Algebra.adjoin K (Set.range θ)) ρ.dual.symmetricAlgebraInvariants :=
    ⟨⟨Finset.univ.image η, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hsp]⟩⟩
  have h := POLY.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow_eq_sum _ ℤ hθR
    (bijective_aeval_of_finite_adjoin hfin (natCard_le_ringKrullDim_dual ρ))
    (mem_bot_of_mem_grading_zero ρ.dual) (POLY.GradedAlgebra.isHomogeneous_adjoin_range _ hθR)
    (fun j ↦ (Subalgebra.mem_grading_iff _ _).2 (hη j)) hli hsp
  simp_rw [Subalgebra.finrank_grading] at h
  exact h.symm

end Representation

end POLY
