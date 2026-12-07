/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import POLY.Nullstellensatz.Finiteness
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.KrullDimension.Zero
import POLY.Nullstellensatz.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Multiplicities of the zeros of a zero-dimensional ideal

Let `F` be an algebraically closed field and `I ⊆ F[x₁, …, xₙ]` an ideal with `F[x]/I`
finite-dimensional, so that `V(I) = {p₁, …, p_m}` is finite. With `𝒪_p` the local ring of
`Fⁿ` at `p` (the localization of `F[x]` at the maximal ideal of `p`) and
`m(p) = dim_F 𝒪_p / I 𝒪_p` the multiplicity of `p` as a zero of `I`, one has
(synopsis item 13.5):

* `F[x]/I ≅ ∏ᵢ 𝒪_{pᵢ} / I 𝒪_{pᵢ}` by the canonical map;
* `dim_F F[x]/I = ∑ᵢ m(pᵢ)`;
* (Stickelberger) for `h ∈ F[x]`, the multiplication map `m_h` on `F[x]/I` has characteristic
  polynomial `∏ᵢ (u - h(pᵢ)) ^ m(pᵢ)`.

The local ring at `p` is the localization at the kernel of evaluation at `p`, which is defined
over any field. The multiplicity is a `Module.finrank`, so it is `0` where `𝒪_p / I 𝒪_p` is
infinite-dimensional; under the hypotheses of the theorems it is finite.

The proofs identify `𝒪_p / I 𝒪_p` with the localization of the Artinian ring `F[x]/I` at the
maximal ideal of `p` (`POLY.MvPolynomial.pointIdeal`), use the Nullstellensatz to see that these
are all the maximal ideals, and use Mathlib's decomposition of an Artinian ring as the product of
its localizations (`MaximalSpectrum.toPiLocalizationEquiv`). On each local factor `h - h(p)` is
nilpotent, and TauCeti's `LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul` computes the
characteristic polynomial there.

## Main definitions

* `POLY.MvPolynomial.LocalRingAt p`: the local ring `𝒪_p` of `Fⁿ` at `p`.
* `POLY.MvPolynomial.localMultiplicity I p`: `dim_F 𝒪_p / I 𝒪_p`.
* `POLY.MvPolynomial.LocalQuotient I p`: the quotient `𝒪_p / I 𝒪_p`.
* `POLY.MvPolynomial.toPiLocalQuotient I`: the canonical map `F[x]/I → ∏_{p ∈ V(I)} 𝒪_p/I𝒪_p`.
* `POLY.MvPolynomial.pointIdeal I p`: the maximal ideal of `F[x]/I` at a zero `p` of `I`.
* `POLY.MvPolynomial.pointEquiv I`: zeros of `I` ↔ maximal ideals of `F[x]/I`.

## Main results

* `POLY.MvPolynomial.localMultiplicity_eq_zero_of_notMem_zeroLocus` and
  `POLY.MvPolynomial.one_le_localMultiplicity`: the multiplicity is positive exactly at zeros.
* `POLY.MvPolynomial.bijective_toPiLocalQuotient`: the decomposition of `F[x]/I`.
* `POLY.MvPolynomial.finrank_quotient_eq_finsum_localMultiplicity`: `dim F[x]/I = ∑ m(p)`.
* `POLY.MvPolynomial.charpoly_mulLeft_quotient`: Stickelberger's theorem.
* `POLY.MvPolynomial.finite_zeroLocus`: a zero-dimensional ideal over an algebraically closed
  field has finitely many zeros.

## References

* D. Cox, J. Little and D. O'Shea, *Using Algebraic Geometry*, Ch. 4, Definition (2.1), p. 146,
  Theorem (2.2), p. 148, Corollary (2.5), p. 150, and Proposition (2.7), p. 150; Ch. 2,
  Theorem (4.5), p. 59.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable {σ F : Type*} [Field F]

/-- The polynomials vanishing at a point form a prime ideal, the kernel of evaluation. -/
instance isPrime_ker_eval (p : σ → F) : (RingHom.ker (eval p : MvPolynomial σ F →+* F)).IsPrime :=
  RingHom.ker_isPrime _

/-- The local ring `𝒪_p` of affine space at a point `p ∈ F^σ`: the localization of `F[x]` at the
prime ideal of polynomials vanishing at `p`. -/
abbrev LocalRingAt (p : σ → F) : Type _ :=
  Localization.AtPrime (RingHom.ker (eval p : MvPolynomial σ F →+* F))

/-- The multiplicity of `p` as a zero of the ideal `I`: `dim_F 𝒪_p / I 𝒪_p`. It is `0` where
this quotient is infinite-dimensional. Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4,
Definition (2.1), p. 146. -/
noncomputable def localMultiplicity (I : Ideal (MvPolynomial σ F)) (p : σ → F) : ℕ :=
  Module.finrank F (LocalRingAt p ⧸ Ideal.map (algebraMap (MvPolynomial σ F) (LocalRingAt p)) I)

/-- The defining formula of the multiplicity of a zero. -/
theorem localMultiplicity_def (I : Ideal (MvPolynomial σ F)) (p : σ → F) :
    localMultiplicity I p =
      Module.finrank F
        (LocalRingAt p ⧸ Ideal.map (algebraMap (MvPolynomial σ F) (LocalRingAt p)) I) := by
  rw [localMultiplicity]

/-- A point that is not a zero of `I` has multiplicity `0`: some member of `I` is a unit in the
local ring there. -/
theorem localMultiplicity_eq_zero_of_notMem_zeroLocus {I : Ideal (MvPolynomial σ F)}
    {p : σ → F} (hp : p ∉ zeroLocus F I) : localMultiplicity I p = 0 := by
  simp only [mem_zeroLocus_iff, not_forall] at hp
  obtain ⟨f, hfI, hf⟩ := hp
  have hf' : f ∈ (RingHom.ker (eval p : MvPolynomial σ F →+* F)).primeCompl := by
    simpa [Ideal.primeCompl, RingHom.mem_ker] using hf
  have htop : Ideal.map (algebraMap (MvPolynomial σ F) (LocalRingAt p)) I = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hfI)
      (IsLocalization.map_units (LocalRingAt p) ⟨f, hf'⟩)
  rw [localMultiplicity_def, htop]
  have : Subsingleton (LocalRingAt p ⧸ (⊤ : Ideal (LocalRingAt p))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-- The quotient `𝒪_p / I 𝒪_p` of the local ring at `p`, whose dimension is the multiplicity. -/
abbrev LocalQuotient (I : Ideal (MvPolynomial σ F)) (p : σ → F) : Type _ :=
  LocalRingAt p ⧸ Ideal.map (algebraMap (MvPolynomial σ F) (LocalRingAt p)) I

/-- The scalar tower `F → F[x]/I → 𝒪_p / I 𝒪_p`. -/
instance (I : Ideal (MvPolynomial σ F)) (p : σ → F) :
    IsScalarTower F (MvPolynomial σ F ⧸ I) (LocalQuotient I p) :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := MvPolynomial σ F ⧸ I) fun _ ↦ rfl

/-- The maximal ideal of `F[x]/I` of the classes vanishing at the zero `p` of `I`. -/
noncomputable def pointIdeal (I : Ideal (MvPolynomial σ F)) (p : zeroLocus F I) :
    Ideal (MvPolynomial σ F ⧸ I) :=
  RingHom.ker (evalQuotient (K := F) I p)

/-- A class lies in the ideal of the point `p` exactly when its representatives vanish at
`p`. -/
theorem mk_mem_pointIdeal {I : Ideal (MvPolynomial σ F)} {p : zeroLocus F I}
    {f : MvPolynomial σ F} : Ideal.Quotient.mk I f ∈ pointIdeal I p ↔ eval (p : σ → F) f = 0 := by
  rw [pointIdeal, RingHom.mem_ker, evalQuotient_mk, aeval_eq_eval]

/-- The ideal of a zero of `I` in `F[x]/I` is maximal: the quotient is `F`. -/
instance isMaximal_pointIdeal (I : Ideal (MvPolynomial σ F)) (p : zeroLocus F I) :
    (pointIdeal I p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦
    ⟨Ideal.Quotient.mk I (C c), by rw [evalQuotient_mk, aeval_C, Algebra.algebraMap_self_apply]⟩

/-- The polynomials not vanishing at the zero `p` of `I` map onto the complement of the ideal of
`p` in `F[x]/I`. -/
theorem algebraMapSubmonoid_primeCompl_eq (I : Ideal (MvPolynomial σ F)) (p : zeroLocus F I) :
    Algebra.algebraMapSubmonoid (MvPolynomial σ F ⧸ I)
      (RingHom.ker (eval (p : σ → F) : MvPolynomial σ F →+* F)).primeCompl =
      (pointIdeal I p).primeCompl := by
  ext a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_compl_iff, SetLike.mem_coe, RingHom.mem_ker, mk_mem_pointIdeal]
  refine ⟨fun ⟨g, hg, hgf⟩ hf ↦ hg ?_, fun hf ↦ ⟨f, hf, rfl⟩⟩
  have : g - f ∈ I := Ideal.Quotient.eq.mp hgf
  have h0 := p.2 _ this
  rw [aeval_eq_eval, map_sub, hf, sub_zero] at h0
  exact h0

/-- `𝒪_p / I 𝒪_p` is the localization of `F[x]/I` at the ideal of the zero `p`. -/
instance isLocalization_localQuotient (I : Ideal (MvPolynomial σ F)) (p : zeroLocus F I) :
    IsLocalization.AtPrime (LocalQuotient I (p : σ → F)) (pointIdeal I p) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (MvPolynomial σ F ⧸ I)
      (RingHom.ker (eval (p : σ → F) : MvPolynomial σ F →+* F)).primeCompl)
      (LocalQuotient I (p : σ → F)) := inferInstance
  rwa [algebraMapSubmonoid_primeCompl_eq] at this


/-- If `F[x]/I` is finite-dimensional, so is `𝒪_p / I 𝒪_p`: it is a localization of the
Artinian ring `F[x]/I`, hence a quotient of it. -/
theorem finite_localQuotient (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] (p : zeroLocus F I) :
    Module.Finite F (LocalQuotient I (p : σ → F)) := by
  have : IsArtinianRing (MvPolynomial σ F ⧸ I) := IsArtinianRing.of_finite F _
  exact Module.Finite.of_surjective
    (IsScalarTower.toAlgHom F (MvPolynomial σ F ⧸ I) (LocalQuotient I (p : σ → F))).toLinearMap
    (IsArtinianRing.localization_surjective (pointIdeal I p).primeCompl
      (LocalQuotient I (p : σ → F)))

/-- A zero of an ideal `I` with `F[x]/I` finite-dimensional has multiplicity at least `1`.
Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4, Corollary (2.5), p. 150. -/
theorem one_le_localMultiplicity {I : Ideal (MvPolynomial σ F)}
    [Module.Finite F (MvPolynomial σ F ⧸ I)] {p : σ → F} (hp : p ∈ zeroLocus F I) :
    1 ≤ localMultiplicity I p := by
  have := finite_localQuotient I ⟨p, hp⟩
  have : IsLocalization.AtPrime (LocalQuotient I p) (pointIdeal I ⟨p, hp⟩) :=
    isLocalization_localQuotient I ⟨p, hp⟩
  have : Nontrivial (LocalQuotient I p) :=
    (IsLocalization.AtPrime.isLocalRing (LocalQuotient I p) (pointIdeal I ⟨p, hp⟩)).toNontrivial
  rw [localMultiplicity_def]
  exact Module.finrank_pos


/-- The canonical map `F[x]/I → ∏_{p ∈ V(I)} 𝒪_p / I 𝒪_p`, induced by the localization maps. -/
noncomputable def toPiLocalQuotient (I : Ideal (MvPolynomial σ F)) :
    MvPolynomial σ F ⧸ I →ₐ[F] ∀ p : zeroLocus F I,
      LocalRingAt (p : σ → F) ⧸
        Ideal.map (algebraMap (MvPolynomial σ F) (LocalRingAt (p : σ → F))) I :=
  AlgHom.pi fun p ↦
    Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom F (MvPolynomial σ F) (LocalRingAt (p : σ → F)))
      Ideal.le_comap_map

/-- The components of the canonical map `F[x]/I → ∏ 𝒪_p / I 𝒪_p` are the localization maps. -/
theorem toPiLocalQuotient_apply (I : Ideal (MvPolynomial σ F)) (x : MvPolynomial σ F ⧸ I)
    (p : zeroLocus F I) :
    toPiLocalQuotient I x p =
      algebraMap (MvPolynomial σ F ⧸ I) (LocalQuotient I (p : σ → F)) x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Distinct zeros of `I` have distinct ideals in `F[x]/I`. -/
theorem pointIdeal_injective (I : Ideal (MvPolynomial σ F)) :
    Function.Injective (pointIdeal I) := by
  intro p q h
  ext i
  have hp : Ideal.Quotient.mk I (X i - C ((p : σ → F) i)) ∈ pointIdeal I p := by
    rw [mk_mem_pointIdeal]
    simp
  rw [h, mk_mem_pointIdeal] at hp
  simp only [map_sub, eval_X, eval_C] at hp
  exact (sub_eq_zero.mp hp).symm

/-- Over an algebraically closed field, with finitely many variables, every maximal ideal of
`F[x]/I` is the ideal of a zero of `I` (the Nullstellensatz). -/
theorem exists_pointIdeal_eq [IsAlgClosed F] [Finite σ] {I : Ideal (MvPolynomial σ F)}
    (M : Ideal (MvPolynomial σ F ⧸ I)) [hM : M.IsMaximal] : ∃ p, pointIdeal I p = M := by
  have hc : (M.comap (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨w, hw⟩ := eq_vanishingIdeal_singleton_of_isMaximal F hc
  have hmem (f : MvPolynomial σ F) : Ideal.Quotient.mk I f ∈ M ↔ eval w f = 0 := by
    rw [← Ideal.mem_comap, hw, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  refine ⟨⟨w, fun f hf ↦ ?_⟩, ?_⟩
  · rw [aeval_eq_eval, ← hmem, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact M.zero_mem
  · ext a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [mk_mem_pointIdeal, hmem]

/-- Over an algebraically closed field, with finitely many variables, the zeros of `I`
correspond to the maximal ideals of `F[x]/I`. -/
noncomputable def pointEquiv [IsAlgClosed F] [Finite σ] (I : Ideal (MvPolynomial σ F)) :
    zeroLocus F I ≃ MaximalSpectrum (MvPolynomial σ F ⧸ I) :=
  Equiv.ofBijective (fun p ↦ ⟨pointIdeal I p, inferInstance⟩)
    ⟨fun p q h ↦ pointIdeal_injective I (congr_arg MaximalSpectrum.asIdeal h),
      fun M ↦ by
        have := M.isMaximal
        obtain ⟨p, hp⟩ := exists_pointIdeal_eq M.asIdeal
        exact ⟨p, MaximalSpectrum.ext hp⟩⟩


/-- The dimension of `F[x]/I` is the sum of the multiplicities of the zeros, indexed by the
finite type of zeros. -/
theorem finrank_quotient_eq_sum [IsAlgClosed F] [Finite σ] (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] [Fintype (zeroLocus F I)] :
    Module.finrank F (MvPolynomial σ F ⧸ I) =
      ∑ p : zeroLocus F I, localMultiplicity I (p : σ → F) := by
  have : IsArtinianRing (MvPolynomial σ F ⧸ I) := .of_finite F _
  have := Fintype.ofFinite (MaximalSpectrum (MvPolynomial σ F ⧸ I))
  have := finite_localQuotient I
  let e : (MvPolynomial σ F ⧸ I) ≃ₗ[F] ∀ p : zeroLocus F I, LocalQuotient I (p : σ → F) :=
    ((MaximalSpectrum.toPiLocalizationEquiv _).restrictScalars F).toLinearEquiv ≪≫ₗ
      (LinearEquiv.piCongrLeft F (fun M ↦ Localization.AtPrime M.asIdeal) (pointEquiv I)).symm ≪≫ₗ
      LinearEquiv.piCongrRight fun p ↦ ((IsLocalization.algEquiv (pointIdeal I p).primeCompl
        (Localization.AtPrime (pointIdeal I p)) (LocalQuotient I (p : σ → F))).restrictScalars
          F).toLinearEquiv
  have (p : zeroLocus F I) : Module.Free F (LocalQuotient I (p : σ → F)) :=
    Module.Free.of_divisionRing F _
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  rfl


/-- A zero-dimensional ideal over an algebraically closed field has finitely many zeros. -/
theorem finite_zeroLocus [IsAlgClosed F] [Finite σ] (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] : (zeroLocus F I).Finite := by
  have : IsArtinianRing (MvPolynomial σ F ⧸ I) := .of_finite F _
  exact Set.finite_coe_iff.mp ((pointEquiv I).finite_iff.mpr inferInstance)

/-- **Decomposition of a zero-dimensional quotient.** Over an algebraically closed field, if
`F[x]/I` is finite-dimensional, then the canonical map `F[x]/I → ∏_{p ∈ V(I)} 𝒪_p / I 𝒪_p` is
an isomorphism. Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4, Theorem (2.2), p. 148. -/
theorem bijective_toPiLocalQuotient [IsAlgClosed F] [Finite σ] (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] :
    Function.Bijective (toPiLocalQuotient I) := by
  have : IsArtinianRing (MvPolynomial σ F ⧸ I) := .of_finite F _
  let e : (MvPolynomial σ F ⧸ I) ≃ ∀ p : zeroLocus F I, LocalQuotient I (p : σ → F) :=
    (MaximalSpectrum.toPiLocalizationEquiv _).toEquiv.trans <|
      (Equiv.piCongrLeft (fun M ↦ Localization.AtPrime M.asIdeal) (pointEquiv I)).symm.trans <|
      Equiv.piCongrRight fun p ↦ (IsLocalization.algEquiv (pointIdeal I p).primeCompl
        (Localization.AtPrime (pointIdeal I p)) (LocalQuotient I (p : σ → F))).toEquiv
  have he : ⇑e = toPiLocalQuotient I := by
    ext x p
    rw [toPiLocalQuotient_apply]
    simp only [e, Equiv.trans_apply]
    exact (IsLocalization.algEquiv (pointIdeal I p).primeCompl
        (Localization.AtPrime (pointIdeal I p)) (LocalQuotient I (p : σ → F))).commutes x
  exact he ▸ e.bijective


/-- **Counting zeros with multiplicity.** Over an algebraically closed field, if `F[x]/I` is
finite-dimensional, then its dimension is the sum of the multiplicities of the zeros of `I`.
Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4, Corollary (2.5), p. 150. -/
theorem finrank_quotient_eq_finsum_localMultiplicity [IsAlgClosed F] [Finite σ]
    (I : Ideal (MvPolynomial σ F)) [Module.Finite F (MvPolynomial σ F ⧸ I)] :
    Module.finrank F (MvPolynomial σ F ⧸ I) = ∑ᶠ p ∈ zeroLocus F I, localMultiplicity I p := by
  have := (finite_zeroLocus I).fintype
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, finrank_quotient_eq_sum]


/-- At a zero `p` of a zero-dimensional ideal `I`, the image of `h - h(p)` in `𝒪_p / I 𝒪_p` is
nilpotent: it lies in the maximal ideal of a local Artinian ring. -/
theorem isNilpotent_algebraMap_sub (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] (p : zeroLocus F I) (h : MvPolynomial σ F) :
    IsNilpotent (algebraMap (MvPolynomial σ F ⧸ I) (LocalQuotient I (p : σ → F))
      (Ideal.Quotient.mk I (h - C (eval (p : σ → F) h)))) := by
  have : IsArtinianRing (MvPolynomial σ F ⧸ I) := .of_finite F _
  have ha : Ideal.Quotient.mk I (h - C (eval (p : σ → F) h)) ∈ pointIdeal I p := by
    rw [mk_mem_pointIdeal]
    simp
  have hloc : IsNilpotent (algebraMap _ (Localization.AtPrime (pointIdeal I p))
      (Ideal.Quotient.mk I (h - C (eval (p : σ → F) h)))) := by
    have : IsArtinianRing (Localization.AtPrime (pointIdeal I p)) := inferInstance
    have : Ring.KrullDimLE 0 (Localization.AtPrime (pointIdeal I p)) :=
      IsArtinianRing.instKrullDimLEOfNatNat (Localization.AtPrime (pointIdeal I p))
    refine mem_nilradical.mp ?_
    rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal,
      IsLocalization.AtPrime.to_map_mem_maximal_iff _ (pointIdeal I p)]
    exact ha
  have := (hloc.map (IsLocalization.algEquiv (pointIdeal I p).primeCompl
    (Localization.AtPrime (pointIdeal I p)) (LocalQuotient I (p : σ → F))))
  rwa [AlgEquiv.commutes] at this

/-- On `𝒪_p / I 𝒪_p`, multiplication by `h` differs from `h(p)` times the identity by a
nilpotent map. -/
theorem isNilpotent_mulLeft_sub_smul (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] (p : zeroLocus F I) (h : MvPolynomial σ F) :
    IsNilpotent (LinearMap.mulLeft F (algebraMap (MvPolynomial σ F ⧸ I)
      (LocalQuotient I (p : σ → F)) (Ideal.Quotient.mk I h)) - eval (p : σ → F) h • 1) := by
  have := (isNilpotent_algebraMap_sub I p h).map (Algebra.lmul F (LocalQuotient I (p : σ → F)))
  convert this using 1
  rw [map_sub, map_sub, map_sub, Algebra.coe_lmul_eq_mul]
  congr 1
  rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
    ← IsScalarTower.algebraMap_apply]
  rw [← Algebra.coe_lmul_eq_mul, AlgHom.commutes, Module.algebraMap_end_eq_smul_id]
  rfl


/-- **Stickelberger's theorem.** Over an algebraically closed field, if `F[x]/I` is
finite-dimensional, then for every `h ∈ F[x]` the multiplication by `h` on `F[x]/I` has
characteristic polynomial `∏_{p ∈ V(I)} (u - h(p)) ^ m(p)`. In particular its eigenvalues are
the values of `h` at the zeros of `I`. Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4,
Proposition (2.7), p. 150, and Ch. 2, Theorem (4.5), p. 59. -/
theorem charpoly_mulLeft_quotient [IsAlgClosed F] [Finite σ] (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] (h : MvPolynomial σ F) :
    (LinearMap.mulLeft F (Ideal.Quotient.mk I h)).charpoly =
      ∏ᶠ p ∈ zeroLocus F I, (Polynomial.X - Polynomial.C (eval p h)) ^ localMultiplicity I p := by
  have := (finite_zeroLocus I).fintype
  have := finite_localQuotient I
  have (p : zeroLocus F I) : Module.Free F (LocalQuotient I (p : σ → F)) :=
    Module.Free.of_divisionRing F _
  let e : (MvPolynomial σ F ⧸ I) ≃ₗ[F] ∀ p : zeroLocus F I, LocalQuotient I (p : σ → F) :=
    LinearEquiv.ofBijective (toPiLocalQuotient I).toLinearMap (bijective_toPiLocalQuotient I)
  have he : e.conj (LinearMap.mulLeft F (Ideal.Quotient.mk I h)) =
      LinearMap.pi fun p : zeroLocus F I ↦ LinearMap.mulLeft F (algebraMap (MvPolynomial σ F ⧸ I)
        (LocalQuotient I (p : σ → F)) (Ideal.Quotient.mk I h)) ∘ₗ LinearMap.proj p := by
    have he' (y : MvPolynomial σ F ⧸ I) (p : zeroLocus F I) :
        e y p = algebraMap _ (LocalQuotient I (p : σ → F)) y :=
      toPiLocalQuotient_apply I y p
    refine LinearMap.ext fun x ↦ funext fun p ↦ ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply, LinearMap.pi_apply,
      LinearMap.proj_apply, he', map_mul]
  classical
  let : Module F (∀ p : zeroLocus F I, LocalQuotient I (p : σ → F)) :=
    @Pi.module (zeroLocus F I) (fun p ↦ LocalQuotient I (p : σ → F)) F _
      (fun _ ↦ AddCommGroup.toAddCommMonoid) (fun _ ↦ inferInstance)
  have : Module.Free F (∀ p : zeroLocus F I, LocalQuotient I (p : σ → F)) :=
    @Module.Free.of_divisionRing F (∀ p : zeroLocus F I, LocalQuotient I (p : σ → F)) _
      Pi.addCommGroup _
  have : Module.Finite F (∀ p : zeroLocus F I, LocalQuotient I (p : σ → F)) :=
    Module.Finite.pi
  have key := LinearEquiv.charpoly_conj (R := F) (M₁ := MvPolynomial σ F ⧸ I)
    (M₂ := ∀ p : zeroLocus F I, LocalQuotient I (p : σ → F)) e
    (LinearMap.mulLeft F (Ideal.Quotient.mk I h))
  rw [← key, he]
  refine (POLY.LinearMap.charpoly_pi
    (M := fun p : zeroLocus F I ↦ LocalQuotient I (p : σ → F)) _).trans ?_
  rw [← finprod_set_coe_eq_finprod_mem, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [localMultiplicity_def]
  exact LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul _ _ (isNilpotent_mulLeft_sub_smul I p h)


end MvPolynomial

end POLY
