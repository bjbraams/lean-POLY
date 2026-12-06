/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Nullstellensatz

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

## Main definitions

* `POLY.MvPolynomial.LocalRingAt p`: the local ring `𝒪_p` of `Fⁿ` at `p`.
* `POLY.MvPolynomial.localMultiplicity I p`: `dim_F 𝒪_p / I 𝒪_p`.
* `POLY.MvPolynomial.toPiLocalQuotient I`: the canonical map `F[x]/I → ∏_{p ∈ V(I)} 𝒪_p/I𝒪_p`.

## Main results

* `POLY.MvPolynomial.localMultiplicity_eq_zero_of_notMem_zeroLocus` and
  `POLY.MvPolynomial.one_le_localMultiplicity`: the multiplicity is positive exactly at zeros.
* `POLY.MvPolynomial.bijective_toPiLocalQuotient`: the decomposition of `F[x]/I`.
* `POLY.MvPolynomial.finrank_quotient_eq_finsum_localMultiplicity`: `dim F[x]/I = ∑ m(p)`.
* `POLY.MvPolynomial.charpoly_mulLeft_quotient`: Stickelberger's theorem.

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

/-- A zero of an ideal `I` with `F[x]/I` finite-dimensional has multiplicity at least `1`.
Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4, Corollary (2.5), p. 150. -/
theorem one_le_localMultiplicity {I : Ideal (MvPolynomial σ F)}
    [Module.Finite F (MvPolynomial σ F ⧸ I)] {p : σ → F} (hp : p ∈ zeroLocus F I) :
    1 ≤ localMultiplicity I p := by
  sorry

/-- The canonical map `F[x]/I → ∏_{p ∈ V(I)} 𝒪_p / I 𝒪_p`, induced by the localization maps. -/
noncomputable def toPiLocalQuotient (I : Ideal (MvPolynomial σ F)) :
    MvPolynomial σ F ⧸ I →ₐ[F] ∀ p : zeroLocus F I,
      LocalRingAt (p : σ → F) ⧸
        Ideal.map (algebraMap (MvPolynomial σ F) (LocalRingAt (p : σ → F))) I :=
  AlgHom.pi fun p ↦
    Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom F (MvPolynomial σ F) (LocalRingAt (p : σ → F)))
      Ideal.le_comap_map

/-- **Decomposition of a zero-dimensional quotient.** Over an algebraically closed field, if
`F[x]/I` is finite-dimensional, then the canonical map `F[x]/I → ∏_{p ∈ V(I)} 𝒪_p / I 𝒪_p` is
an isomorphism. Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4, Theorem (2.2), p. 148. -/
theorem bijective_toPiLocalQuotient [IsAlgClosed F] [Finite σ] (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] :
    Function.Bijective (toPiLocalQuotient I) := by
  sorry

/-- **Counting zeros with multiplicity.** Over an algebraically closed field, if `F[x]/I` is
finite-dimensional, then its dimension is the sum of the multiplicities of the zeros of `I`.
Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4, Corollary (2.5), p. 150. -/
theorem finrank_quotient_eq_finsum_localMultiplicity [IsAlgClosed F] [Finite σ]
    (I : Ideal (MvPolynomial σ F)) [Module.Finite F (MvPolynomial σ F ⧸ I)] :
    Module.finrank F (MvPolynomial σ F ⧸ I) = ∑ᶠ p ∈ zeroLocus F I, localMultiplicity I p := by
  sorry

/-- **Stickelberger's theorem.** Over an algebraically closed field, if `F[x]/I` is
finite-dimensional, then for every `h ∈ F[x]` the multiplication by `h` on `F[x]/I` has
characteristic polynomial `∏_{p ∈ V(I)} (u - h(p)) ^ m(p)`. In particular its eigenvalues are
the values of `h` at the zeros of `I`. Cox–Little–O'Shea, *Using Algebraic Geometry*, Ch. 4,
Proposition (2.7), p. 150, and Ch. 2, Theorem (4.5), p. 59. -/
theorem charpoly_mulLeft_quotient [IsAlgClosed F] [Finite σ] (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] (h : MvPolynomial σ F) :
    (LinearMap.mulLeft F (Ideal.Quotient.mk I h)).charpoly =
      ∏ᶠ p ∈ zeroLocus F I, (Polynomial.X - Polynomial.C (eval p h)) ^ localMultiplicity I p := by
  sorry

end MvPolynomial

end POLY
