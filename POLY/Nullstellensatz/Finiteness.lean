/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.Data.Finsupp.Interval
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The finiteness theorem for zero-dimensional ideals

Let `F` be a field, `I ⊆ F[x₁, …, xₙ]` an ideal, `m` a monomial order and `K` an algebraically
closed extension of `F`. The following are equivalent (synopsis item 13.4):

1. for each `i`, some power `xᵢ ^ kᵢ` lies in the ideal `⟨lt(I)⟩` of leading terms;
2. there are only finitely many standard monomials (exponents not divisible by a leading
   exponent of a nonzero member of `I`);
3. `F[x]/I` is finite-dimensional over `F`;
4. for each `i`, `I` contains a nonzero polynomial in `xᵢ` alone;
5. the zero set `V_K(I) ⊆ Kⁿ` is finite.

If they hold, then `#V_K(I) ≤ dim_F F[x]/I`, and if `F` is algebraically closed, then
`#V_F(I) = dim_F F[x]/I` exactly when `I` is radical. The sources state condition 5 for the
algebraic closure (or for `F` algebraically closed); it holds for every algebraically closed
extension, since `dim_F F[x]/I` does not change under extension of the field.

Cardinalities are `Set.encard`, so that an infinite zero set is not counted as `0`. TauCeti's
basis of `F[x]/I` by standard monomials (`MonomialOrder.IsGroebnerBasis.basisQuotient`) gives the
equivalence of 2 and 3. The zeros of `I` in `Kⁿ` are the `F`-algebra maps `F[x]/I → K`, and
distinct algebra maps are linearly independent (Mathlib's `card_algHom_le_finrank`), which gives
the bound `#V_K(I) ≤ dim_F F[x]/I`; condition 5 implies 3 by the Nullstellensatz, which makes
`F[x]/I` a Jacobson ring with finitely many maximal ideals.

## Main results

* `POLY.MvPolynomial.bijective_evalQuotient`: the zeros of `I` in `Kⁿ` are the `F`-algebra maps
  `F[x]/I → K`.
* `POLY.MvPolynomial.finrank_eq_natCard_algHom_of_isReduced`: a finite-dimensional reduced algebra
  over an algebraically closed field `F` has `dim` algebra maps to `F`.

* `POLY.MvPolynomial.tfae_finite_quotient`: the five conditions are equivalent.
* `POLY.MvPolynomial.encard_zeroLocus_le_finrank`: `#V_K(I) ≤ dim_F F[x]/I`.
* `POLY.MvPolynomial.encard_zeroLocus_eq_finrank_iff_isRadical`: equality over an algebraically
  closed field exactly for radical ideals.

## References

* D. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, §5.3, Theorem 6,
  p. 251, Proposition 7, p. 253, and Exercise 12, p. 257.
* T. Becker and V. Weispfenning, *Gröbner Bases*, Lemma 6.50, p. 272, and Theorem 6.54, p. 274.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable {σ F : Type*} [Field F]

/-- The `F`-algebra map `F[x]/I → K` given by evaluation at a zero of `I`. -/
noncomputable def evalQuotient {K : Type*} [Field K] [Algebra F K] (I : Ideal (MvPolynomial σ F))
    (p : zeroLocus K I) : MvPolynomial σ F ⧸ I →ₐ[F] K :=
  Ideal.Quotient.liftₐ I (aeval (p : σ → K)) fun a ha ↦ mem_zeroLocus_iff.mp p.2 a ha

/-- `POLY.MvPolynomial.evalQuotient` evaluates representatives at the point. -/
@[simp]
theorem evalQuotient_mk {K : Type*} [Field K] [Algebra F K] (I : Ideal (MvPolynomial σ F))
    (p : zeroLocus K I) (f : MvPolynomial σ F) :
    evalQuotient I p (Ideal.Quotient.mk I f) = aeval (p : σ → K) f := by
  rw [evalQuotient, ← Ideal.Quotient.mkₐ_eq_mk F, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp]

/-- Evaluation identifies the zeros of `I` in `K^σ` with the `F`-algebra maps `F[x]/I → K`:
a map `φ` comes from the point `(φ(xᵢ))ᵢ`. -/
theorem bijective_evalQuotient (K : Type*) [Field K] [Algebra F K] (I : Ideal (MvPolynomial σ F)) :
    Function.Bijective (evalQuotient (K := K) I) := by
  refine ⟨fun p q h ↦ ?_, fun φ ↦ ?_⟩
  · ext i
    simpa only [evalQuotient_mk, aeval_X] using congr($h (Ideal.Quotient.mk I (X i)))
  · have hφ : φ.comp (Ideal.Quotient.mkₐ F I) = aeval fun i ↦ φ (Ideal.Quotient.mk I (X i)) := by
      ext i
      simp
    have hmem : (fun i ↦ φ (Ideal.Quotient.mk I (X i))) ∈ zeroLocus K I := fun p hp ↦ by
      rw [← hφ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp,
        map_zero]
    refine ⟨⟨_, hmem⟩, Ideal.Quotient.algHom_ext F ?_⟩
    ext i
    simp [evalQuotient_mk]

/-- Over an algebraically closed field `F`, a finite-dimensional reduced commutative `F`-algebra
`A` has exactly `dim_F A` algebra maps to `F`: it is the product of its residue fields, each a
copy of `F`. -/
theorem finrank_eq_natCard_algHom_of_isReduced [IsAlgClosed F] (A : Type*) [CommRing A]
    [Algebra F A] [Module.Finite F A] [IsReduced A] :
    Module.finrank F A = Nat.card (A →ₐ[F] F) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  have hres (m : MaximalSpectrum A) : Function.Bijective (algebraMap F (A ⧸ m.asIdeal)) := by
    have := m.isMaximal
    let := Ideal.Quotient.field m.asIdeal
    have : Algebra.IsIntegral F (A ⧸ m.asIdeal) := Algebra.IsIntegral.of_finite F _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine le_antisymm ?_ (card_algHom_le_finrank F A F)
  rw [((IsArtinianRing.equivPi A).restrictScalars F).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  let ψ (m : MaximalSpectrum A) : A →ₐ[F] F :=
    (AlgEquiv.ofBijective (Algebra.ofId F _) (hres m)).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ F m.asIdeal)
  have hψ (m : MaximalSpectrum A) (x : A) : ψ m x = 0 ↔ x ∈ m.asIdeal := by
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have hinj : Function.Injective ψ := fun m m' h ↦
    MaximalSpectrum.ext (Ideal.ext fun x ↦ by rw [← hψ, ← hψ, h])
  calc ∑ m : MaximalSpectrum A, Module.finrank F (A ⧸ m.asIdeal)
      = ∑ _m : MaximalSpectrum A, 1 := Finset.sum_congr rfl fun m _ ↦
        ((AlgEquiv.ofBijective (Algebra.ofId F _) (hres m)).toLinearEquiv.finrank_eq.symm.trans
          (Module.finrank_self F))
    _ = Nat.card (MaximalSpectrum A) := by simp
    _ ≤ Nat.card (A →ₐ[F] F) := Nat.card_le_card_of_injective ψ hinj

/-- The zeros of `I` in `K^σ` are as many as the `F`-algebra maps `F[x]/I → K`. -/
theorem encard_zeroLocus_eq_natCard_algHom (K : Type*) [Field K] [Algebra F K]
    (I : Ideal (MvPolynomial σ F)) :
    (zeroLocus K I).encard = ENat.card (MvPolynomial σ F ⧸ I →ₐ[F] K) :=
  ENat.card_congr (Equiv.ofBijective _ (bijective_evalQuotient K I))

/-- An ideal and its radical have the same zeros. -/
theorem zeroLocus_radical (K : Type*) [Field K] [Algebra F K] (I : Ideal (MvPolynomial σ F)) :
    zeroLocus K I.radical = zeroLocus K I := by
  refine (zeroLocus_anti_mono I.le_radical).antisymm fun x hx p ⟨n, hn⟩ ↦ ?_
  have h : aeval x p ^ n = 0 := by rw [← map_pow]; exact hx _ hn
  exact eq_zero_of_pow_eq_zero h

/-- The standard monomials of `I` are finite in number exactly when `F[x]/I` is
finite-dimensional, since their images form a basis of `F[x]/I` (TauCeti's
`MonomialOrder.IsGroebnerBasis.basisQuotient`). -/
theorem finite_standardMonomials_iff (m : _root_.MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :
    (m.standardMonomials I).Finite ↔ Module.Finite F (MvPolynomial σ F ⧸ I) := by
  let b := (m.isGroebnerBasis_self I).basisQuotient fun g _ hg ↦
    (m.leadingCoeff_ne_zero_iff.mpr hg).isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.to_subtype
    exact Module.Finite.of_basis b
  · exact Set.finite_coe_iff.mp (Module.Finite.finite_basis b)

/-- If every variable has a power in the ideal of leading terms of `I`, then `I` has finitely
many standard monomials. -/
theorem finite_standardMonomials_of_monomial_mem [Finite σ] (m : _root_.MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F))
    (h : ∀ i, ∃ k : ℕ, monomial (Finsupp.single i k) (1 : F) ∈ Ideal.span (m.leadingTerm '' I)) :
    (m.standardMonomials I).Finite := by
  classical
  choose k hk using h
  have := Fintype.ofFinite σ
  refine (Set.finite_Icc 0 (∑ i, Finsupp.single i (k i))).subset fun c hc ↦
    ⟨by simp, fun j ↦ ?_⟩
  obtain ⟨p, hp, hp0, hpc⟩ := _root_.MonomialOrder.exists_degree_le_of_mem_span_leadingTerm (hk j)
    (c := Finsupp.single j (k j)) (by simp)
  have hK : (∑ i, Finsupp.single i (k i)) j = k j := by simp [Finsupp.single_apply]
  rw [hK]
  by_contra! hcj
  refine (_root_.MonomialOrder.mem_standardMonomials_iff.mp hc) p hp hp0 (hpc.trans ?_)
  intro l
  rw [Finsupp.single_apply]
  split_ifs with hl
  · exact hl ▸ hcj.le
  · exact Nat.zero_le _

/-- If `I` has finitely many standard monomials, then every variable has a power in the ideal
of leading terms of `I`. -/
theorem monomial_mem_of_finite_standardMonomials (m : _root_.MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) (h : (m.standardMonomials I).Finite) (i : σ) :
    ∃ k : ℕ, monomial (Finsupp.single i k) (1 : F) ∈ Ideal.span (m.leadingTerm '' I) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Finsupp.single i k ∉ m.standardMonomials I := by
    by_contra! hall
    exact h.not_infinite (Set.infinite_of_injective_forall_mem (Finsupp.single_injective i) hall)
  simp only [_root_.MonomialOrder.mem_standardMonomials_iff, not_forall, not_not] at hk
  obtain ⟨p, hp, hp0, hpk⟩ := hk
  have hdeg : m.degree p = Finsupp.single i (m.degree p i) := by
    ext l
    rw [Finsupp.single_apply]
    split_ifs with hl
    · rw [hl]
    · have := hpk l
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hl] at this
      omega
  refine ⟨m.degree p i, ?_⟩
  rw [← hdeg]
  have : monomial (m.degree p) (1 : F) = C (m.leadingCoeff p)⁻¹ * m.leadingTerm p := by
    rw [_root_.MonomialOrder.leadingTerm, C_mul_monomial,
      inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.mpr hp0)]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, hp, rfl⟩)

/-- If `F[x]/I` is finite-dimensional, then for every `i` the ideal `I` contains a nonzero
polynomial in `xᵢ` alone. -/
theorem exists_aeval_X_mem_of_finite (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] (i : σ) :
    ∃ p : Polynomial F, p ≠ 0 ∧ Polynomial.aeval (X i) p ∈ I := by
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F)
    (Ideal.Quotient.mkₐ F I (X i))
  refine ⟨p, hp0, ?_⟩
  rwa [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hp

/-- If, for every one of finitely many variables `xᵢ`, the ideal `I` contains a nonzero
polynomial in `xᵢ` alone, then `F[x]/I` is finite-dimensional. -/
theorem finite_of_forall_exists_aeval_X_mem [Finite σ] (I : Ideal (MvPolynomial σ F))
    (h : ∀ i, ∃ p : Polynomial F, p ≠ 0 ∧ Polynomial.aeval (X i) p ∈ I) :
    Module.Finite F (MvPolynomial σ F ⧸ I) := by
  have hint : ∀ x ∈ Set.range fun i ↦ Ideal.Quotient.mkₐ F I (X i), IsIntegral F x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp0, hp⟩ := h i
    refine IsAlgebraic.isIntegral ⟨p, hp0, ?_⟩
    rwa [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
  have hadj : Algebra.adjoin F (Set.range fun i ↦ Ideal.Quotient.mkₐ F I (X i)) = ⊤ := by
    rw [Set.range_comp' (Ideal.Quotient.mkₐ F I) X, ← AlgHom.map_adjoin, adjoin_range_X,
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective F I
  refine ⟨?_⟩
  rw [← Algebra.top_toSubmodule, ← hadj]
  exact fg_adjoin_of_finite (Set.finite_range _) hint

/-- If `I` has only finitely many zeros in `Kⁿ` for an algebraically closed extension `K` of
`F`, then `F[x]/I` is finite-dimensional: each maximal ideal containing `I` is the ideal of a
zero (the Nullstellensatz), so `F[x]/I` is a Jacobson ring with finitely many maximal ideals,
hence of dimension `0`. -/
theorem finite_of_finite_zeroLocus [Finite σ] (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K]
    (I : Ideal (MvPolynomial σ F)) (h : (zeroLocus K I).Finite) :
    Module.Finite F (MvPolynomial σ F ⧸ I) := by
  rw [Module.finite_iff_krullDimLE_zero F]
  have hmax : {M : Ideal (MvPolynomial σ F ⧸ I) | M.IsMaximal}.Finite := by
    refine (h.image fun w ↦ (vanishingIdeal F {w}).map (Ideal.Quotient.mk I)).subset
      fun M hM ↦ ?_
    have hc : (M.comap (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (H := hM)
    obtain ⟨w, hw⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hc
    refine ⟨w, fun p hp ↦ ?_, ?_⟩
    · have : p ∈ M.comap (Ideal.Quotient.mk I) := by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
        exact M.zero_mem
      rw [hw] at this
      exact (mem_vanishingIdeal_singleton_iff _ _).mp this
    · simp only [← hw]
      exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective M
  have : IsJacobsonRing (MvPolynomial σ F ⧸ I) := isJacobsonRing_of_finiteType (A := F)
  have hjac : sInf {M : Ideal (MvPolynomial σ F ⧸ I) | M.IsMaximal} ≤
      nilradical (MvPolynomial σ F ⧸ I) := by
    rw [nilradical, ← IsJacobsonRing.out this (Ideal.radical_isRadical 0), Ideal.jacobson]
    exact sInf_le_sInf fun J hJ ↦ hJ.2
  have : DiscreteTopology (PrimeSpectrum (MvPolynomial σ F ⧸ I)) :=
    PrimeSpectrum.discreteTopology_iff_finite_isMaximal_and_sInf_le_nilradical.mpr
      ⟨hmax.to_subtype, hjac⟩
  exact (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp this).2

/-- **Counting zeros of a zero-dimensional ideal.** If `F[x]/I` is finite-dimensional, then for
every algebraically closed extension `K` of `F` the number of zeros of `I` in `Kⁿ` is at most
`dim_F F[x]/I`. Cox–Little–O'Shea, §5.3, Proposition 7, p. 253. -/
theorem encard_zeroLocus_le_finrank (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K]
    (I : Ideal (MvPolynomial σ F)) [Module.Finite F (MvPolynomial σ F ⧸ I)] :
    (zeroLocus K I).encard ≤ Module.finrank F (MvPolynomial σ F ⧸ I) := by
  rw [encard_zeroLocus_eq_natCard_algHom, ENat.card_eq_coe_natCard]
  exact_mod_cast card_algHom_le_finrank F (MvPolynomial σ F ⧸ I) K

variable [Finite σ]

/-- **The finiteness theorem.** For an ideal `I` of `F[xᵢ : i ∈ σ]` with finitely many
variables, a monomial order `m` and an algebraically closed extension `K` of `F`, the following
are equivalent: every `xᵢ` has a power in the ideal of leading terms of `I`; the standard
monomials of `I` are finite in number; `F[x]/I` is finite-dimensional; for every `i`, `I`
contains a nonzero polynomial in `xᵢ` alone; `I` has finitely many zeros in `Kⁿ`.
Cox–Little–O'Shea, §5.3, Theorem 6, p. 251; Becker–Weispfenning, Lemma 6.50, p. 272, and
Theorem 6.54, p. 274. -/
theorem tfae_finite_quotient (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K]
    (m : _root_.MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :
    [∀ i, ∃ k : ℕ, monomial (Finsupp.single i k) (1 : F) ∈ Ideal.span (m.leadingTerm '' I),
      (m.standardMonomials I).Finite,
      Module.Finite F (MvPolynomial σ F ⧸ I),
      ∀ i, ∃ p : Polynomial F, p ≠ 0 ∧ Polynomial.aeval (X i) p ∈ I,
      (zeroLocus K I).Finite].TFAE := by
  tfae_have 1 → 2 := finite_standardMonomials_of_monomial_mem m I
  tfae_have 2 → 1 := monomial_mem_of_finite_standardMonomials m I
  tfae_have 2 ↔ 3 := finite_standardMonomials_iff m I
  tfae_have 3 → 4 := fun _ ↦ exists_aeval_X_mem_of_finite I
  tfae_have 4 → 3 := finite_of_forall_exists_aeval_X_mem I
  tfae_have 3 → 5 := fun _ ↦ Set.finite_of_encard_le_coe (encard_zeroLocus_le_finrank K I)
  tfae_have 5 → 3 := finite_of_finite_zeroLocus K I
  tfae_finish

omit [Finite σ] in
/-- **Equality for radical ideals.** Over an algebraically closed field, if `F[x]/I` is
finite-dimensional, then `I` has exactly `dim_F F[x]/I` zeros in `Fⁿ` if and only if `I` is a
radical ideal. Cox–Little–O'Shea, §5.3, Proposition 7, p. 253, and Exercise 12, p. 257. -/
theorem encard_zeroLocus_eq_finrank_iff_isRadical [IsAlgClosed F] (I : Ideal (MvPolynomial σ F))
    [Module.Finite F (MvPolynomial σ F ⧸ I)] :
    (zeroLocus F I).encard = Module.finrank F (MvPolynomial σ F ⧸ I) ↔ I.IsRadical := by
  constructor
  · intro h
    let π := Ideal.Quotient.factorₐ F I.le_radical
    have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective I.le_radical
    have : Module.Finite F (MvPolynomial σ F ⧸ I.radical) :=
      Module.Finite.of_surjective π.toLinearMap hπ
    have hle : Module.finrank F (MvPolynomial σ F ⧸ I) ≤
        Module.finrank F (MvPolynomial σ F ⧸ I.radical) := by
      have := encard_zeroLocus_le_finrank F I.radical
      rw [zeroLocus_radical, h] at this
      exact_mod_cast this
    have hinj : Function.Injective π.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hle.antisymm (LinearMap.finrank_le_finrank_of_surjective (f := π.toLinearMap) hπ))).mpr hπ
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hinj
    simpa [π, Ideal.Quotient.eq_zero_iff_mem] using hx
  · intro h
    have : IsReduced (MvPolynomial σ F ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp h
    rw [encard_zeroLocus_eq_natCard_algHom, ENat.card_eq_coe_natCard,
      finrank_eq_natCard_algHom_of_isReduced]


end MvPolynomial

end POLY
