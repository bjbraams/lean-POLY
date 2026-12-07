/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Invariants.GradedFree
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graded algebras free over a homogeneous regular sequence

Let `B = ⨁ₙ ℬ n` be a connected `ℕ`-graded algebra over a field `K` with finite-dimensional pieces,
and let `θ₁, …, θₙ` be homogeneous elements of positive degree which are algebraically independent
and form a weakly regular sequence on `B`. Then homogeneous elements `ηⱼ` whose images form a
`K`-basis of `B ⧸ (θ) B` form a basis of `B` over the polynomial subalgebra `K[θ]`.

The spanning half is the graded Nakayama lemma. For independence, the Hilbert series of
`B ⧸ (θ) B` is `H_B(t) ∏ᵢ (1 - t ^ dᵢ)` (TauCeti's
`TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular`) and also `∑ⱼ t ^ eⱼ`, while
the Hilbert series of `K[θ]` is `∏ᵢ (1 - t ^ dᵢ)⁻¹`; so in each degree the surjection
`⨁ⱼ K[θ]_{n - eⱼ} → ℬ n`, `(aⱼ) ↦ ∑ⱼ aⱼ ηⱼ`, is between spaces of the same dimension.

## Main results

* `POLY.GradedAlgebra.span_eq_top_of_span_mk_eq_top`: the graded Nakayama lemma.
* `POLY.GradedAlgebra.finrank_quotientPiece_eq_card`: a homogeneous basis of a graded quotient
  has `dim` of the degree-`k` piece many members of degree `k`.
* `POLY.GradedAlgebra.linearIndependent_of_isWeaklyRegular`: homogeneous lifts of a basis of
  `B ⧸ (θ) B` are linearly independent over `K[θ]`.
-/

public section

open DirectSum Module TauCeti.GradedAlgebra

namespace POLY.GradedAlgebra

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B] (ℬ : ℕ → Submodule K B)
  [GradedAlgebra ℬ]

/-- **The graded Nakayama lemma.** Let `A ⊆ B` be a subalgebra and `T ⊆ A` a set of homogeneous
elements of positive degree. Homogeneous elements of `B` whose images span `B ⧸ T B` over `K`
span `B` over `A`. -/
theorem span_eq_top_of_span_mk_eq_top {A : Subalgebra K B} {T : Set B}
    (hT : ∀ t ∈ T, t ∈ A ∧ ∃ d, 0 < d ∧ t ∈ ℬ d) {J : Type*} {η : J → B} {e : J → ℕ}
    (hη : ∀ j, η j ∈ ℬ (e j))
    (hspan : Submodule.span K
      (Set.range (Ideal.Quotient.mkₐ K (Ideal.span T) ∘ η)) = ⊤) :
    Submodule.span A (Set.range η) = ⊤ := by
  classical
  set U := Submodule.span A (Set.range η)
  set π := GradedRing.proj ℬ
  have key : ∀ n, ∀ p ∈ ℬ n, p ∈ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
    -- The degree-`n` component of an element of `T B` is an `A`-combination of components of
    -- lower degree.
    have hI : ∀ q ∈ Ideal.span T, π n q ∈ U := by
      intro q hq
      obtain ⟨N, f, g, rfl⟩ := Submodule.mem_span_set'.1 hq
      rw [map_sum]
      refine U.sum_mem fun j _ ↦ ?_
      obtain ⟨hgA, m, hm, hgm⟩ := hT _ (g j).2
      rw [smul_eq_mul, GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_right_mem _ _ hgm]
      split_ifs with hmn
      · have h := U.smul_mem ⟨_, hgA⟩ (ih (n - m) (by omega) _ (SetLike.coe_mem
          (DirectSum.decompose ℬ (f j) (n - m))))
        rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at h
      · exact U.zero_mem
    intro p hp
    -- Modulo `T B`, `p` is a `K`-combination `q` of the `η j`.
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (hspan ▸ Submodule.mem_top (x := Ideal.Quotient.mkₐ K (Ideal.span T) p))
    set q := c.sum fun i a ↦ a • η i
    have hpq : p - q ∈ Ideal.span T := by
      rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, ← hc, map_finsuppSum]
      simp [map_smul]
    -- The degree-`n` component of `q` is a `K`-combination of the `η j` of degree `n`.
    have hq : π n q ∈ U := by
      rw [map_finsuppSum]
      refine Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦ ?_
      rw [GradedRing.proj_apply]
      by_cases hdn : e i = n
      · rw [DirectSum.decompose_of_mem_same _ (Submodule.smul_mem _ _ (hdn ▸ hη i))]
        exact Submodule.smul_of_tower_mem U _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ _ (hη i)) hdn]
        exact U.zero_mem
    have := U.add_mem (hI _ hpq) hq
    rwa [← map_add, sub_add_cancel, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same _ hp] at this
  refine eq_top_iff.2 fun p _ ↦ ?_
  rw [← DirectSum.sum_support_decompose ℬ p]
  exact U.sum_mem fun n _ ↦ key n _ (SetLike.coe_mem _)

/-- **Homogeneous bases of a graded quotient.** If homogeneous elements `η j ∈ ℬ (e j)` map to a
`K`-basis of `B ⧸ I` for a homogeneous ideal `I`, then the degree-`k` piece of `B ⧸ I` has
dimension the number of `j` with `e j = k`. -/
theorem finrank_quotientPiece_eq_card {I : Ideal B} (hI : I.IsHomogeneous ℬ) {J : Type*}
    [Fintype J] {η : J → B} {e : J → ℕ} (hη : ∀ j, η j ∈ ℬ (e j))
    (hli : LinearIndependent K (Ideal.Quotient.mkₐ K I ∘ η))
    (hspan : Submodule.span K (Set.range (Ideal.Quotient.mkₐ K I ∘ η)) = ⊤) (k : ℕ) :
    finrank K (quotientPiece ℬ I k) = Fintype.card {j // e j = k} := by
  classical
  let := gradedAlgebraQuotientPiece ℬ I hI
  have hmem (j : J) : Ideal.Quotient.mkₐ K I (η j) ∈ quotientPiece ℬ I (e j) :=
    mk_mem_quotientPiece ℬ I (hη j)
  -- The piece of degree `k` is spanned by the images of the `η j` of degree `k`.
  have hpiece : quotientPiece ℬ I k = Submodule.span K
      (Set.range fun j : {j // e j = k} ↦ Ideal.Quotient.mkₐ K I (η j)) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
        (hspan ▸ Submodule.mem_top (x := x))
      rw [← decompose_of_mem_same (quotientPiece ℬ I) hx, decompose_sum,
        DFinsupp.finsetSum_apply, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [decompose_smul, DFinsupp.smul_apply, Submodule.coe_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hj : e j = k
      · rw [Function.comp_apply, decompose_of_mem_same _ (hj ▸ hmem j)]
        exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · rw [Function.comp_apply, decompose_of_mem_ne _ (hmem j) hj]
        exact zero_mem _
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact hj ▸ hmem j
  rw [hpiece]
  exact finrank_span_eq_card (hli.comp _ Subtype.val_injective)

/-- An ideal generated by homogeneous elements of positive degree does not contain `1`. -/
theorem one_notMem_ofList [Nontrivial B] {l : List B} (hl : ∀ r ∈ l, ∃ d, 0 < d ∧ r ∈ ℬ d) :
    (1 : B) ∉ Ideal.ofList l := by
  intro h
  have hle : Ideal.ofList l ≤ (HomogeneousIdeal.irrelevant ℬ).toIdeal := by
    refine Ideal.span_le.2 fun x hx ↦ ?_
    obtain ⟨d, hd, hx⟩ := hl x hx
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ hd hx
  have h1 := (HomogeneousIdeal.mem_irrelevant_iff _ _).1 (hle h)
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ SetLike.GradedOne.one_mem] at h1
  exact one_ne_zero h1

/-- **Homogeneous lifts of a basis of a graded quotient.** If `I` is a homogeneous ideal with
finite-dimensional quotient and `1 ∉ I`, then there are homogeneous `η₀ = 1, η₁, …, η_s` whose
images form a `K`-basis of `B ⧸ I`. -/
theorem exists_homogeneous_lift_basis {I : Ideal B} [Module.Finite K (B ⧸ I)]
    (h1 : (1 : B) ∉ I) :
    ∃ (s : ℕ) (η : Fin (s + 1) → B) (e : Fin (s + 1) → ℕ), η 0 = 1 ∧ (∀ j, η j ∈ ℬ (e j)) ∧
      LinearIndependent K (Ideal.Quotient.mkₐ K I ∘ η) ∧
      Submodule.span K (Set.range (Ideal.Quotient.mkₐ K I ∘ η)) = ⊤ := by
  classical
  set mk := Ideal.Quotient.mkₐ K I
  set T : Set (B ⧸ I) := {y | ∃ k, ∃ p ∈ ℬ k, mk p = y}
  -- The images of homogeneous elements span the quotient.
  have hT : ⊤ ≤ Submodule.span K T := by
    rintro y -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
    rw [← DirectSum.sum_support_decompose ℬ p, map_sum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, _, SetLike.coe_mem _, rfl⟩
  have hq1 : mk 1 ≠ 0 := by
    rwa [Ne, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hs : LinearIndepOn K id {mk 1} := (linearIndepOn_singleton_iff K).2 hq1
  have hsT : {mk 1} ⊆ T := Set.singleton_subset_iff.2 ⟨0, 1, SetLike.GradedOne.one_mem, rfl⟩
  set b := hs.extend hsT
  let v := Basis.extendLe hs hsT hT
  have : Finite b := Module.Finite.finite_basis v
  have : Fintype b := Fintype.ofFinite b
  have hq1b : mk 1 ∈ b := hs.subset_extend hsT rfl
  -- Index the basis by `Fin (s + 1)`, with `mk 1` at `0`.
  have hcard : Fintype.card b = (Fintype.card b - 1) + 1 := by
    have : 0 < Fintype.card b := Fintype.card_pos_iff.2 ⟨⟨mk 1, hq1b⟩⟩
    omega
  let σ₀ : Fin (Fintype.card b - 1 + 1) ≃ b := (finCongr hcard.symm).trans (Fintype.equivFin b).symm
  let σ : Fin (Fintype.card b - 1 + 1) ≃ b := σ₀.trans (Equiv.swap (σ₀ 0) ⟨mk 1, hq1b⟩)
  have hσ0 : σ 0 = ⟨mk 1, hq1b⟩ := by simp [σ]
  -- Choose homogeneous lifts, taking `1` as the lift of `mk 1`.
  have hbT (y : b) : ∃ k, ∃ p ∈ ℬ k, mk p = y := hs.extend_subset hsT y.2
  choose k p hp hpy using hbT
  let η : Fin (Fintype.card b - 1 + 1) → B := fun j ↦ if j = 0 then 1 else p (σ j)
  let e : Fin (Fintype.card b - 1 + 1) → ℕ := fun j ↦ if j = 0 then 0 else k (σ j)
  have hmk : mk ∘ η = Subtype.val ∘ σ := by
    funext j
    by_cases hj : j = 0
    · simp [η, hj, hσ0]
    · simp [η, hj, hpy]
  refine ⟨_, η, e, by simp [η], fun j ↦ ?_, ?_, ?_⟩
  · by_cases hj : j = 0
    · simpa [η, e, hj] using SetLike.GradedOne.one_mem
    · simpa [η, e, hj] using hp (σ j)
  · rw [hmk]
    have := v.linearIndependent
    rw [Basis.coe_extendLe] at this
    exact this.comp σ σ.injective
  · rw [hmk, Set.range_comp, σ.range_eq_univ, Set.image_univ, Subtype.range_coe]
    have := v.span_eq
    rwa [Basis.coe_extendLe, Subtype.range_coe] at this

variable [∀ k, Module.Finite K (ℬ k)] {n : ℕ} {θ : Fin n → B} {d : Fin n → ℕ}

/-- The Hilbert series of the quotient by a homogeneous weakly regular sequence `θ`, of degrees
`d`, is `H_B(t) ∏ᵢ (1 - t ^ dᵢ)`. -/
theorem mk_finrank_quotientPiece_ofFn (hθ : ∀ i, θ i ∈ ℬ (d i))
    (hreg : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn θ)) :
    PowerSeries.mk (fun k ↦
      (finrank K (quotientPiece ℬ (Ideal.ofList (List.ofFn θ)) k) : ℤ)) =
      PowerSeries.mk (fun k ↦ (finrank K (ℬ k) : ℤ)) * ∏ i, (1 - PowerSeries.X ^ d i) := by
  have hfs : (List.ofFn fun i ↦ (θ i, d i)).map Prod.fst = List.ofFn θ := by
    rw [List.map_ofFn]
    rfl
  have h := mk_finrank_quotientPiece_of_isWeaklyRegular ℬ (S := ℤ) (List.ofFn fun i ↦ (θ i, d i))
    (by simpa [List.mem_ofFn] using hθ) (hfs ▸ hreg)
  rw [hfs, List.map_ofFn, List.prod_ofFn] at h
  exact h

/-- **Homogeneous lifts of a basis modulo a regular sequence form a basis.** Let `θ₁, …, θₙ` be
homogeneous elements of a connected graded algebra `B` which generate a polynomial subalgebra
`K[θ]` and form a weakly regular sequence on `B`. If homogeneous elements `ηⱼ` map to a `K`-basis
of `B ⧸ (θ) B`, then they form a basis of `B` over `K[θ]`. -/
theorem linearIndependent_of_isWeaklyRegular (hθ : ∀ i, θ i ∈ ℬ (d i))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K)
      fun i ↦ (⟨θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin K (Set.range θ))))
    (h0 : ∀ x ∈ ℬ 0, x ∈ (⊥ : Subalgebra K B))
    (hreg : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn θ)) {J : Type*} [Fintype J]
    {η : J → B} {e : J → ℕ} (hη : ∀ j, η j ∈ ℬ (e j))
    (hli : LinearIndependent K (Ideal.Quotient.mkₐ K (Ideal.ofList (List.ofFn θ)) ∘ η))
    (hspan : Submodule.span K
      (Set.range (Ideal.Quotient.mkₐ K (Ideal.ofList (List.ofFn θ)) ∘ η)) = ⊤) :
    LinearIndependent (Algebra.adjoin K (Set.range θ)) η ∧
      Submodule.span (Algebra.adjoin K (Set.range θ)) (Set.range η) = ⊤ := by
  classical
  set A := Algebra.adjoin K (Set.range θ)
  have hA := isHomogeneous_adjoin_range ℬ hθ
  let := Subalgebra.gradedAlgebra hA
  have hθA (i : Fin n) : (⟨θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : A) ∈ A.grading ℬ (d i) :=
    (Subalgebra.mem_grading_iff _ _).2 (hθ i)
  have h0' (x : A) (hx : x ∈ A.grading ℬ 0) : x ∈ (⊥ : Subalgebra K A) := by
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (h0 _ ((Subalgebra.mem_grading_iff _ _).1 hx))
    exact Algebra.mem_bot.2 ⟨r, Subtype.ext hr⟩
  have hd := TauCeti.GradedAlgebra.ne_zero_of_injective_aeval _ h0' hθA hbij.1
  -- The `η j` span `B` over `K[θ]` (graded Nakayama).
  have hsp : Submodule.span A (Set.range η) = ⊤ := by
    refine span_eq_top_of_span_mk_eq_top ℬ (fun t ht ↦ ?_) hη hspan
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
    exact ⟨Algebra.subset_adjoin ⟨i, rfl⟩, d i, Nat.pos_of_ne_zero (hd i), hθ i⟩
  refine ⟨?_, hsp⟩
  -- Comparing Hilbert series, `dim ℬ k = ∑ⱼ dim K[θ]_{k - e j}` for every `k`.
  have hHA := TauCeti.GradedAlgebra.mk_finrank_mul_prod_one_sub_X_pow (A.grading ℬ) ℤ hθA hbij hd
  have hI : (Ideal.ofList (List.ofFn θ)).IsHomogeneous ℬ := by
    refine Ideal.homogeneous_span _ _ fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨d i, hθ i⟩
  have hHQ : PowerSeries.mk (fun k ↦
      (finrank K (quotientPiece ℬ (Ideal.ofList (List.ofFn θ)) k) : ℤ)) =
        ∑ j, PowerSeries.X ^ e j := by
    ext k
    rw [PowerSeries.coeff_mk, finrank_quotientPiece_eq_card ℬ hI hη hli hspan, map_sum,
      Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp [PowerSeries.coeff_X_pow, eq_comm]
  have hser : PowerSeries.mk (fun k ↦ (finrank K (ℬ k) : ℤ)) =
      (∑ j, PowerSeries.X ^ e j) * PowerSeries.mk (fun k ↦ (finrank K (A.grading ℬ k) : ℤ)) := by
    rw [← hHQ, mk_finrank_quotientPiece_ofFn ℬ hθ hreg, mul_right_comm, mul_assoc, hHA, mul_one]
  have hdim (k : ℕ) : finrank K (ℬ k) = finrank K (∀ j, coeffPiece ℬ A e k j) := by
    rw [finrank_pi_coeffPiece]
    have h := congrArg (PowerSeries.coeff k) hser
    rw [PowerSeries.coeff_mk, Finset.sum_mul, map_sum] at h
    simp_rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk] at h
    exact_mod_cast h
  -- So the surjection `(aⱼ) ↦ ∑ⱼ aⱼ ηⱼ` onto `ℬ k` is injective.
  have hinj (k : ℕ) : Function.Injective (sumSMulMap ℬ A η e k) := by
    have hsurj : Function.Surjective ((sumSMulMap ℬ A η e k).codRestrict (ℬ k)
        fun a ↦ range_sumSMulMap ℬ hA hη hsp k ▸ LinearMap.mem_range_self _ a) := by
      rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := (range_sumSMulMap ℬ hA hη hsp k).symm ▸ hx
      exact ⟨a, Subtype.ext ha⟩
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim k).symm).2 hsurj
    exact fun a b hab ↦ this (Subtype.ext hab)
  -- A relation `∑ⱼ c j η j = 0` has all homogeneous components of all `c j` zero.
  refine Fintype.linearIndependent_iff.2 fun c hc j ↦ ?_
  have hcomp (m : ℕ) : decompose ℬ (c j : B) m = 0 := by
    have h := sumSMulMap_compVec ℬ hA hη c (m + e j)
    rw [hc, decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero, ← map_zero
      (sumSMulMap ℬ A η e (m + e j))] at h
    have := congrArg (fun a ↦ ((a j : A) : B)) (hinj _ h)
    rw [coe_compVec_of_le ℬ hA c (Nat.le_add_left _ _), Nat.add_sub_cancel] at this
    exact Subtype.ext (by simpa using this)
  have : (c j : B) = 0 := by
    rw [← DirectSum.sum_support_decompose ℬ (c j : B)]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [hcomp m, ZeroMemClass.coe_zero]
  exact Subtype.ext this

end POLY.GradedAlgebra
