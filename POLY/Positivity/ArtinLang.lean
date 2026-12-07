/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import POLY.Positivity.Basic

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Basic
import POLY.Positivity.SturmSpecialization
import POLY.RealRoots.RealClosed
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# The Artin–Lang homomorphism theorem

Let `R ⊆ L` be real closed fields. Every finitely generated `R`-subalgebra of `L` admits an
`R`-algebra homomorphism to `R`. Equivalently, for every point `x ∈ Lⁿ` there is a point
`a ∈ Rⁿ` at which every polynomial over `R` vanishing at `x` vanishes
(`POLY.exists_eval_eq_zero_of_aeval_eq_zero`).

The proof is Lang's algebraic one, which avoids the model theory of real closed fields. Its
steps are:

* the relative algebraic closure in `L` of any subfield is real closed
  (`POLY.isRealClosed_algebraicClosure`);
* for an element `t ∈ L` transcendental over `R`, finitely many polynomials over `R` have at
  some `c ∈ R` the same signs as at `t` (`POLY.exists_mul_pos_eval_aeval`, Lang's Lemma 3.5);
* if `f(t, Y)` has a root in `L`, then `f(c, Y)` has a root in `R` for some such `c`; this uses
  the specialization of Sturm sequences (`POLY.Polynomial.exists_card_roots_map_eq_signVariations`);
* the case of transcendence degree one, via a primitive element; and
* induction on the number of generators, replacing `R` by the real closed relative algebraic
  closure of `R(x₁)`.

The Sturm–Tarski theorem over an ordered real closed field is TauCeti's
`TauCeti.Sturm.sum_sign_univ`, and the intermediate value theorem for polynomials is TauCeti's
`Polynomial.exists_root_Ioo_of_mul_neg`.

## References

* S. Lang, *Algebra*, revised third edition, Chapter XI, §3, Theorem 3.1, Lemmas 3.4 and 3.5,
  pp. 457–460.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Theorem 4.1.2, p. 84.
-/

public section

open Polynomial IntermediateField

namespace POLY

universe u

section RealClosedSubfield

variable {L : Type*} [Field L] [IsRealClosed L]

/-- A ring that maps to a semireal ring is semireal. -/
theorem isSemireal_of_ringHom {A B : Type*} [CommRing A] [CommRing B] [IsSemireal B]
    (f : A →+* B) : IsSemireal A :=
  IsSemireal.of_not_isSumSq_neg_one fun h =>
    IsSemireal.not_isSumSq_neg_one B (by simpa using IsSumSq.map f h)

/-- An element of a real closed field `L` that is algebraic over a real closed field `R ⊆ L`
lies in `R`. -/
theorem mem_range_algebraMap_of_isAlgebraic {R : Type*} [Field R] [IsRealClosed R]
    [Algebra R L] {x : L} (hx : IsAlgebraic R x) : x ∈ (algebraMap R L).range := by
  have := isSemireal_of_ringHom (algebraMap R⟮x⟯ L)
  have : Algebra.IsAlgebraic R R⟮x⟯ := isAlgebraic_adjoin_simple hx.isIntegral
  obtain ⟨r, hr⟩ := IsRealClosed.surjective_algebraMap_of_isSemireal R⟮x⟯ this
    ⟨x, mem_adjoin_simple_self R x⟩
  exact ⟨r, congrArg Subtype.val hr⟩

/-- **The relative algebraic closure of a subfield of a real closed field is real closed**
(Lang, *Algebra*, Chapter XI, Lemma 3.4, p. 458). -/
theorem isRealClosed_algebraicClosure (F : Type*) [Field F] [Algebra F L] :
    IsRealClosed (algebraicClosure F L) := by
  set E := algebraicClosure F L
  have := isSemireal_of_ringHom (algebraMap E L)
  -- an element of `L` integral over `E` lies in `E`
  have hmem {y : L} (hy : IsIntegral E y) : y ∈ E := isIntegral_trans (R := F) y hy
  refine ⟨fun x => ?_, fun {f} hf => ?_⟩
  · rcases IsRealClosed.isSquare_or_isSquare_neg (x : L) with ⟨y, hy⟩ | ⟨y, hy⟩
    · have hi : IsIntegral E y := ⟨X ^ 2 - C x, monic_X_pow_sub_C _ two_ne_zero, by
        simp [sq, ← hy]⟩
      exact .inl ⟨⟨y, hmem hi⟩, Subtype.ext hy⟩
    · have hi : IsIntegral E y := ⟨X ^ 2 + C x, (monic_X_pow _).add_of_left
        (degree_C_le.trans_lt (by simp)), by simp [sq, ← hy]⟩
      exact .inr ⟨⟨y, hmem hi⟩, Subtype.ext (by simpa using hy)⟩
  · have hdeg : (f.map (algebraMap E L)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (algebraMap E L).injective f
    obtain ⟨y, hy⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := f.map (algebraMap E L))
      (by rwa [hdeg])
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    have hi : IsIntegral E y :=
      (IsAlgebraic.isIntegral ⟨f, hf0, by rwa [aeval_def, eval₂_eq_eval_map]⟩)
    refine ⟨⟨y, hmem hi⟩, ?_⟩
    apply (algebraMap E L).injective
    rw [map_zero, ← hy.eq_zero, eval_map, ← eval₂_at_apply]
    rfl

end RealClosedSubfield

section Specialization

/-- Between two finite sets `A < B` of an ordered field there is a separating element. -/
private theorem exists_between_finset {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (A B : Finset R) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ c : R, (∀ a ∈ A, a < c) ∧ ∀ b ∈ B, c < b := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨B.min' hB - 1, by simp, fun b hb => (sub_one_lt _).trans_le (B.min'_le b hb)⟩
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨A.max' hA + 1, fun a ha => (A.le_max' a ha).trans_lt (lt_add_one _), by simp⟩
    · have hab := h _ (A.max'_mem hA) _ (B.min'_mem hB)
      refine ⟨(A.max' hA + B.min' hB) / 2, fun a ha => ?_, fun b hb => ?_⟩
      · have := A.le_max' a ha
        linarith
      · have := B.min'_le b hb
        linarith

variable {R L : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L] [Algebra R L]

/-- **Sign-preserving specialization** (Lang, *Algebra*, Chapter XI, Lemma 3.5, p. 460). Let
`R ⊆ L` be real closed fields and `t ∈ L` transcendental over `R`. For finitely many nonzero
polynomials `gᵢ ∈ R[x]` there is `c ∈ R` such that `gᵢ(c)` and `gᵢ(t)` are nonzero with the same
sign for every `i`: choose `c` in the same cut of the roots of the `gᵢ` as `t`. -/
theorem exists_mul_pos_eval_aeval {t : L} (ht : Transcendental R t) (gs : List R[X])
    (hgs : ∀ g ∈ gs, g ≠ 0) : ∃ c : R, ∀ g ∈ gs, 0 < algebraMap R L (g.eval c) * aeval t g := by
  classical
  set ι := algebraMap R L
  have hι : StrictMono ι := RingHom.strictMono_of_isRealClosed ι
  set Z : Finset R := gs.toFinset.biUnion fun g => g.roots.toFinset
  have hZt (z : R) : ι z ≠ t := fun h => ht (h ▸ isAlgebraic_algebraMap z)
  obtain ⟨c, hcA, hcB⟩ := exists_between_finset (Z.filter fun z => ι z < t)
    (Z.filter fun z => t < ι z) fun a ha b hb =>
      hι.lt_iff_lt.1 ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2)
  -- `c` lies in the same cut of `Z` as `t`
  have hcut (z : R) (hz : z ∈ Z) : (z < c ↔ ι z < t) ∧ (c < z ↔ t < ι z) := by
    rcases (hZt z).lt_or_gt with h | h
    · have := hcA z (Finset.mem_filter.2 ⟨hz, h⟩)
      exact ⟨iff_of_true this h, iff_of_false this.not_gt h.not_gt⟩
    · have := hcB z (Finset.mem_filter.2 ⟨hz, h⟩)
      exact ⟨iff_of_false this.not_gt h.not_gt, iff_of_true this h⟩
  refine ⟨c, fun g hg => ?_⟩
  have hg0 := hgs g hg
  have hmemZ {z : R} (hz : g.eval z = 0) : z ∈ Z :=
    Finset.mem_biUnion.2 ⟨g, List.mem_toFinset.2 hg, by simpa [mem_roots hg0] using hz⟩
  have hc0 : g.eval c ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := hcut c (hmemZ h)
    simp only [lt_irrefl, false_iff, not_lt] at h1 h2
    exact hZt c (le_antisymm h2 h1)
  have ht0 : aeval t g ≠ 0 := fun h => ht ⟨g, hg0, h⟩
  have hG (x : R) : (g.map ι).eval (ι x) = ι (g.eval x) := by rw [eval_map, eval₂_at_apply]
  have hGt : (g.map ι).eval t = aeval t g := by rw [eval_map, aeval_def]
  by_contra hneg
  have hlt : ι (g.eval c) * aeval t g < 0 :=
    (not_lt.1 hneg).lt_of_ne (mul_ne_zero (by simpa using hc0) ht0)
  -- a root of `g` strictly between `c` and `t`
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Ioo (min (ι c) t) (max (ι c) t), (g.map ι).eval r = 0 := by
    rcases (hZt c).lt_or_gt with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact exists_root_Ioo_of_mul_neg _ h (by rwa [hG, hGt])
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact exists_root_Ioo_of_mul_neg _ h (by rwa [hG, hGt, mul_comm])
  obtain ⟨z, rfl⟩ := mem_range_algebraMap_of_isAlgebraic (R := R) (L := L) (x := r)
    ⟨g, hg0, by rwa [aeval_def, eval₂_eq_eval_map]⟩
  have hz := hmemZ (ι.injective (by rw [← hG, hr0, map_zero]))
  rcases (hZt c).lt_or_gt with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hr
    exact (hι.lt_iff_lt.1 hr.1).not_gt ((hcut z hz).1.2 hr.2)
  · rw [min_eq_right h.le, max_eq_left h.le] at hr
    exact (hι.lt_iff_lt.1 hr.2).not_gt ((hcut z hz).2.2 hr.1)

omit [IsRealClosed L] in
/-- Signs agree across `R ⊆ L` when the product is positive. -/
private theorem sign_eq_of_mul_pos {x : R} {y : L} (h : 0 < algebraMap R L x * y) :
    SignType.sign x = SignType.sign y := by
  have hι : StrictMono (algebraMap R L) := RingHom.strictMono_of_isRealClosed _
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_pos h2, sign_pos (hι.lt_iff_lt.1 (by simpa using h1))]
  · rw [sign_neg h2, sign_neg (hι.lt_iff_lt.1 (by simpa using h1))]

variable {L : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]

/-- **Real points of a curve over a real closed field.** Let `R ⊆ L` be real closed fields,
`t ∈ L` transcendental over `R`, and `F ∈ R[x][y]` such that `F(t, y)` has a root in `L`. Then
for finitely many nonzero `hᵢ ∈ R[x]` there is `c ∈ R` with `hᵢ(c) ≠ 0` for all `i` such that
`F(c, y)` has a root in `R`. The number of roots of `F(c, y)` in `R` is given by a specialized
Sturm sequence, and it equals the number of roots of `F(t, y)` in `L` for `c` preserving the
signs of finitely many polynomials (Lang, *Algebra*, Chapter XI, §3, pp. 459–460). -/
theorem exists_eval_map_evalRingHom_eq_zero {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Algebra R L] {t : L} (ht : Transcendental R t)
    (F : R[X][X]) {w : L} (hw : (F.map (aeval t).toRingHom).eval w = 0) (H : List R[X])
    (hH : ∀ h ∈ H, h ≠ 0) :
    ∃ c : R, (∀ h ∈ H, h.eval c ≠ 0) ∧ ∃ v : R, (F.map (evalRingHom c)).eval v = 0 := by
  classical
  have hinj : Function.Injective (aeval t : R[X] →ₐ[R] L) := transcendental_iff_injective.1 ht
  by_cases hF : F = 0
  · obtain ⟨c, hc⟩ := exists_mul_pos_eval_aeval ht H hH
    refine ⟨c, fun h hh => fun h0 => ?_, 0, by simp [hF]⟩
    simpa [h0] using hc h hh
  obtain ⟨Ps, G, hG0, hlc', hcount⟩ :=
    POLY.Polynomial.exists_card_roots_map_eq_signVariations.{u, u} F hF
  obtain ⟨c, hc⟩ := exists_mul_pos_eval_aeval ht (G ++ H) fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    exacts [hG0 g hg, hH g hg]
  have hcG (g) (hg : g ∈ G) := hc g (List.mem_append_left _ hg)
  set ψ₁ : R[X] →+* L := (aeval t).toRingHom
  set ψ₂ : R[X] →+* R := evalRingHom c
  have hψ₁ (g) (hg : g ∈ G) : ψ₁ g ≠ 0 := fun h0 => by
    have := hcG g hg
    rw [show aeval t g = ψ₁ g from rfl, h0, mul_zero] at this
    exact lt_irrefl _ this
  have hψ₂ (g) (hg : g ∈ G) : ψ₂ g ≠ 0 := fun h0 => by
    have := hcG g hg
    rw [show eval c g = ψ₂ g from rfl, h0, map_zero, zero_mul] at this
    exact lt_irrefl _ this
  have hsign (g) (hg : g ∈ G) : SignType.sign (ψ₂ g) = SignType.sign (ψ₁ g) :=
    sign_eq_of_mul_pos (hcG g hg)
  refine ⟨c, fun h hh h0 => by simpa [h0] using hc h (List.mem_append_right _ hh), ?_⟩
  have h₁ := hcount L ψ₁ hψ₁
  have h₂ := hcount R ψ₂ hψ₂
  have hV (f : R[X][X] → R) (f' : R[X][X] → L)
      (hf : ∀ P ∈ Ps, SignType.sign (f P) = SignType.sign (f' P)) :
      List.signVariations (Ps.map f) = List.signVariations (Ps.map f') :=
    List.signVariations_congr (by rw [List.map_map, List.map_map]; exact List.map_congr_left hf)
  rw [hV _ (fun P => ψ₁ P.leadingCoeff * (-1) ^ P.natDegree) fun P hP => by
      simp [sign_mul, sign_pow, hsign _ (hlc' P hP)],
    hV _ (fun P => ψ₁ P.leadingCoeff) fun P hP => hsign _ (hlc' P hP), ← h₁] at h₂
  have hF₁ : F.map ψ₁ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hF
  have hw' : w ∈ (F.map ψ₁).roots.toFinset := by simp [mem_roots hF₁, hw]
  obtain ⟨v, hv⟩ : (F.map ψ₂).roots.toFinset.Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_pos.2 ⟨w, hw'⟩
    omega
  exact ⟨v, (mem_roots'.1 (Multiset.mem_toFinset.1 hv)).2⟩

end Specialization

section Kernel

/-- **Kernel transfer through a localization.** Let `Ω : S → L` and `Θ : S → R` be ring
homomorphisms over `R` with `ker Ω ⊆ ker Θ`, and let `yᵢ = Ω(Aᵢ) / Ω(B)` with `Ω(B), Θ(B) ≠ 0`.
Then every polynomial over `R` vanishing at `y` vanishes at `bᵢ = Θ(Aᵢ) / Θ(B)`. -/
theorem exists_eval_eq_zero_of_ker_le {R L S : Type*} [Field R] [Field L] [Algebra R L]
    [CommRing S] {m : ℕ} (κ : R →+* S) (Ω : S →+* L) (Θ : S →+* R)
    (hΩ : Ω.comp κ = algebraMap R L) (hΘ : Θ.comp κ = RingHom.id R)
    (hker : ∀ s, Ω s = 0 → Θ s = 0) {B : S} (hB : Ω B ≠ 0) (hB' : Θ B ≠ 0) (A : Fin m → S)
    (y : Fin m → L) (hA : ∀ i, y i * Ω B = Ω (A i)) :
    ∃ b : Fin m → R, ∀ P : MvPolynomial (Fin m) R,
      MvPolynomial.aeval y P = 0 → MvPolynomial.eval b P = 0 := by
  classical
  set M := Submonoid.powers B
  have hΩu (z : M) : IsUnit (Ω z) := by
    obtain ⟨_, k, rfl⟩ := z
    simpa using (Ne.isUnit hB).pow k
  have hΘu (z : M) : IsUnit (Θ z) := by
    obtain ⟨_, k, rfl⟩ := z
    simpa using (Ne.isUnit hB').pow k
  set Ωl : Localization M →+* L := IsLocalization.lift hΩu
  set Θl : Localization M →+* R := IsLocalization.lift hΘu
  set Λ : MvPolynomial (Fin m) R →+* Localization M := MvPolynomial.eval₂Hom
    ((algebraMap S (Localization M)).comp κ)
    fun i => IsLocalization.mk' (Localization M) (A i) ⟨B, Submonoid.mem_powers B⟩
  refine ⟨fun i => Θl (Λ (MvPolynomial.X i)), fun P hP => ?_⟩
  have h₁ : Ωl.comp Λ = (MvPolynomial.aeval y : MvPolynomial (Fin m) R →ₐ[R] L).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, Λ, MvPolynomial.eval₂Hom_C, Ωl,
        IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [← RingHom.comp_apply Ω κ, hΩ]
    · simp only [RingHom.coe_comp, Function.comp_apply, Λ, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Ωl]
      rw [IsLocalization.lift_mk'_spec, mul_comm, hA]
  have h₂ : Θl.comp Λ = (MvPolynomial.eval fun i => Θl (Λ (MvPolynomial.X i))) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => by simp
    simp only [RingHom.coe_comp, Function.comp_apply, Λ, MvPolynomial.eval₂Hom_C, Θl,
      IsLocalization.lift_eq, MvPolynomial.eval_C]
    rw [← RingHom.comp_apply Θ κ, hΘ, RingHom.id_apply]
  have hP' : Ωl (Λ P) = 0 := by rw [← RingHom.comp_apply, h₁]; exact hP
  obtain ⟨⟨Q, z⟩, hQ⟩ := IsLocalization.mk'_surjective M (Λ P)
  simp only at hQ
  rw [← hQ, IsLocalization.lift_mk'_spec, mul_zero] at hP'
  rw [show (MvPolynomial.eval fun i => Θl (Λ (MvPolynomial.X i))) P = (Θl.comp Λ) P by rw [h₂],
    RingHom.comp_apply, ← hQ, IsLocalization.lift_mk'_spec, mul_zero]
  exact hker Q hP'

end Kernel

section TranscendenceDegreeOne

/-- Every element of `R(t)[γ] ⊆ L`, for `t` transcendental over `R`, is of the form
`A(t, γ) / B(t)` with `A ∈ R[x][y]` and `B ∈ R[x]` nonzero. -/
theorem exists_mul_aeval_eq_eval₂ {R L : Type*} [Field R] [Field L] [Algebra R L] {t : L}
    (ht : Transcendental R t) (γ : L) {y : L} (hy : y ∈ Algebra.adjoin R⟮t⟯ {γ}) :
    ∃ (A : R[X][X]) (B : R[X]), B ≠ 0 ∧ y * aeval t B = A.eval₂ (aeval t).toRingHom γ := by
  set Ω : R[X][X] →+* L := eval₂RingHom (aeval t).toRingHom γ
  have hΩC (B : R[X]) : Ω (C B) = aeval t B := eval₂_C _ _
  have hne {B : R[X]} (hB : B ≠ 0) : aeval t B ≠ 0 := fun h => ht ⟨B, hB, h⟩
  let S : Subalgebra R⟮t⟯ L :=
    { carrier := {y | ∃ (A : R[X][X]) (B : R[X]), B ≠ 0 ∧ y * aeval t B = Ω A}
      mul_mem' := by
        rintro y₁ y₂ ⟨A₁, B₁, hB₁, h₁⟩ ⟨A₂, B₂, hB₂, h₂⟩
        exact ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, by
          rw [map_mul, map_mul, ← h₁, ← h₂]; ring⟩
      add_mem' := by
        rintro y₁ y₂ ⟨A₁, B₁, hB₁, h₁⟩ ⟨A₂, B₂, hB₂, h₂⟩
        exact ⟨A₁ * C B₂ + A₂ * C B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, by
          simp only [map_add, map_mul, hΩC]
          rw [← h₁, ← h₂]; ring⟩
      algebraMap_mem' := by
        intro k
        obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := R) (α := t) (k : L)).1 k.2
        by_cases hs : aeval t s = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [hrs, hs]
        · refine ⟨C r, s, fun h => hs (by simp [h]), ?_⟩
          rw [hΩC, IntermediateField.algebraMap_apply, hrs, div_mul_cancel₀ _ hs] }
  have hγ : γ ∈ S := ⟨X, 1, one_ne_zero, by simp [Ω]⟩
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hγ) hy

/-- **Primitive element.** Finitely many elements of `L` integral over a field `K` of
characteristic zero lie in `K[γ]` for a single `γ ∈ L`. -/
theorem exists_mem_adjoin_singleton {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] {m : ℕ} (y : Fin m → L) (hy : ∀ i, IsIntegral K (y i)) :
    ∃ γ : L, ∀ i, y i ∈ Algebra.adjoin K {γ} := by
  set M := IntermediateField.adjoin K (Set.range y)
  have : FiniteDimensional K M := finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hy i)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K M
  refine ⟨α, fun i => ?_⟩
  have hi : (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : M) ∈ K⟮α⟯ := hα ▸ mem_top
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsAlgebraic.of_finite K α)] at hi
  have : y i ∈ (Algebra.adjoin K {α}).map M.val := Subalgebra.mem_map.2 ⟨_, hi, rfl⟩
  rwa [AlgHom.map_adjoin, Set.image_singleton] at this

variable {L : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]

/-- **The Artin–Lang theorem in transcendence degree at most one.** Let `R ⊆ L` be real closed
fields and `t ∈ L`. For finitely many elements `yᵢ ∈ L` algebraic over `R(t)` there is a point
`b ∈ Rᵐ` at which every polynomial over `R` vanishing at `y` vanishes. For `t` transcendental,
`R(t, y) = R(t, γ)` for a primitive element `γ`, the equations of `(t, γ)` have a real point
`(c, v)` with `c` avoiding the denominators of the `yᵢ`, and `b` is read off from `(c, v)`
(Lang, *Algebra*, Chapter XI, §3, pp. 459–460). -/
theorem exists_eval_eq_zero_of_mem_algebraicClosure {R : Type u} [Field R] [IsRealClosed R]
    [Algebra R L] (t : L) {m : ℕ} (y : Fin m → L)
    (hy : ∀ i, y i ∈ algebraicClosure R⟮t⟯ L) :
    ∃ b : Fin m → R, ∀ P : MvPolynomial (Fin m) R,
      MvPolynomial.aeval y P = 0 → MvPolynomial.eval b P = 0 := by
  classical
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  by_cases ht : Transcendental R t
  swap
  · -- `t` is algebraic over `R`, so every `yᵢ` lies in `R`
    have hti : IsIntegral R t := (not_not.1 ht).isIntegral
    have : Algebra.IsAlgebraic R R⟮t⟯ := isAlgebraic_adjoin_simple hti
    have hb (i) : ∃ b : R, algebraMap R L b = y i :=
      mem_range_algebraMap_of_isAlgebraic
        (isIntegral_trans (R := R) (A := R⟮t⟯) (y i) (hy i)).isAlgebraic
    choose b hb using hb
    refine ⟨b, fun P hP => (algebraMap R L).injective ?_⟩
    rw [map_zero, ← hP, MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left, RingHom.comp_id, show (algebraMap R L) ∘ b = y from funext hb]
  have hne {B : R[X]} (hB : B ≠ 0) : aeval t B ≠ 0 := fun h => ht ⟨B, hB, h⟩
  -- a primitive element and the denominators
  obtain ⟨γ, hγ⟩ := exists_mem_adjoin_singleton (K := R⟮t⟯) y fun i => hy i
  choose A B hB hAB using fun i => exists_mul_aeval_eq_eval₂ ht γ (hγ i)
  set Ω : R[X][X] →+* L := eval₂RingHom (aeval t).toRingHom γ
  set B₀ : R[X] := ∏ i, B i
  have hB₀ : B₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hB i
  have hA₀ (i : Fin m) : y i * Ω (C B₀) = Ω (A i * C (∏ j ∈ Finset.univ.erase i, B j)) := by
    have h := hAB i
    simp only [Ω, coe_eval₂RingHom, eval₂_C, eval₂_mul] at h ⊢
    rw [← h, show B₀ = B i * ∏ j ∈ Finset.univ.erase i, B j from
      (Finset.mul_prod_erase _ B (Finset.mem_univ i)).symm]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  -- the equations of `(t, γ)` and a real point of them
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (RingHom.ker Ω)
  set F : R[X][X] := ∑ Q ∈ T, Q ^ 2
  have hT' (Q) (hQ : Q ∈ T) : Ω Q = 0 :=
    RingHom.mem_ker.1 (hT ▸ Submodule.subset_span hQ)
  have hF : (F.map (aeval t).toRingHom).eval γ = 0 := by
    rw [eval_map, ← coe_eval₂RingHom, map_sum]
    exact Finset.sum_eq_zero fun Q hQ => by rw [map_pow, hT' Q hQ, zero_pow two_ne_zero]
  obtain ⟨c, hc, v, hv⟩ := exists_eval_map_evalRingHom_eq_zero ht F hF [B₀]
    (by simpa using hB₀)
  set Θ : R[X][X] →+* R := eval₂RingHom (evalRingHom c) v
  have hΘF : Θ F = 0 := by rwa [eval_map, ← coe_eval₂RingHom] at hv
  have hΘT (Q) (hQ : Q ∈ T) : Θ Q = 0 := by
    rw [map_sum] at hΘF
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (f := fun Q => Θ (Q ^ 2)) (s := T)
      fun Q _ => by simp only [map_pow]; exact sq_nonneg _).1 hΘF Q hQ
    rw [map_pow] at h0
    exact (pow_eq_zero_iff two_ne_zero).1 h0
  have hker (Q : R[X][X]) (hQ : Ω Q = 0) : Θ Q = 0 := by
    have hle : RingHom.ker Ω ≤ RingHom.ker Θ := by
      rw [← hT]
      exact Submodule.span_le.2 fun Q hQ => RingHom.mem_ker.2 (hΘT Q hQ)
    exact hle hQ
  refine exists_eval_eq_zero_of_ker_le (C.comp C) Ω Θ ?_ ?_ hker (B := C B₀) ?_ ?_ _ y hA₀
  · ext r
    simp [Ω]
  · ext r
    simp [Θ]
  · simpa [Ω] using hne hB₀
  · simpa [Θ] using hc B₀ (by simp)

end TranscendenceDegreeOne

section Induction

variable {L : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]

/-- **The Artin–Lang homomorphism theorem, point form.** Let `R ⊆ L` be real closed fields. For
every `x ∈ Lⁿ` there is `a ∈ Rⁿ` such that every polynomial over `R` vanishing at `x` vanishes
at `a`; equivalently, the `R`-algebra `R[x₁, …, xₙ] ⊆ L` admits an `R`-algebra homomorphism to
`R`. The proof is by induction on `n`: over the real closed relative algebraic closure `R₁` of
`R(x₁)` in `L`, the induction hypothesis moves `x₂, …, xₙ` into `R₁`, and the case of
transcendence degree one moves the resulting point into `R` (Lang, *Algebra*, Chapter XI, §3,
Theorem 3.1, pp. 457–460; Bochnak–Coste–Roy, Theorem 4.1.2, p. 84). -/
theorem exists_eval_eq_zero_of_aeval_eq_zero (n : ℕ) (R : Type u) [Field R] [IsRealClosed R]
    [Algebra R L] (x : Fin n → L) :
    ∃ a : Fin n → R, ∀ P : MvPolynomial (Fin n) R,
      MvPolynomial.aeval x P = 0 → MvPolynomial.eval a P = 0 := by
  induction n generalizing R with
  | zero =>
    refine ⟨Fin.elim0, fun P hP => (algebraMap R L).injective ?_⟩
    rw [map_zero, ← hP, MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left, RingHom.comp_id]
    exact congrArg (fun z => MvPolynomial.eval₂ (algebraMap R L) z P) (funext fun i => i.elim0)
  | succ n ih =>
    set t := x 0
    set R₁ := algebraicClosure R⟮t⟯ L
    have := isRealClosed_algebraicClosure (L := L) R⟮t⟯
    have ht₁ : t ∈ R₁ := isIntegral_algebraMap (R := R⟮t⟯) (x := ⟨t, mem_adjoin_simple_self R t⟩)
    obtain ⟨a', ha'⟩ := ih R₁ fun i => x i.succ
    -- substitute `x₁ = t ∈ R₁`
    set σ : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R₁ := MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (algebraMap R R₁)) (Fin.cons (MvPolynomial.C ⟨t, ht₁⟩) MvPolynomial.X)
    have h₁ : (MvPolynomial.aeval fun i => x i.succ :
        MvPolynomial (Fin n) R₁ →ₐ[R₁] L).toRingHom.comp σ =
          (MvPolynomial.aeval x : MvPolynomial (Fin (n + 1)) R →ₐ[R] L).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [σ]
        rfl
      · cases i using Fin.cases <;> simp [σ, t]
    set y : Fin (n + 1) → L := Fin.cons t fun i => (a' i : L)
    have h₂ : (algebraMap R₁ L).comp ((MvPolynomial.eval a').comp σ) =
        (MvPolynomial.aeval y : MvPolynomial (Fin (n + 1)) R →ₐ[R] L).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [σ]
        rfl
      · cases i using Fin.cases <;> simp [σ, y]
    obtain ⟨b, hb⟩ := exists_eval_eq_zero_of_mem_algebraicClosure (R := R) t y fun i => by
      cases i using Fin.cases
      · exact ht₁
      · exact (a' _).2
    refine ⟨b, fun P hP => hb P ?_⟩
    have hσ : MvPolynomial.eval a' (σ P) = 0 := ha' _ (by
      have := RingHom.congr_fun h₁ P
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [this]
      exact hP)
    have := RingHom.congr_fun h₂ P
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [← this, hσ, map_zero]

end Induction

end POLY
