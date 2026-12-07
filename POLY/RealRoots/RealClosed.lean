/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.Polynomial.Roots

import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.IVT
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Isaacs
import TauCeti.Algebra.Polynomial.Sturm.Infinity
import TauCeti.Algebra.Polynomial.Sturm.Sequence
import TauCeti.FieldTheory.RealClosure.Hom

/-!
# Characterizations of real closed fields and uniqueness of the real closure

Mathlib's class `IsRealClosed R` is the real closedness of a field without a chosen order. Over
an ordered real closed field TauCeti proves the intermediate value property for polynomials
(`Polynomial.exists_root_Ioo_of_mul_neg`) and the existence of a real closure of every ordered
field (`TauCeti.RealClosure.exists_realClosure`). This file states the converse of the
intermediate value theorem, the characterization of real closed fields as the maximal real
(semireal) fields, and the uniqueness of the real closure (synopsis item 7.1).

## Main definitions

* `POLY.HasPolynomialIntermediateValue R`: the intermediate value property for polynomials
  over an ordered field.
* `POLY.IsRealClosure K R`: `R` is a real closure of the ordered field `K`, that is, a real
  closed algebraic extension whose unique ordering extends that of `K`.

## Main results

* `POLY.isRealClosed_iff_hasPolynomialIntermediateValue`: an ordered field is real closed if
  and only if it has the intermediate value property for polynomials.
* `POLY.isRealClosed_iff_isSemireal_and_maximal`: a field is real closed if and only if `-1`
  is not a sum of squares in it and in none of its proper algebraic extensions.
* `POLY.IsRealClosure.exists`: every ordered field has a real closure.
* `POLY.IsRealClosure.nonempty_algEquiv`, `POLY.IsRealClosure.subsingleton_algHom`: two real
  closures of `K` are isomorphic over `K`, by a unique isomorphism.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, §2.1, p. 34
  (Theorem 2.11).
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Definition 1.2.1 and
  Theorem 1.2.2, p. 9, and Theorem 1.3.2, p. 15.
* A. Prestel, C. N. Delzell, *Positive Polynomials*, Theorem 1.2.10, pp. 14–15.
-/

public section

open Polynomial TauCeti.Sturm

namespace POLY

universe u

section IntermediateValue

variable (R : Type*) [Field R] [LinearOrder R]

/-- An ordered field `R` has the *intermediate value property for polynomials* if every
polynomial `f ∈ R[x]` with `f(a) f(b) < 0` for some `a < b` has a root in the open interval
`(a, b)`. -/
def HasPolynomialIntermediateValue : Prop :=
  ∀ (f : R[X]) {a b : R}, a < b → f.eval a * f.eval b < 0 → ∃ c ∈ Set.Ioo a b, f.IsRoot c

variable {R}

theorem hasPolynomialIntermediateValue_def :
    HasPolynomialIntermediateValue R ↔
      ∀ (f : R[X]) {a b : R}, a < b → f.eval a * f.eval b < 0 →
        ∃ c ∈ Set.Ioo a b, f.IsRoot c :=
  Iff.rfl

/-- Elimination rule for the intermediate value property. -/
theorem HasPolynomialIntermediateValue.exists_isRoot (h : HasPolynomialIntermediateValue R)
    (f : R[X]) {a b : R} (hab : a < b) (hf : f.eval a * f.eval b < 0) :
    ∃ c ∈ Set.Ioo a b, f.IsRoot c :=
  h f hab hf

variable [IsStrictOrderedRing R]

/-- In an ordered field with the intermediate value property for polynomials, every nonnegative
element is a square. -/
theorem HasPolynomialIntermediateValue.isSquare_of_nonneg (h : HasPolynomialIntermediateValue R)
    {x : R} (hx : 0 ≤ x) : IsSquare x := by
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨c, -, hc⟩ := h.exists_isRoot (X ^ 2 - C x) (by linarith : (0 : R) < x + 1)
    (by
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith))
  refine ⟨c, ?_⟩
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hc
  linear_combination -hc

/-- In an ordered field with the intermediate value property for polynomials, every polynomial
of odd degree has a root: it takes opposite signs far to the left and far to the right. -/
theorem HasPolynomialIntermediateValue.exists_isRoot_of_odd_natDegree
    (h : HasPolynomialIntermediateValue R) {f : R[X]} (hf : Odd f.natDegree) :
    ∃ x, f.IsRoot x := by
  obtain ⟨B₁, hB₁⟩ := f.exists_sign_atBot
  obtain ⟨B₂, hB₂⟩ := f.exists_sign_atTop
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hf)
  have h₁ := hB₁ (min B₁ B₂ - 1) (by linarith [min_le_left B₁ B₂])
  have h₂ := hB₂ (max B₁ B₂ + 1) (by linarith [le_max_right B₁ B₂])
  rw [hf.neg_one_pow, mul_neg_one, Left.sign_neg] at h₁
  obtain ⟨c, -, hc⟩ := h.exists_isRoot f
    (by linarith [min_le_left B₁ B₂, le_max_left B₁ B₂] :
      min B₁ B₂ - 1 < max B₁ B₂ + 1) (by
    rw [← sign_eq_neg_one_iff, sign_mul, h₁, h₂]
    rcases lt_or_gt_of_ne hlc with hl | hl
    · simp [sign_neg hl]
    · simp [sign_pos hl])
  exact ⟨c, hc⟩

/-- An ordered real closed field has the intermediate value property for polynomials
(Bochnak–Coste–Roy, Proposition 1.2.4, p. 11). This is TauCeti's
`Polynomial.exists_root_Ioo_of_mul_neg`. -/
theorem hasPolynomialIntermediateValue_of_isRealClosed [IsRealClosed R] :
    HasPolynomialIntermediateValue R :=
  fun f _ _ hab hf => f.exists_root_Ioo_of_mul_neg hab hf

/-- **Real closed fields and the intermediate value property.** An ordered field is real closed
if and only if every polynomial that takes values of opposite signs at two points `a < b` has a
root between them (Basu–Pollack–Roy, Theorem 2.11, p. 34). -/
theorem isRealClosed_iff_hasPolynomialIntermediateValue :
    IsRealClosed R ↔ HasPolynomialIntermediateValue R := by
  refine ⟨fun _ => hasPolynomialIntermediateValue_of_isRealClosed, fun h =>
    IsRealClosed.of_linearOrderedField (fun hx => h.isSquare_of_nonneg hx)
      (fun hf => h.exists_isRoot_of_odd_natDegree hf)⟩

end IntermediateValue

section Maximal

/-- If a monic polynomial `p` has degree two, then `p(y) = y² + p₁ y + p₀` in every algebra. -/
theorem _root_.Polynomial.Monic.aeval_eq_of_natDegree_eq_two {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {p : R[X]} (hp : p.Monic) (h2 : p.natDegree = 2) (y : S) :
    aeval y p = y ^ 2 + algebraMap R S (p.coeff 1) * y + algebraMap R S (p.coeff 0) := by
  have hc : p.coeff 2 = 1 := by rw [← h2]; exact hp
  rw [aeval_eq_sum_range, h2]
  simp [Finset.sum_range_succ, hc, Algebra.smul_def]
  ring

/-- A real closed field has no proper algebraic extension in which `-1` is not a sum of
squares: the minimal polynomial over `R` of an element of such an extension has degree at most
two, and degree two would make `-1` a square in the extension. -/
theorem IsRealClosed.surjective_algebraMap_of_isSemireal {R : Type*} [Field R] [IsRealClosed R]
    (L : Type*) [Field L] [Algebra R L] (hL : Algebra.IsAlgebraic R L) [IsSemireal L] :
    Function.Surjective (algebraMap R L) := by
  intro x
  have hx : IsIntegral R x := (hL.isAlgebraic x).isIntegral
  have hirr := minpoly.irreducible hx
  have hle := (minpoly R x).natDegree_le_two_of_irreducible hirr
  have hpos := minpoly.natDegree_pos hx
  suffices h : (minpoly R x).natDegree = 1 from minpoly.natDegree_eq_one_iff.1 h
  by_contra h1
  have h2 : (minpoly R x).natDegree = 2 := by omega
  have key := (minpoly.monic hx).aeval_eq_of_natDegree_eq_two (S := R) h2
  have keyL := (minpoly.monic hx).aeval_eq_of_natDegree_eq_two (S := L) h2
  set b := (minpoly R x).coeff 1
  set c := (minpoly R x).coeff 0
  by_cases hd : IsSquare (b ^ 2 - 4 * c)
  · obtain ⟨s, hs⟩ := hd
    have hr : (minpoly R x).IsRoot ((-b + s) / 2) := by
      rw [IsRoot, ← coe_aeval_eq_eval, key]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      linear_combination (-1 / 4 : R) * hs
    have := degree_eq_one_of_irreducible_of_root hirr hr
    rw [degree_eq_natDegree hirr.ne_zero, h2] at this
    exact absurd this (by decide)
  · obtain ⟨t, ht⟩ := (IsRealClosed.isSquare_or_isSquare_neg (b ^ 2 - 4 * c)).resolve_left hd
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hd ⟨0, by linear_combination -ht⟩
    have hx0 := minpoly.aeval R x
    rw [keyL] at hx0
    have ht' := congrArg (algebraMap R L) ht
    simp only [map_neg, map_sub, map_mul, map_pow, map_ofNat] at ht'
    have htL : algebraMap R L t ≠ 0 := (_root_.map_ne_zero _).2 ht0
    apply IsSemireal.not_isSumSq_neg_one L
    refine IsSquare.isSumSq ⟨(2 * x + algebraMap R L b) / algebraMap R L t, ?_⟩
    field_simp
    linear_combination -4 * hx0 + ht'

/-- Real closedness transfers along ring isomorphisms (to a semireal field). -/
theorem IsRealClosed.of_ringEquiv {R R' : Type*} [Field R] [Field R'] [IsSemireal R]
    [IsRealClosed R'] (e : R ≃+* R') : IsRealClosed R where
  isSquare_or_isSquare_neg x := by
    rcases IsRealClosed.isSquare_or_isSquare_neg (e x) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact .inl ⟨e.symm r, by rw [← map_mul, ← hr, e.symm_apply_apply]⟩
    · exact .inr ⟨e.symm r, by rw [← map_mul, ← hr, ← map_neg, e.symm_apply_apply]⟩
  exists_isRoot_of_odd_natDegree {f} hf := by
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
      (f := f.map (e : R →+* R')) (by rwa [natDegree_map])
    refine ⟨e.symm r, ?_⟩
    have h' := eval₂_at_apply (p := f) (e : R →+* R') (e.symm r)
    rw [RingEquiv.coe_toRingHom, e.apply_symm_apply, ← eval_map] at h'
    rw [IsRoot, h'] at hr
    simpa using hr

/-- A semireal field with no proper semireal algebraic extension (in its universe) is real
closed: order it by TauCeti's `IsSemireal.exists_linearOrder`; its real closure
(`TauCeti.RealClosure.exists_realClosure`) is then a semireal algebraic extension, hence equal
to it. -/
theorem isRealClosed_of_maximal {R : Type u} [Field R] [IsSemireal R]
    (h : ∀ (L : Type u) [Field L] [Algebra R L], Algebra.IsAlgebraic R L → IsSemireal L →
        Function.Surjective (algebraMap R L)) : IsRealClosed R := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  obtain ⟨R', field, order, hso, hrc, ι, -, halg⟩ := TauCeti.RealClosure.exists_realClosure R
  let := ι.toAlgebra
  exact IsRealClosed.of_ringEquiv (RingEquiv.ofBijective ι
    ⟨ι.injective, h R' halg inferInstance⟩)

end Maximal

/-- **Real closed fields are the maximal real fields** (Artin–Schreier). A field `R` is real
closed if and only if `-1` is not a sum of squares in `R` and no proper algebraic extension of
`R` has this property: every algebraic extension `L` of `R` in which `-1` is not a sum of
squares is equal to `R` (Basu–Pollack–Roy, Theorem 2.11, p. 34; Bochnak–Coste–Roy,
Definition 1.2.1 and Theorem 1.2.2, p. 9; Prestel–Delzell, Theorem 1.2.10, pp. 14–15). The
extensions range over the universe of `R`. -/
theorem isRealClosed_iff_isSemireal_and_maximal {R : Type u} [Field R] :
    IsRealClosed R ↔ IsSemireal R ∧
      ∀ (L : Type u) [Field L] [Algebra R L], Algebra.IsAlgebraic R L → IsSemireal L →
        Function.Surjective (algebraMap R L) :=
  ⟨fun _ => ⟨inferInstance, fun L _ _ hL _ =>
    IsRealClosed.surjective_algebraMap_of_isSemireal L hL⟩,
    fun ⟨_, h⟩ => isRealClosed_of_maximal h⟩

section Embedding

/-- **Sturm invariance of the number of roots.** If `ι₁ : K → R₁` and `ι₂ : K → R₂` are order
embeddings of an ordered field into ordered real closed fields, a polynomial over `K` has the
same number of distinct roots in `R₁` and in `R₂`: by Sturm's theorem (TauCeti's
`TauCeti.Sturm.card_roots_toFinset_univ`) both counts are the drop of the sign variations of the
Sturm sequence between `-∞` and `+∞`, which only depends on the signs of coefficients in `K`. -/
theorem card_roots_toFinset_map_eq {K R₁ R₂ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    {ι₁ : K →+* R₁} (h₁ : StrictMono ι₁) {ι₂ : K →+* R₂} (h₂ : StrictMono ι₂) (p : K[X]) :
    (p.map ι₁).roots.toFinset.card = (p.map ι₂).roots.toFinset.card := by
  classical
  have k₁ := card_roots_toFinset_univ (p.map ι₁)
  have k₂ := card_roots_toFinset_univ (p.map ι₂)
  rw [derivative_map, sturmSeq_map, signVariationsAtBot_map _ _ h₁,
    signVariationsAtTop_map _ _ h₁] at k₁
  rw [derivative_map, sturmSeq_map, signVariationsAtBot_map _ _ h₂,
    signVariationsAtTop_map _ _ h₂] at k₂
  omega

/-- A `K`-algebra homomorphism between real closed fields that are ordered extensions of `K`
maps the roots in `R₁` of a nonzero `p ∈ K[x]` bijectively onto its roots in `R₂`. -/
theorem image_roots_toFinset_map_eq {K R₁ R₂ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂] [Algebra K R₁]
    [Algebra K R₂] (h₁ : StrictMono (algebraMap K R₁)) (h₂ : StrictMono (algebraMap K R₂))
    (φ : R₁ →ₐ[K] R₂) {p : K[X]} (hp : p ≠ 0) :
    (p.map (algebraMap K R₁)).roots.toFinset.image φ =
      (p.map (algebraMap K R₂)).roots.toFinset := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    simp only [Multiset.mem_toFinset, mem_roots (map_ne_zero hp), IsRoot,
      eval_map_algebraMap] at hz ⊢
    rw [aeval_algHom_apply, hz, map_zero]
  · rw [Finset.card_image_of_injective (f := φ) _ φ.toRingHom.injective,
      card_roots_toFinset_map_eq h₂ h₁]

/-- **Rigidity of embeddings of real closed fields.** Two `K`-algebra homomorphisms between
real closed fields that are ordered extensions of `K` agree on every element algebraic over `K`:
both are strictly monotone and map the roots in `R₁` of its minimal polynomial onto the roots in
`R₂` in increasing order. -/
theorem algHom_apply_eq_of_isAlgebraic {K R₁ R₂ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂] [Algebra K R₁]
    [Algebra K R₂] (h₁ : StrictMono (algebraMap K R₁)) (h₂ : StrictMono (algebraMap K R₂))
    (φ ψ : R₁ →ₐ[K] R₂) {x : R₁} (hx : IsAlgebraic K x) : φ x = ψ x := by
  set p := minpoly K x
  have hp : p ≠ 0 := minpoly.ne_zero hx.isIntegral
  set S₁ := (p.map (algebraMap K R₁)).roots.toFinset
  set S₂ := (p.map (algebraMap K R₂)).roots.toFinset
  have hxS : x ∈ S₁ := by
    simp [S₁, mem_roots (map_ne_zero hp), p, eval_map_algebraMap]
  have himg (χ : R₁ →ₐ[K] R₂) : S₁.image χ = S₂ := image_roots_toFinset_map_eq h₁ h₂ χ hp
  have rank (χ : R₁ →ₐ[K] R₂) : (S₂.filter (· < χ x)).card = (S₁.filter (· < x)).card := by
    have hχ := (χ : R₁ →+* R₂).strictMono_of_isRealClosed
    rw [← himg χ, Finset.filter_image,
      Finset.card_image_of_injective (f := χ) _ χ.toRingHom.injective]
    congr 1
    exact Finset.filter_congr fun z _ => hχ.lt_iff_lt
  have mem (χ : R₁ →ₐ[K] R₂) : χ x ∈ S₂ := by
    rw [← himg χ]
    exact Finset.mem_image_of_mem _ hxS
  have key (χ χ' : R₁ →ₐ[K] R₂) : ¬ χ x < χ' x := fun hlt => by
    have : S₂.filter (· < χ x) ⊂ S₂.filter (· < χ' x) :=
      Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun _ _ h => h.trans hlt)
        |>.2 ⟨χ x, by simp [mem χ, hlt]⟩
    have := Finset.card_lt_card this
    rw [rank, rank] at this
    exact lt_irrefl _ this
  exact le_antisymm (not_lt.1 (key ψ φ)) (not_lt.1 (key φ ψ))

/-- If `K` embeds in order into ordered real closed fields `R₁` and `R₂`, every polynomial over
`K` with a root in `R₁` has a root in `R₂`. -/
theorem exists_aeval_eq_zero_of_strictMono {K R₁ R₂ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [IsRealClosed R₁] [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    [Algebra K R₁] [Algebra K R₂] (h₁ : StrictMono (algebraMap K R₁))
    (h₂ : StrictMono (algebraMap K R₂)) {p : K[X]} (hp : p ≠ 0) {x : R₁} (hx : aeval x p = 0) :
    ∃ y : R₂, aeval y p = 0 := by
  have hx' : x ∈ (p.map (algebraMap K R₁)).roots.toFinset := by
    simpa [mem_roots (map_ne_zero hp), eval_map_algebraMap] using hx
  obtain ⟨y, hy⟩ : (p.map (algebraMap K R₂)).roots.toFinset.Nonempty := by
    rw [← Finset.card_pos, ← card_roots_toFinset_map_eq h₁ h₂]
    exact Finset.card_pos.2 ⟨x, hx'⟩
  exact ⟨y, by simpa [mem_roots (map_ne_zero hp), eval_map_algebraMap] using hy⟩

end Embedding

section RealClosure

variable (K R : Type*) [Field K] [LinearOrder K] [Field R] [Algebra K R]

/-- A field `R` with a `K`-algebra structure is a *real closure* of the ordered field `K` if `R`
is real closed, algebraic over `K`, and the unique ordering of `R` extends that of `K`: the
image of every nonnegative element of `K` is a square in `R`. -/
structure IsRealClosure : Prop where
  /-- The field `R` is real closed. -/
  isRealClosed : IsRealClosed R
  /-- The field `R` is algebraic over `K`. -/
  isAlgebraic : Algebra.IsAlgebraic K R
  /-- The ordering of `R`, whose nonnegative elements are the squares, extends that of `K`. -/
  isSquare_algebraMap_of_nonneg : ∀ x : K, 0 ≤ x → IsSquare (algebraMap K R x)

variable {K R}

theorem isRealClosure_iff :
    IsRealClosure K R ↔ IsRealClosed R ∧ Algebra.IsAlgebraic K R ∧
      ∀ x : K, 0 ≤ x → IsSquare (algebraMap K R x) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- For a real closure `R` of `K` and any ordering of `R` compatible with its ring structure,
the embedding of `K` into `R` is strictly monotone. -/
theorem IsRealClosure.strictMono_algebraMap [IsStrictOrderedRing K] [LinearOrder R]
    [IsStrictOrderedRing R] (h : IsRealClosure K R) : StrictMono (algebraMap K R) := by
  refine Monotone.strictMono_of_injective (fun x y hxy => ?_) (algebraMap K R).injective
  have := (h.isSquare_algebraMap_of_nonneg _ (sub_nonneg.2 hxy)).nonneg
  rwa [map_sub, sub_nonneg] at this

/-- **Existence of the real closure.** Every ordered field `K` has a real closure in its own
universe (Bochnak–Coste–Roy, Theorem 1.3.2, p. 15). This restates TauCeti's
`TauCeti.RealClosure.exists_realClosure`. -/
theorem IsRealClosure.exists (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (R : Type u) (_ : Field R) (_ : Algebra K R), IsRealClosure K R := by
  obtain ⟨R, field, order, hso, hrc, ι, hmono, halg⟩ := TauCeti.RealClosure.exists_realClosure K
  let := field
  let := order
  let := ι.toAlgebra
  exact ⟨R, field, ι.toAlgebra, hrc, halg, fun x hx =>
    IsRealClosed.nonneg_iff_isSquare.1 (by
      have h := hmono.monotone hx
      rw [map_zero] at h
      exact h)⟩

variable [IsStrictOrderedRing K]

/-- **Uniqueness of the real closure: rigidity.** There is at most one `K`-algebra
homomorphism from a real closure of `K` to another; in particular the isomorphism of
`IsRealClosure.nonempty_algEquiv` is unique (Bochnak–Coste–Roy, Theorem 1.3.2, p. 15). -/
theorem IsRealClosure.subsingleton_algHom {R₁ R₂ : Type*} [Field R₁] [Field R₂] [Algebra K R₁]
    [Algebra K R₂] (h₁ : IsRealClosure K R₁) (h₂ : IsRealClosure K R₂) :
    Subsingleton (R₁ →ₐ[K] R₂) := by
  have := h₁.isRealClosed
  have := h₂.isRealClosed
  obtain ⟨o₁, ho₁⟩ := IsSemireal.exists_linearOrder (K := R₁)
  obtain ⟨o₂, ho₂⟩ := IsSemireal.exists_linearOrder (K := R₂)
  exact ⟨fun φ ψ => AlgHom.ext fun x => algHom_apply_eq_of_isAlgebraic
    h₁.strictMono_algebraMap h₂.strictMono_algebraMap φ ψ (h₁.isAlgebraic.isAlgebraic x)⟩

/-- There is a `K`-algebra homomorphism from a real closure of `K` to another
(Bochnak–Coste–Roy, Theorem 1.3.2, p. 15): the minimal polynomial over `K` of every element of
`R₁` has a root in `R₂` (`exists_aeval_eq_zero_of_strictMono`), so Mathlib's
`Field.nonempty_algHom_of_exists_root` applies. -/
theorem IsRealClosure.nonempty_algHom {R₁ R₂ : Type*} [Field R₁] [Field R₂] [Algebra K R₁]
    [Algebra K R₂] (h₁ : IsRealClosure K R₁) (h₂ : IsRealClosure K R₂) :
    Nonempty (R₁ →ₐ[K] R₂) := by
  have := h₁.isRealClosed
  have := h₂.isRealClosed
  have := h₁.isAlgebraic
  obtain ⟨o₁, ho₁⟩ := IsSemireal.exists_linearOrder (K := R₁)
  obtain ⟨o₂, ho₂⟩ := IsSemireal.exists_linearOrder (K := R₂)
  refine Field.nonempty_algHom_of_exists_root fun x => ?_
  exact exists_aeval_eq_zero_of_strictMono h₁.strictMono_algebraMap h₂.strictMono_algebraMap
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)) (minpoly.aeval K x)

/-- **Uniqueness of the real closure: existence of an isomorphism.** Two real closures of an
ordered field `K` are isomorphic as `K`-algebras (Bochnak–Coste–Roy, Theorem 1.3.2, p. 15). -/
theorem IsRealClosure.nonempty_algEquiv {R₁ R₂ : Type*} [Field R₁] [Field R₂] [Algebra K R₁]
    [Algebra K R₂] (h₁ : IsRealClosure K R₁) (h₂ : IsRealClosure K R₂) :
    Nonempty (R₁ ≃ₐ[K] R₂) := by
  obtain ⟨φ⟩ := h₁.nonempty_algHom h₂
  obtain ⟨ψ⟩ := h₂.nonempty_algHom h₁
  have e₁ := (h₁.subsingleton_algHom h₁).elim (ψ.comp φ) (AlgHom.id K R₁)
  have e₂ := (h₂.subsingleton_algHom h₂).elim (φ.comp ψ) (AlgHom.id K R₂)
  exact ⟨AlgEquiv.ofAlgHom φ ψ e₂ e₁⟩

/-- Two real closures of `K` are isomorphic over `K` by a unique isomorphism. -/
theorem IsRealClosure.existsUnique_algEquiv {R₁ R₂ : Type*} [Field R₁] [Field R₂]
    [Algebra K R₁] [Algebra K R₂] (h₁ : IsRealClosure K R₁) (h₂ : IsRealClosure K R₂) :
    ∃! _ : R₁ ≃ₐ[K] R₂, True := by
  obtain ⟨e⟩ := h₁.nonempty_algEquiv h₂
  have := h₁.subsingleton_algHom h₂
  exact ⟨e, trivial, fun e' _ => AlgEquiv.coe_toAlgHom_injective (Subsingleton.elim _ _)⟩

end RealClosure

end POLY
