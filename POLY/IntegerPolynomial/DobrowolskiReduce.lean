/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.IntegerPolynomial.DobrowolskiCore

/-!
# Removing coincidences between powers of conjugates

Let `P ∈ ℤ[X]` be monic, irreducible, neither `X` nor cyclotomic, and suppose that two distinct
complex roots `x ≠ y` of `P` satisfy `x^q = y^q` for some `q ≥ 1`. Group the roots into classes
of roots whose quotient is a root of unity, and let `β` be the product of a class containing a
root of absolute value greater than `1`. Then `β` is an algebraic integer, not a root of unity,
whose conjugates are products of classes; there are fewer classes than roots, and the roots in a
class have equal absolute values. Hence the minimal polynomial of `β` has smaller degree than `P`
and Mahler measure at most `M(P)`.

The conjugates of `β` are found with the Galois group of the splitting field `K` of `P`: every
root of the minimal polynomial of `β` in `K` is `τ β` for an automorphism `τ`, and `τ` permutes
the roots of `P` and their classes.

## Main definitions

* `POLY.Polynomial.IsPowEq`: `z^n = w^n` for some `n ≥ 1`.
* `POLY.Polynomial.classProd`: the product of the class of `z` in a finite set.

## Main results

* `POLY.Polynomial.exists_natDegree_lt_of_pow_eq_pow`: the reduction described above.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Lemma 2.8, pp. 20–21.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Classes

variable {K : Type*} [Field K]

/-- `z` and `w` have a common nonzero power: `z^n = w^n` for some `n ≥ 1`. -/
def IsPowEq (z w : K) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = w ^ n

/-- `IsPowEq` is reflexive. -/
theorem isPowEq_refl (z : K) : IsPowEq z z := ⟨1, one_pos, rfl⟩

/-- `IsPowEq` is symmetric. -/
theorem IsPowEq.symm {z w : K} (h : IsPowEq z w) : IsPowEq w z :=
  let ⟨n, hn, e⟩ := h
  ⟨n, hn, e.symm⟩

/-- `IsPowEq` is transitive. -/
theorem IsPowEq.trans {z w v : K} (h₁ : IsPowEq z w) (h₂ : IsPowEq w v) : IsPowEq z v := by
  obtain ⟨n, hn, e₁⟩ := h₁
  obtain ⟨m, hm, e₂⟩ := h₂
  exact ⟨n * m, Nat.mul_pos hn hm, by rw [pow_mul, e₁, ← pow_mul, mul_comm, pow_mul, e₂,
    ← pow_mul, mul_comm]⟩

/-- Ring embeddings preserve and reflect `IsPowEq`. -/
theorem isPowEq_map_iff {L : Type*} [Field L] (f : K →+* L) {z w : K} :
    IsPowEq (f z) (f w) ↔ IsPowEq z w := by
  simp only [IsPowEq, ← map_pow, f.injective.eq_iff]

/-- Elements with a common nonzero power have the same absolute value. -/
theorem norm_eq_of_isPowEq (f : K →+* ℂ) {z w : K} (h : IsPowEq z w) : ‖f z‖ = ‖f w‖ := by
  obtain ⟨n, hn, e⟩ := h
  have := congrArg (fun t ↦ ‖f t‖) e
  simp only [map_pow, norm_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').mp this

open Classical in
/-- The product of the elements of `S` having a common nonzero power with `z`. -/
@[expose] noncomputable def classProd (S : Finset K) (z : K) : K := ∏ w ∈ S.filter (IsPowEq z), w

open Classical in
theorem classProd_def (S : Finset K) (z : K) :
    classProd S z = ∏ w ∈ S.filter (IsPowEq z), w := rfl

open Classical in
/-- Related elements have the same class product. -/
theorem classProd_eq_of_isPowEq (S : Finset K) {z w : K} (h : IsPowEq z w) :
    classProd S z = classProd S w := by
  rw [classProd_def, classProd_def]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨h.symm.trans, h.trans⟩

/-- `max(1, r^c) = max(1, r)^c` for `r ≥ 0`. -/
theorem max_one_pow_eq {r : ℝ} (hr : 0 ≤ r) (c : ℕ) : max 1 (r ^ c) = max 1 r ^ c := by
  rcases le_total r 1 with h | h
  · rw [max_eq_left (pow_le_one₀ hr h), max_eq_left h, one_pow]
  · rw [max_eq_right (one_le_pow₀ h), max_eq_right h]

open Classical in
/-- For an embedding `f : K → ℂ`, `max(1, |f (∏ class of z)|)` is the product of
`max(1, |f w|)` over the class of `z`: the elements of a class have equal absolute values. -/
theorem max_one_norm_classProd (f : K →+* ℂ) (S : Finset K) (z : K) :
    max 1 ‖f (classProd S z)‖ = ∏ w ∈ S.filter (IsPowEq z), max 1 ‖f w‖ := by
  classical
  have h : ∀ w ∈ S.filter (IsPowEq z), ‖f w‖ = ‖f z‖ := fun w hw ↦
    (norm_eq_of_isPowEq f (Finset.mem_filter.mp hw).2).symm
  rw [classProd_def, map_prod, norm_prod, Finset.prod_congr rfl h, Finset.prod_const,
    Finset.prod_congr rfl fun w hw ↦ congrArg (max 1) (h w hw), Finset.prod_const,
    max_one_pow_eq (norm_nonneg _)]

/-- Automorphisms preserving `S` commute with class products. -/
theorem algEquiv_classProd {F : Type*} [Field F] [Algebra F K] (τ : K ≃ₐ[F] K) {S : Finset K}
    (hS : ∀ z ∈ S, τ z ∈ S) (z : K) : τ (classProd S z) = classProd S (τ z) := by
  classical
  have himage : S.image τ = S :=
    Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact hS v hv) (Finset.card_image_of_injective _ τ.injective).ge
  have hrel : ∀ v, IsPowEq (τ z) (τ v) ↔ IsPowEq z v := fun v ↦
    isPowEq_map_iff (τ : K →+* K)
  have hfilter : (S.filter (IsPowEq z)).image τ = S.filter (IsPowEq (τ z)) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨hv, hzv⟩, rfl⟩
      exact ⟨hS v hv, (hrel v).mpr hzv⟩
    · rintro ⟨hw, hzw⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (himage ▸ hw)
      exact ⟨v, ⟨hv, (hrel v).mp hzw⟩, rfl⟩
  rw [classProd_def, classProd_def, map_prod, ← hfilter,
    Finset.prod_image fun a _ b _ h ↦ τ.injective h]

/-- If two distinct elements of `S` are related, there are fewer class products than elements. -/
theorem card_image_classProd_lt {S : Finset K} {x y : K} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (h : IsPowEq x y) [DecidableEq K] : (S.image (classProd S)).card < S.card :=
  lt_of_le_of_ne Finset.card_image_le fun he ↦
    hxy (Finset.card_image_iff.mp he hx hy (classProd_eq_of_isPowEq S h))

/-- For a set `V` of class products of `S`, `∏_{v ∈ V} max(1, |f v|) ≤ ∏_{z ∈ S} max(1, |f z|)`:
distinct class products come from disjoint classes. -/
theorem prod_max_one_le_of_subset_image (f : K →+* ℂ) {S V : Finset K} [DecidableEq K]
    (hV : V ⊆ S.image (classProd S)) :
    ∏ v ∈ V, max 1 ‖f v‖ ≤ ∏ z ∈ S, max 1 ‖f z‖ := by
  classical
  have hg : ∀ v ∈ V, ∃ z ∈ S, classProd S z = v := fun v hv ↦ Finset.mem_image.mp (hV hv)
  choose! g hgS hgv using hg
  set t : K → Finset K := fun v ↦ S.filter (IsPowEq (g v))
  have hdisj : Set.PairwiseDisjoint (V : Set K) t := by
    intro v hv v' hv' hne
    refine Finset.disjoint_left.mpr fun w hw hw' ↦ hne ?_
    have h1 := (Finset.mem_filter.mp hw).2
    have h2 := (Finset.mem_filter.mp hw').2
    rw [← hgv v hv, ← hgv v' hv']
    exact classProd_eq_of_isPowEq S (h1.trans h2.symm)
  calc ∏ v ∈ V, max 1 ‖f v‖ = ∏ v ∈ V, ∏ w ∈ t v, max 1 ‖f w‖ :=
        Finset.prod_congr rfl fun v hv ↦ by
          conv_lhs => rw [← hgv v hv]
          rw [max_one_norm_classProd]
    _ = ∏ w ∈ V.biUnion t, max 1 ‖f w‖ := (Finset.prod_biUnion hdisj).symm
    _ ≤ ∏ z ∈ S, max 1 ‖f z‖ :=
        Finset.prod_le_prod_of_subset_of_one_le₀
          (Finset.biUnion_subset.mpr fun v _ ↦ Finset.filter_subset _ _)
          (fun _ _ ↦ by positivity) fun _ _ _ ↦ le_max_left _ _

end Classes

section Galois

variable {K : Type*} [Field K] [Algebra ℚ K] [Normal ℚ K]

/-- If the automorphisms of the normal extension `K/ℚ` preserve `S`, every root in `K` of the
minimal polynomial of a class product of `S` is a class product of `S`. -/
theorem exists_classProd_eq_of_aeval_minpoly {S : Finset K}
    (hS : ∀ τ : K ≃ₐ[ℚ] K, ∀ z ∈ S, τ z ∈ S) {z₀ : K} (hz₀ : z₀ ∈ S)
    (halg : IsAlgebraic ℚ (classProd S z₀)) {v : K}
    (hv : aeval v (minpoly ℚ (classProd S z₀)) = 0) : ∃ z ∈ S, classProd S z = v := by
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' halg hv
  exact ⟨τ z₀, hS τ z₀ hz₀, by rw [← algEquiv_classProd τ (hS τ) z₀, hτ]⟩

/-- The minimal polynomial over `ℚ` of a class product of a Galois-stable set `S` has degree at
most the number of class products. -/
theorem natDegree_minpoly_classProd_le [DecidableEq K] {S : Finset K}
    (hS : ∀ τ : K ≃ₐ[ℚ] K, ∀ z ∈ S, τ z ∈ S) {z₀ : K} (hz₀ : z₀ ∈ S)
    (halg : IsAlgebraic ℚ (classProd S z₀)) :
    (minpoly ℚ (classProd S z₀)).natDegree ≤ (S.image (classProd S)).card := by
  set β := classProd S z₀
  have hsp := Normal.splits (inferInstance : Normal ℚ K) β
  have hsep : (minpoly ℚ β).Separable := Algebra.IsSeparable.isSeparable ℚ β
  have hnd := nodup_roots (Separable.map (f := algebraMap ℚ K) hsep)
  rw [← natDegree_map (algebraMap ℚ K), hsp.natDegree_eq_card_roots,
    ← Multiset.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [Multiset.mem_toFinset, ← aroots_def, mem_aroots'] at hv
  obtain ⟨z, hz, rfl⟩ := exists_classProd_eq_of_aeval_minpoly hS hz₀ halg hv.2
  exact Finset.mem_image_of_mem _ hz

/-- For an embedding `ι : K → ℂ`, the Mahler measure of the minimal polynomial over `ℚ` of a class
product of a Galois-stable set `S` is at most `∏_{z ∈ S} max(1, |ι z|)`. -/
theorem mahlerMeasure_minpoly_classProd_le [DecidableEq K] (ι : K →+* ℂ) {S : Finset K}
    (hS : ∀ τ : K ≃ₐ[ℚ] K, ∀ z ∈ S, τ z ∈ S) {z₀ : K} (hz₀ : z₀ ∈ S)
    (halg : IsAlgebraic ℚ (classProd S z₀)) :
    ((minpoly ℚ (classProd S z₀)).map (algebraMap ℚ ℂ)).mahlerMeasure ≤
      ∏ z ∈ S, max 1 ‖ι z‖ := by
  set β := classProd S z₀
  have hsp := Normal.splits (inferInstance : Normal ℚ K) β
  have hsep : (minpoly ℚ β).Separable := Algebra.IsSeparable.isSeparable ℚ β
  have hnd := nodup_roots (Separable.map (f := algebraMap ℚ K) hsep)
  have hmon : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).Monic :=
    (minpoly.monic halg.isIntegral).map _
  have hmap : (minpoly ℚ β).map (algebraMap ℚ ℂ) = ((minpoly ℚ β).map (algebraMap ℚ K)).map ι := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmon.leadingCoeff, norm_one, one_mul, hmap,
    hsp.roots_map, Multiset.map_map, ← hnd.dedup, ← Multiset.toFinset_val,
    ← Finset.prod_eq_multiset_prod]
  refine prod_max_one_le_of_subset_image ι fun v hv ↦ ?_
  rw [Multiset.mem_toFinset, ← aroots_def, mem_aroots'] at hv
  obtain ⟨z, hz, rfl⟩ := exists_classProd_eq_of_aeval_minpoly hS hz₀ halg hv.2
  exact Finset.mem_image_of_mem _ hz

end Galois

section Reduction

variable {P : ℤ[X]}

/-- A class product of roots containing a root `z₀` with `|z₀| > 1` has absolute value
greater than `1`. -/
theorem one_lt_norm_classProd {K : Type*} [Field K] (ι : K →+* ℂ) {S : Finset K} {z₀ : K}
    (hz₀ : z₀ ∈ S) (h1 : 1 < ‖ι z₀‖) : 1 < ‖ι (classProd S z₀)‖ := by
  classical
  have h := max_one_norm_classProd ι S z₀
  have hc : ∀ w ∈ S.filter (IsPowEq z₀), max 1 ‖ι w‖ = max 1 ‖ι z₀‖ := fun w hw ↦ by
    rw [norm_eq_of_isPowEq ι (Finset.mem_filter.mp hw).2]
  rw [Finset.prod_congr rfl hc, Finset.prod_const, max_eq_right h1.le] at h
  have hcard : 1 ≤ (S.filter (IsPowEq z₀)).card :=
    Finset.card_pos.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, isPowEq_refl z₀⟩⟩
  have h2 : 1 < max 1 ‖ι (classProd S z₀)‖ := by
    rw [h]
    exact h1.trans_le (le_self_pow₀ h1.le (by omega))
  rcases lt_max_iff.mp h2 with h3 | h3
  · exact absurd h3 (lt_irrefl _)
  · exact h3

/-- An algebraic integer `β` with `|ι β| > 1` has minimal polynomial over `ℤ` different from `X`
and from every cyclotomic polynomial. -/
theorem minpoly_ne_X_and_ne_cyclotomic {K : Type*} [Field K] (ι : K →+* ℂ) {β : K}
    (hβ : 1 < ‖ι β‖) : minpoly ℤ β ≠ X ∧ ∀ n : ℕ, minpoly ℤ β ≠ cyclotomic n ℤ := by
  refine ⟨fun hX ↦ ?_, fun n hn ↦ ?_⟩
  · have h := minpoly.aeval ℤ β
    rw [hX, aeval_X] at h
    rw [h, map_zero, norm_zero] at hβ
    exact absurd hβ (by norm_num)
  · have h := minpoly.aeval ℤ β
    rw [hn] at h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at h
    obtain ⟨T, hT⟩ := cyclotomic.dvd_X_pow_sub_one n ℤ
    have h1 : aeval β (X ^ n - 1 : ℤ[X]) = 0 := by rw [hT, map_mul, h, zero_mul]
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h1
    have h2 := congrArg (fun t ↦ ‖ι t‖) h1
    simp only [map_pow, norm_pow, map_one, norm_one] at h2
    rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne'] at h2
    exact absurd h2 hβ.ne'

/-- The class product `β` of a root `z₀` with `|ι z₀| > 1`, in a Galois-stable set `S` of
algebraic integers containing two distinct related elements, has a minimal polynomial over `ℤ`
that is monic, irreducible, neither `X` nor cyclotomic, of degree less than `|S|`, and of Mahler
measure at most `∏_{z ∈ S} max(1, |ι z|)`. -/
theorem exists_minpoly_classProd {K : Type*} [Field K] [Algebra ℚ K] [Normal ℚ K]
    [DecidableEq K] (ι : K →+* ℂ) {S : Finset K} (hS : ∀ τ : K ≃ₐ[ℚ] K, ∀ z ∈ S, τ z ∈ S)
    (hintS : ∀ z ∈ S, IsIntegral ℤ z) {x y z₀ : K} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hrel : IsPowEq x y) (hz₀ : z₀ ∈ S) (h1 : 1 < ‖ι z₀‖) :
    ∃ P' : ℤ[X], P'.Monic ∧ Irreducible P' ∧ P' ≠ X ∧ (∀ n : ℕ, P' ≠ cyclotomic n ℤ) ∧
      P'.natDegree < S.card ∧
      (P'.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ∏ z ∈ S, max 1 ‖ι z‖ := by
  set β := classProd S z₀
  have hint : IsIntegral ℤ β := by
    classical
    exact IsIntegral.prod _ fun z hz ↦ hintS z (Finset.mem_filter.mp hz).1
  obtain ⟨hX', hcyc'⟩ := minpoly_ne_X_and_ne_cyclotomic ι (one_lt_norm_classProd ι hz₀ h1)
  have hQ : minpoly ℚ β = (minpoly ℤ β).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have halg : IsAlgebraic ℚ β := (hint.tower_top (A := ℚ)).isAlgebraic
  refine ⟨minpoly ℤ β, minpoly.monic hint, minpoly.irreducible hint, hX', hcyc', ?_, ?_⟩
  · have hdeg := natDegree_minpoly_classProd_le hS hz₀ halg
    rw [hQ, (minpoly.monic hint).natDegree_map] at hdeg
    exact hdeg.trans_lt (card_image_classProd_lt hx hy hxy hrel)
  · have hmap : (minpoly ℤ β).map (Int.castRingHom ℂ) = (minpoly ℚ β).map (algebraMap ℚ ℂ) := by
      rw [hQ, Polynomial.map_map]
      congr 1
    rw [hmap]
    exact mahlerMeasure_minpoly_classProd_le ι hS hz₀ halg

/-- **Removing coincidences.** Let `P ∈ ℤ[X]` be monic, irreducible, neither `X` nor cyclotomic,
with distinct complex roots `x ≠ y` such that `x^q = y^q` for some `q ≥ 1`. Then there is a
monic irreducible `P' ∈ ℤ[X]`, neither `X` nor cyclotomic, of smaller degree and with
`M(P') ≤ M(P)`. (Brunault–Zudilin, Lemma 2.8, p. 20.) -/
theorem exists_natDegree_lt_of_pow_eq_pow (hm : P.Monic) (hirr : Irreducible P) (hX : P ≠ X)
    (hcyc : ∀ n : ℕ, P ≠ cyclotomic n ℤ) {x y : ℂ}
    (hx : x ∈ (P.map (Int.castRingHom ℂ)).roots) (hy : y ∈ (P.map (Int.castRingHom ℂ)).roots)
    (hxy : x ≠ y) {q : ℕ} (hq : 0 < q) (h : x ^ q = y ^ q) :
    ∃ P' : ℤ[X], P'.Monic ∧ Irreducible P' ∧ P' ≠ X ∧ (∀ n : ℕ, P' ≠ cyclotomic n ℤ) ∧
      P'.natDegree < P.natDegree ∧
      (P'.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  classical
  set Pq := P.map (Int.castRingHom ℚ)
  set K := Pq.SplittingField
  let ι : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ)
  have hsp : (Pq.map (algebraMap ℚ K)).Splits := SplittingField.splits Pq
  set S := (Pq.aroots K).toFinset
  have hrootsC : (P.map (Int.castRingHom ℂ)).roots = (Pq.aroots K).map ι := by
    rw [← hsp.roots_map, Polynomial.map_map, Polynomial.map_map]
    congr 2
    exact RingHom.ext_int _ _
  have hndK : (Pq.aroots K).Nodup := by
    have := nodup_roots_map_complex hm hirr
    rw [hrootsC] at this
    exact this.of_map _
  have hmemS : ∀ z, z ∈ S ↔ aeval z Pq = 0 := fun z ↦ by
    rw [Multiset.mem_toFinset, mem_aroots]
    exact and_iff_right (hm.map _).ne_zero
  have hS : ∀ τ : K ≃ₐ[ℚ] K, ∀ z ∈ S, τ z ∈ S := fun τ z hz ↦ by
    rw [hmemS] at hz ⊢
    rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, hz, map_zero]
  have hmemC : ∀ w ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ z ∈ S, ι z = w := fun w hw ↦ by
    rw [hrootsC, Multiset.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩
  obtain ⟨xK, hxS, rfl⟩ := hmemC x hx
  obtain ⟨yK, hyS, rfl⟩ := hmemC y hy
  obtain ⟨w, hw, hw1⟩ := exists_one_lt_norm_of_mem_roots hm hirr hX hcyc
  obtain ⟨z₀, hz₀, rfl⟩ := hmemC w hw
  have hintS : ∀ z ∈ S, IsIntegral ℤ z := fun z hz ↦
    ⟨P, hm, by rw [← aeval_def, ← aeval_map_algebraMap ℚ]; exact (hmemS z).mp hz⟩
  have hcard : S.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hndK, aroots_def, ← hsp.natDegree_eq_card_roots,
      natDegree_map, hm.natDegree_map]
  have hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = ∏ z ∈ S, max 1 ‖ι z‖ := by
    rw [mahlerMeasure_eq_prod_max hm, hrootsC, Multiset.map_map, ← hndK.dedup,
      ← Multiset.toFinset_val, ← Finset.prod_eq_multiset_prod]
    rfl
  rw [hM, ← hcard]
  exact exists_minpoly_classProd ι hS hintS hxS hyS (fun e ↦ hxy (congrArg ι e))
    ((isPowEq_map_iff ι).mp ⟨q, hq, h⟩) hz₀ hw1

end Reduction

end Polynomial

end POLY
