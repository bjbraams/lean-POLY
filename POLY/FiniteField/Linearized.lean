/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.FiniteField.PermutationPolynomial
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# Linearized polynomials

Let `K = 𝔽_q` be a finite field and `F` a field containing `K` (in the source `F = 𝔽_{q^m}`).
A `q`-polynomial, or linearized polynomial, over `F` is a polynomial
`L(x) = ∑ aᵢ x^{qⁱ}` with coefficients in `F`. This file defines `q`-polynomials and states
their basic theory (synopsis item 9.8): `𝔽_q`-linearity of the polynomial map, the root
subspace and the multiplicities of roots, the converse for subspaces, and the permutation
criterion. The statements hold for every field `F` containing `𝔽_q`, and the permutation
criterion for every finite such field.

The polynomial `∏_{β ∈ U} (x - β)` of a finite additive subgroup `U` is TauCeti's
`AddSubgroup.additivePolynomial` (see `AddSubgroup.additivePolynomial_eq_prod`), which is shown
there to be additive with root set `U`.

## Main definitions

* `POLY.Polynomial.IsLinearized q L`: every exponent occurring in `L` is a power of `q`.
* `POLY.Polynomial.IsLinearized.rootSubmodule`: the `𝔽_q`-subspace of roots of a `q`-polynomial.

## Main results

* `POLY.Polynomial.IsLinearized.aeval_add`, `POLY.Polynomial.IsLinearized.aeval_smul`: a
  `q`-polynomial defines an `𝔽_q`-linear map on every extension field.
* `POLY.Polynomial.IsLinearized.exists_submodule_eq_rootSet`: the roots form an
  `𝔽_q`-subspace.
* `POLY.Polynomial.IsLinearized.exists_rootMultiplicity_eq_pow`: all roots have the same
  multiplicity `q^k`, with `k = 0` exactly when the coefficient of `x` is nonzero. Since
  `L(x + β) = L(x) + L(β)`, every root has the multiplicity of the root `0`, the trailing degree
  of `L`.
* `POLY.Polynomial.isLinearized_prod_X_sub_C_submodule`: `∏_{β ∈ U} (x - β)` is a
  `q`-polynomial for every `𝔽_q`-subspace `U` of a finite field `F`. The proof adjoins one
  vector `γ` at a time: if `P` is the polynomial of `W` and `δ = P(γ)`, the polynomial of
  `W + 𝔽_q γ` is `∏_{c ∈ 𝔽_q} (P - c δ) = P^q - δ^{q-1} P`.
* `POLY.Polynomial.IsLinearized.isPermutationPolynomial_iff`: a `q`-polynomial over a finite
  field `F` is a permutation polynomial of `F` if and only if `0` is its only root in `F`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Definition 3.49 with (3.11) and (3.12),
  p. 108, Theorem 3.50, p. 108, Theorem 3.52, p. 110, and Theorem 7.9, p. 351.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Def

variable {F : Type*} [CommRing F]

/-- A polynomial `L` is a **`q`-polynomial** (linearized polynomial) if it has the form
`L(x) = ∑ aᵢ x^{qⁱ}`: every exponent with a nonzero coefficient is a power of `q`.
See Lidl–Niederreiter, *Finite Fields*, Definition 3.49, p. 108. -/
def IsLinearized (q : ℕ) (L : F[X]) : Prop :=
  ∀ n ∈ L.support, ∃ i : ℕ, n = q ^ i

/-- Unfolding `POLY.Polynomial.IsLinearized`. -/
theorem isLinearized_iff {q : ℕ} {L : F[X]} :
    IsLinearized q L ↔ ∀ n ∈ L.support, ∃ i : ℕ, n = q ^ i := by
  rw [IsLinearized]

/-- The zero polynomial is a `q`-polynomial. -/
theorem isLinearized_zero (q : ℕ) : IsLinearized q (0 : F[X]) := by
  simp [isLinearized_iff]

/-- A monomial `a x^{qⁱ}` is a `q`-polynomial. -/
theorem isLinearized_monomial (q i : ℕ) (a : F) : IsLinearized q (monomial (q ^ i) a) := by
  classical
  rw [isLinearized_iff]
  intro n hn
  exact ⟨i, Finset.mem_singleton.mp (support_monomial_subset _ _ hn)⟩

/-- A sum of `q`-polynomials is a `q`-polynomial. -/
theorem IsLinearized.add {q : ℕ} {L M : F[X]} (hL : IsLinearized q L)
    (hM : IsLinearized q M) : IsLinearized q (L + M) := by
  classical
  rw [isLinearized_iff] at *
  intro n hn
  rcases Finset.mem_union.mp (support_add hn) with h | h
  exacts [hL n h, hM n h]

/-- The polynomial `x = x^{q⁰}` is a `q`-polynomial. -/
theorem isLinearized_X (q : ℕ) : IsLinearized q (X : F[X]) := by
  have := isLinearized_monomial (F := F) q 0 1
  rwa [pow_zero, monomial_one_one_eq_X] at this

/-- The negative of a `q`-polynomial is a `q`-polynomial. -/
theorem IsLinearized.neg {q : ℕ} {L : F[X]} (hL : IsLinearized q L) : IsLinearized q (-L) := by
  rw [isLinearized_iff] at *
  intro n hn
  exact hL n (by simpa using hn)

/-- A difference of `q`-polynomials is a `q`-polynomial. -/
theorem IsLinearized.sub {q : ℕ} {L M : F[X]} (hL : IsLinearized q L)
    (hM : IsLinearized q M) : IsLinearized q (L - M) := by
  rw [sub_eq_add_neg]
  exact hL.add hM.neg

/-- A constant multiple `a L` of a `q`-polynomial `L` is a `q`-polynomial. -/
theorem IsLinearized.C_mul {q : ℕ} {L : F[X]} (hL : IsLinearized q L) (a : F) :
    IsLinearized q (C a * L) := by
  rw [isLinearized_iff] at *
  intro n hn
  refine hL n (mem_support_iff.mpr fun h ↦ ?_)
  exact mem_support_iff.mp hn (by rw [coeff_C_mul, h, mul_zero])

/-- A finite sum of `q`-polynomials is a `q`-polynomial. -/
theorem isLinearized_sum {q : ℕ} {ι : Type*} (s : Finset ι) {f : ι → F[X]}
    (h : ∀ i ∈ s, IsLinearized q (f i)) : IsLinearized q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLinearized_zero q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The trailing degree of a nonzero `q`-polynomial is a power of `q`. -/
theorem IsLinearized.exists_natTrailingDegree_eq_pow {q : ℕ} {L : F[X]}
    (hL : IsLinearized q L) (hL0 : L ≠ 0) : ∃ k, L.natTrailingDegree = q ^ k :=
  hL _ (natTrailingDegree_mem_support_of_ne_zero hL0)

end Def

section FiniteField

variable {K : Type*} [Field K] [Fintype K]

/-- In a commutative algebra over a finite field with `q` elements, the `qⁱ`-th power map is
additive: `(x + y)^{qⁱ} = x^{qⁱ} + y^{qⁱ}`. -/
theorem add_pow_card_pow (A : Type*) [CommRing A] [Algebra K A] (i : ℕ) (x y : A) :
    (x + y) ^ Fintype.card K ^ i = x ^ Fintype.card K ^ i + y ^ Fintype.card K ^ i := by
  have := map_add ((FiniteField.frobeniusAlgHom K A) ^ i) x y
  simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using this

/-- In a commutative algebra over a finite field `𝔽_q`, `∏_{c ∈ 𝔽_q} (y - c) = y^q - y`.
This is the factorization `x^q - x = ∏_{c ∈ 𝔽_q} (x - c)` evaluated at `y`. -/
theorem prod_sub_algebraMap_eq (A : Type*) [CommRing A] [Algebra K A] (y : A) :
    ∏ c : K, (y - algebraMap K A c) = y ^ Fintype.card K - y := by
  classical
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub (R := K)
      ((degree_X_le (R := K)).trans_lt (by exact_mod_cast Fintype.one_lt_card (α := K))))
    (by rw [FiniteField.roots_X_pow_card_sub_X K, natDegree_X_pow_sub_X Fintype.one_lt_card]; rfl)
  rw [FiniteField.roots_X_pow_card_sub_X K, ← Finset.prod_eq_multiset_prod] at h
  simpa using congrArg (aeval y) h

end FiniteField

variable {K : Type*} [Field K] [Fintype K] {F : Type*} [Field F] [Algebra K F]

/-- **Additivity** in an arbitrary commutative algebra: a `q`-polynomial `L` over `F ⊇ 𝔽_q`,
`q = |K|`, satisfies `L(β + γ) = L(β) + L(γ)` in every commutative `F`-algebra `A`, for
instance in a polynomial ring over `F`. See Lidl–Niederreiter, *Finite Fields*, (3.11),
p. 108. -/
theorem IsLinearized.aeval_add_of_commRing {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    {A : Type*} [CommRing A] [Algebra F A] (β γ : A) :
    aeval (β + γ) L = aeval β L + aeval γ L := by
  let _ : Algebra K A := ((algebraMap F A).comp (algebraMap K F)).toAlgebra
  simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hL n hn
  rw [add_pow_card_pow A]

/-- **Additivity**: a `q`-polynomial `L` over `F ⊇ 𝔽_q`, `q = |K|`, satisfies
`L(β + γ) = L(β) + L(γ)` on every extension field `E` of `F`. See Lidl–Niederreiter,
*Finite Fields*, (3.11), p. 108. -/
theorem IsLinearized.aeval_add {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    {E : Type*} [Field E] [Algebra F E] (β γ : E) :
    aeval (β + γ) L = aeval β L + aeval γ L :=
  hL.aeval_add_of_commRing β γ

/-- **Homogeneity**: a `q`-polynomial `L` over `F ⊇ 𝔽_q`, `q = |K|`, satisfies
`L(cβ) = c L(β)` for `c ∈ 𝔽_q` on every extension field `E` of `F`. See Lidl–Niederreiter,
*Finite Fields*, (3.12), p. 108. -/
theorem IsLinearized.aeval_smul {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    {E : Type*} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E] (c : K) (β : E) :
    aeval (c • β) L = c • aeval β L := by
  simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hL n hn
  rw [smul_pow, FiniteField.pow_card_pow, mul_smul_comm]

/-- A `q`-polynomial vanishes at `0`. -/
theorem IsLinearized.aeval_zero {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    {E : Type*} [Field E] [Algebra F E] : aeval (0 : E) L = 0 := by
  simpa using hL.aeval_add (0 : E) 0

/-- The **root subspace** of a `q`-polynomial `L` over `F ⊇ 𝔽_q` in an extension field `E`:
the `𝔽_q`-subspace of `E` formed by the roots of `L`. See Lidl–Niederreiter, *Finite Fields*,
Theorem 3.50, p. 108. -/
def IsLinearized.rootSubmodule {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    (E : Type*) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E] :
    Submodule K E where
  carrier := {β | aeval β L = 0}
  add_mem' {β γ} hβ hγ := by simp_all [hL.aeval_add]
  zero_mem' := hL.aeval_zero
  smul_mem' c β hβ := by simp_all [hL.aeval_smul]

/-- Membership in the root subspace of a `q`-polynomial. -/
@[simp]
theorem IsLinearized.mem_rootSubmodule {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    {E : Type*} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E] {β : E} :
    β ∈ hL.rootSubmodule E ↔ aeval β L = 0 :=
  Iff.rfl

/-- **Roots form a subspace**: the roots in an extension field `E` of a nonzero `q`-polynomial
over `F ⊇ 𝔽_q` form an `𝔽_q`-linear subspace of `E`. See Lidl–Niederreiter, *Finite Fields*,
Theorem 3.50, p. 108. -/
theorem IsLinearized.exists_submodule_eq_rootSet {L : F[X]}
    (hL : IsLinearized (Fintype.card K) L) (hL0 : L ≠ 0)
    (E : Type*) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E] :
    ∃ U : Submodule K E, (U : Set E) = L.rootSet E := by
  refine ⟨hL.rootSubmodule E, Set.ext fun β ↦ ?_⟩
  rw [mem_rootSet_of_ne hL0]
  rfl

/-- **Translation by a root**: for a `q`-polynomial `L` over `F ⊇ 𝔽_q` and `β` in an extension
field `E`, `L(x + β) = L(x) + L(β)` as polynomials over `E`. -/
theorem IsLinearized.map_comp_X_add_C {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    {E : Type*} [Field E] [Algebra F E] (β : E) :
    (L.map (algebraMap F E)).comp (X + C β) = L.map (algebraMap F E) + C (aeval β L) := by
  rw [comp_eq_aeval, aeval_map_algebraMap, hL.aeval_add_of_commRing, ← aeval_map_algebraMap E,
    aeval_X_left_apply, ← algebraMap_eq (R := E), aeval_algebraMap_apply]

/-- **Multiplicities of the roots**: in a splitting field `E` of a nonzero `q`-polynomial `L`
over `F ⊇ 𝔽_q`, all roots of `L` have the same multiplicity `q^k`, and `k = 0` (all roots are
simple) if and only if the coefficient `a₀` of `x` in `L` is nonzero. See Lidl–Niederreiter,
*Finite Fields*, Theorem 3.50, p. 108. -/
theorem IsLinearized.exists_rootMultiplicity_eq_pow {L : F[X]}
    (hL : IsLinearized (Fintype.card K) L) (hL0 : L ≠ 0)
    (E : Type*) [Field E] [Algebra F E] [IsSplittingField F E L] :
    ∃ k : ℕ, (∀ β ∈ L.rootSet E,
      (L.map (algebraMap F E)).rootMultiplicity β = Fintype.card K ^ k) ∧
      (k = 0 ↔ L.coeff 1 ≠ 0) := by
  obtain ⟨k, hk⟩ := hL.exists_natTrailingDegree_eq_pow hL0
  have hmap : (L.map (algebraMap F E)).natTrailingDegree = L.natTrailingDegree := by
    rw [natTrailingDegree_eq_support_min' hL0,
      natTrailingDegree_eq_support_min' ((Polynomial.map_ne_zero_iff
        (algebraMap F E).injective).mpr hL0)]
    simp only [support_map_of_injective _ (algebraMap F E).injective]
  refine ⟨k, fun β hβ ↦ ?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [rootMultiplicity_eq_natTrailingDegree, hL.map_comp_X_add_C,
      (mem_rootSet_of_ne hL0).mp hβ, C_0, add_zero, hmap, hk]
  · rw [← pow_zero (Fintype.card K), ← h, ← hk, ← trailingCoeff]
    exact trailingCoeff_ne_zero.mpr hL0
  · have h1 := natTrailingDegree_le_of_ne_zero h
    rw [hk] at h1
    by_contra hk0
    have : Fintype.card K ^ 1 ≤ Fintype.card K ^ k :=
      Nat.pow_le_pow_right Fintype.card_pos (Nat.one_le_iff_ne_zero.mpr hk0)
    have := FiniteField.isPrimePow_card K |>.one_lt
    lia

/-- The `q`-th power of a `q`-polynomial over `F ⊇ 𝔽_q` is a `q`-polynomial:
`(∑ aᵢ x^{qⁱ})^q = ∑ aᵢ^q x^{q^{i+1}}`. -/
theorem IsLinearized.pow_card {L : F[X]} (hL : IsLinearized (Fintype.card K) L) :
    IsLinearized (Fintype.card K) (L ^ Fintype.card K) := by
  have h := map_sum (FiniteField.frobeniusAlgHom K F[X]) (fun n ↦ monomial n (L.coeff n))
    L.support
  rw [← as_sum_support] at h
  simp only [FiniteField.coe_frobeniusAlgHom, monomial_pow] at h
  rw [h]
  refine isLinearized_sum _ fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hL n hn
  rw [← pow_succ]
  exact isLinearized_monomial _ _ _

/-- For a `q`-polynomial `L` over `F ⊇ 𝔽_q` and `β ∈ F`, `L(x + β) = L(x) + L(β)`. -/
theorem IsLinearized.comp_X_add_C {L : F[X]} (hL : IsLinearized (Fintype.card K) L) (β : F) :
    L.comp (X + C β) = L + C (L.eval β) := by
  rw [comp_eq_aeval, hL.aeval_add_of_commRing, aeval_X_left_apply, ← algebraMap_eq,
    aeval_algebraMap_apply, coe_aeval_eq_eval, algebraMap_eq]

/-- For a `q`-polynomial `L` over `F ⊇ 𝔽_q`, `c ∈ 𝔽_q` and `γ ∈ F`,
`L(-(c γ)) = (-c) L(γ)`. -/
theorem IsLinearized.eval_neg_smul {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    (c : K) (γ : F) : L.eval (-(c • γ)) = (-c) • L.eval γ := by
  rw [← neg_smul, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, hL.aeval_smul]

/-- The inductive step for subspace polynomials: if `P` is a `q`-polynomial over `F ⊇ 𝔽_q` and
`δ ∈ F`, then `∏_{c ∈ 𝔽_q} (P - c δ) = P^q - δ^{q-1} P` is a `q`-polynomial. -/
theorem IsLinearized.prod_add_C_neg_smul {P : F[X]} (hP : IsLinearized (Fintype.card K) P)
    (δ : F) : IsLinearized (Fintype.card K) (∏ c : K, (P + C ((-c) • δ))) := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simpa using hP.pow_card
  have key : ∀ c : K, P + C ((-c) • δ) =
      C δ * (C δ⁻¹ * P - algebraMap K F[X] c) := fun c ↦ by
    rw [mul_sub, ← mul_assoc, ← _root_.Polynomial.C_mul, mul_inv_cancel₀ hδ, C_1, one_mul,
      algebraMap_apply, ← _root_.Polynomial.C_mul, neg_smul, Algebra.smul_def, mul_comm,
      map_neg, sub_eq_add_neg]
  simp_rw [key]
  rw [Finset.prod_mul_distrib, prod_sub_algebraMap_eq, Finset.prod_const, Finset.card_univ,
    mul_pow, mul_sub, ← C_pow, ← C_pow]
  exact ((hP.pow_card.C_mul _).C_mul _).sub (hP.C_mul _ |>.C_mul _)

/-- The subspace polynomial of the span of a finite set `S` in a finite field `F ⊇ 𝔽_q` is a
`q`-polynomial; the proof is by induction on `S`, adjoining one vector at a time. -/
theorem isLinearized_prod_span [Finite F] (S : Finset F) :
    IsLinearized (Fintype.card K)
      (∏ β ∈ (Submodule.span K (S : Set F) : Set F).toFinite.toFinset, (X - C β)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : (Submodule.span K ((∅ : Finset F) : Set F) : Set F).toFinite.toFinset = {0} := by
      ext; simp
    rw [this, Finset.prod_singleton, C_0, sub_zero]
    exact isLinearized_X _
  | insert γ S hγS ih =>
    set W := Submodule.span K (S : Set F) with hW
    by_cases hγ : γ ∈ W
    · have h : Submodule.span K ((insert γ S : Finset F) : Set F) = W := by
        rw [Finset.coe_insert]
        exact Submodule.span_insert_eq_span hγ
      simpa only [h] using ih
    have himage : (Submodule.span K ((insert γ S : Finset F) : Set F) : Set F).toFinite.toFinset
        = (Finset.univ ×ˢ (W : Set F).toFinite.toFinset).image
          (fun x : K × F ↦ x.2 + x.1 • γ) := by
      ext u
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.coe_insert,
        Submodule.mem_span_insert, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        true_and, Prod.exists]
      constructor
      · rintro ⟨a, z, hz, rfl⟩
        exact ⟨a, z, hz, add_comm _ _⟩
      · rintro ⟨a, z, hz, rfl⟩
        exact ⟨a, z, hz, add_comm _ _⟩
    have hinj : Set.InjOn (fun x : K × F ↦ x.2 + x.1 • γ)
        ((Finset.univ ×ˢ (W : Set F).toFinite.toFinset : Finset (K × F)) : Set (K × F)) := by
      rintro ⟨c, w⟩ hw ⟨c', w'⟩ hw' h
      simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ,
        Set.Finite.coe_toFinset, SetLike.mem_coe, true_and] at hw hw' h
      have hc : c = c' := by
        by_contra hcc
        have hmem : (c - c') • γ ∈ W := by
          rw [sub_smul, show c • γ - c' • γ = w' - w by linear_combination h]
          exact W.sub_mem hw' hw
        exact hγ ((W.smul_mem_iff (sub_ne_zero.mpr hcc)).mp hmem)
      subst hc
      simp_all
    rw [himage, Finset.prod_image hinj, Finset.prod_product]
    have inner : ∀ c : K, ∏ w ∈ (W : Set F).toFinite.toFinset, (X - C (w + c • γ)) =
        (∏ w ∈ (W : Set F).toFinite.toFinset, (X - C w)) +
          C ((-c) • (∏ w ∈ (W : Set F).toFinite.toFinset, (X - C w)).eval γ) := by
      intro c
      rw [← ih.eval_neg_smul, ← ih.comp_X_add_C, prod_comp]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      simp only [sub_comp, X_comp, C_comp, map_add, map_neg]
      ring
    simp_rw [inner]
    exact ih.prod_add_C_neg_smul _

/-- **Subspace polynomials are `q`-polynomials**: for every `𝔽_q`-linear subspace `U` of a
finite field `F ⊇ 𝔽_q`, the polynomial `∏_{β ∈ U} (x - β)` is a `q`-polynomial over `F`.
See Lidl–Niederreiter, *Finite Fields*, Theorem 3.52, p. 110. -/
theorem isLinearized_prod_X_sub_C_submodule [Finite F] (U : Submodule K F) [Fintype U] :
    IsLinearized (Fintype.card K) (∏ β : U, (X - C (β : F))) := by
  have h := isLinearized_prod_span (K := K) (U : Set F).toFinite.toFinset
  rw [Set.Finite.coe_toFinset, Submodule.span_eq] at h
  rwa [Finset.prod_subtype _ (fun β ↦ by rw [Set.Finite.mem_toFinset, SetLike.mem_coe])] at h

/-- **Permutation criterion**: a `q`-polynomial `L` over a finite field `F ⊇ 𝔽_q` is a
permutation polynomial of `F` if and only if `0` is its only root in `F`. See
Lidl–Niederreiter, *Finite Fields*, Theorem 7.9, p. 351, applied to the field `F`. -/
theorem IsLinearized.isPermutationPolynomial_iff [Finite F] {L : F[X]}
    (hL : IsLinearized (Fintype.card K) L) :
    IsPermutationPolynomial L ↔ ∀ β : F, L.eval β = 0 → β = 0 := by
  let f : F →+ F := AddMonoidHom.mk' (fun β ↦ L.eval β) fun β γ ↦ by
    simpa only [coe_aeval_eq_eval] using hL.aeval_add β γ
  rw [isPermutationPolynomial_iff_injective]
  exact injective_iff_map_eq_zero f

end Polynomial

end POLY
