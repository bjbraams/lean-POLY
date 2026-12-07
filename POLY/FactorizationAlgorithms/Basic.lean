/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Gcds with a squarefree polynomial

Let `K` be a field and `f ∈ K[x]` squarefree. For every `P ∈ K[x]`, the (monic) gcd
`gcd(P, f)` is the product of the monic irreducible factors of `f` that divide `P`. This is the
common step behind distinct-degree factorization, Berlekamp's algorithm and Cantor–Zassenhaus
splitting. It also records Fermat's little theorem modulo an irreducible polynomial over a finite
field.

## Main results

* `POLY.Polynomial.normalizedFactors_prod_filter`: the irreducible factors of a product of
  selected irreducible factors of `f` are the selected factors.

* `POLY.Polynomial.eq_of_mem_normalizedFactors_of_dvd`: two monic irreducible factors one of
  which divides the other are equal.
* `POLY.Polynomial.prod_filter_normalizedFactors_dvd`: the product of the irreducible factors of
  a squarefree `f` dividing `P` divides `P`.
* `POLY.Polynomial.gcd_eq_prod_filter_normalizedFactors`: `gcd(P, f) = ∏_{g ∣ f, g ∣ P} g`.
* `POLY.Polynomial.dvd_pow_card_pow_natDegree_sub_one_sub_one`: `a^{q^d - 1} ≡ 1 (mod g)` for
  `g ∈ 𝔽_q[x]` irreducible of degree `d` not dividing `a`.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

/-- In a gcd monoid, `gcd(k, ∏ᵢ mᵢ)` divides `∏ᵢ gcd(k, mᵢ)`. -/
theorem gcd_prod_dvd_prod_gcd {α : Type*} [CommMonoidWithZero α] [GCDMonoid α]
    {ι : Type*} (s : Finset ι) (k : α) (m : ι → α) :
    gcd k (∏ i ∈ s, m i) ∣ ∏ i ∈ s, gcd k (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact gcd_dvd_right _ _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (gcd_mul_dvd_mul_gcd _ _ _).trans (mul_dvd_mul_left _ ((gcd_dvd_gcd dvd_rfl
      (dvd_refl _)).trans ih))

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The product of the irreducible factors of `f` selected by a predicate divides `f`. -/
theorem prod_filter_normalizedFactors_dvd_self (f : K[X]) (p : K[X] → Prop) [DecidablePred p] :
    ((normalizedFactors f).filter p).prod ∣ f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact dvd_zero _
  · exact (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
      (prod_normalizedFactors hf0).dvd

/-- The irreducible factors of a product of irreducible factors of `f` selected by a predicate
are the selected factors. -/
theorem normalizedFactors_prod_filter (f : K[X]) (p : K[X] → Prop) [DecidablePred p] :
    normalizedFactors ((normalizedFactors f).filter p).prod = (normalizedFactors f).filter p := by
  rw [normalizedFactors_prod_eq _ fun a ha ↦
      irreducible_of_normalized_factor a (Multiset.mem_of_mem_filter ha),
    Multiset.map_congr rfl fun a ha ↦
      normalize_normalized_factor a (Multiset.mem_of_mem_filter ha), Multiset.map_id']

/-- A normalized irreducible factor of a polynomial over a field is monic. -/
theorem monic_of_mem_normalizedFactors {f g : K[X]} (hg : g ∈ normalizedFactors f) : g.Monic :=
  normalize_normalized_factor g hg ▸
    monic_normalize (irreducible_of_normalized_factor g hg).ne_zero

/-- Two normalized irreducible factors `p` of `f` and `q` of `g` with `p ∣ q` are equal. -/
theorem eq_of_mem_normalizedFactors_of_dvd {f g p q : K[X]} (hp : p ∈ normalizedFactors f)
    (hq : q ∈ normalizedFactors g) (hpq : p ∣ q) : p = q :=
  ((irreducible_of_normalized_factor p hp).associated_of_dvd
    (irreducible_of_normalized_factor q hq) hpq).eq_of_normalized
    (normalize_normalized_factor p hp) (normalize_normalized_factor q hq)

/-- For squarefree `f`, the product of the irreducible factors of `f` that divide `P` divides
`P`: distinct monic irreducible polynomials are pairwise coprime. -/
theorem prod_filter_normalizedFactors_dvd {f : K[X]} (hsq : Squarefree f) (P : K[X])
    [DecidablePred (· ∣ P)] : ((normalizedFactors f).filter (· ∣ P)).prod ∣ P := by
  have hnd : ((normalizedFactors f).filter (· ∣ P)).Nodup :=
    ((squarefree_iff_nodup_normalizedFactors hsq.ne_zero).mp hsq).filter _
  have key := Finset.prod_dvd_of_coprime (t := ⟨_, hnd⟩) (s := id) (z := P) ?_ ?_
  · simpa [Finset.prod_eq_multiset_prod] using key
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_mk, Multiset.mem_filter] at hp hq
    exact (irreducible_of_normalized_factor p hp.1).coprime_iff_not_dvd.mpr
      fun h ↦ hpq (eq_of_mem_normalizedFactors_of_dvd hp.1 hq.1 h)
  · intro p hp
    simp only [Finset.mem_mk, Multiset.mem_filter] at hp
    exact hp.2

/-- A product of normalized factors is normalized. -/
theorem normalize_prod_of_le_normalizedFactors {f : K[X]} {s : Multiset K[X]}
    (hs : s ≤ normalizedFactors f) : normalize s.prod = s.prod := by
  rw [← coe_normalizeHom, map_multiset_prod, coe_normalizeHom,
    Multiset.map_congr rfl fun p hp ↦ normalize_normalized_factor p (Multiset.subset_of_le hs hp),
    Multiset.map_id']

/-- **Gcd with a squarefree polynomial**: for squarefree `f` and any `P`, the monic gcd
`gcd(P, f)` is the product of the monic irreducible factors of `f` that divide `P`. -/
theorem gcd_eq_prod_filter_normalizedFactors {f : K[X]} (hsq : Squarefree f) (P : K[X])
    [DecidablePred (· ∣ P)] : gcd P f = ((normalizedFactors f).filter (· ∣ P)).prod := by
  have hf0 : f ≠ 0 := hsq.ne_zero
  have hd0 : gcd P f ≠ 0 := fun h ↦ hf0 ((gcd_eq_zero_iff _ _).mp h).2
  refine (gcd_eq_normalize ?_ ?_).trans
    (normalize_prod_of_le_normalizedFactors (Multiset.filter_le _ _))
  · refine (prod_normalizedFactors hd0).symm.dvd.trans (Multiset.prod_dvd_prod_of_le ?_)
    refine Multiset.le_filter.mpr ⟨?_, fun p hp ↦ (dvd_of_mem_normalizedFactors hp).trans
      (gcd_dvd_left _ _)⟩
    exact (dvd_iff_normalizedFactors_le_normalizedFactors hd0 hf0).mp (gcd_dvd_right _ _)
  · exact dvd_gcd (prod_filter_normalizedFactors_dvd hsq P)
      ((Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
        (prod_normalizedFactors hf0).dvd)

section Finite

variable [Fintype K]

omit [DecidableEq K] in
/-- For nonzero `g ∈ 𝔽_q[x]`, the quotient `𝔽_q[x]/(g)` has `q^{deg g}` elements. -/
theorem natCard_adjoinRoot {g : K[X]} (hg : g ≠ 0) :
    Nat.card (AdjoinRoot g) = Fintype.card K ^ g.natDegree := by
  have := (AdjoinRoot.powerBasis hg).finite
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
    (AdjoinRoot.powerBasis hg).finrank, AdjoinRoot.powerBasis_dim]

omit [DecidableEq K] in
/-- **Fermat's little theorem modulo an irreducible polynomial**: if `g ∈ 𝔽_q[x]` is
irreducible of degree `d` and `g ∤ a`, then `a^{q^d - 1} ≡ 1 (mod g)`. -/
theorem dvd_pow_card_pow_natDegree_sub_one_sub_one {g a : K[X]} (hg : Irreducible g)
    (ha : ¬ g ∣ a) : g ∣ a ^ (Fintype.card K ^ g.natDegree - 1) - 1 := by
  have := Fact.mk hg
  have := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite K
  let := Fintype.ofFinite (AdjoinRoot g)
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card K ^ g.natDegree := by
    rw [Fintype.card_eq_nat_card, natCard_adjoinRoot hg.ne_zero]
  have hne : AdjoinRoot.mk g a ≠ 0 := by rwa [Ne, AdjoinRoot.mk_eq_zero]
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, ← hcard,
    FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]

omit [DecidableEq K] in
/-- `h^q - h = ∏_{c ∈ 𝔽_q} (h - c)` for every `h ∈ 𝔽_q[x]`; the case `h = x` is the
factorization of `x^q - x` into linear factors. -/
theorem prod_sub_C_eq_pow_card_sub (h : K[X]) :
    ∏ c : K, (h - C c) = h ^ Fintype.card K - h := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hm : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hX := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
    rw [FiniteField.roots_X_pow_card_sub_X, Finset.card_val, Finset.card_univ,
      natDegree_X_pow_sub_X hq])
  rw [FiniteField.roots_X_pow_card_sub_X, ← Finset.prod_eq_multiset_prod] at hX
  have := congrArg (·.comp h) hX
  simpa only [prod_comp, sub_comp, X_comp, C_comp, pow_comp] using this

omit [DecidableEq K] in
/-- The fixed points of `z ↦ z^q` in a field extension `L` of `𝔽_q` are the elements of `𝔽_q`. -/
theorem exists_algebraMap_eq_of_pow_card_eq {L : Type*} [Field L] [Algebra K L] {z : L}
    (hz : z ^ Fintype.card K = z) : ∃ c : K, algebraMap K L c = z := by
  have h := congrArg (fun p ↦ eval z (p.map (algebraMap K L))) (prod_sub_C_eq_pow_card_sub X)
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X,
    eval_C, Polynomial.map_pow, eval_pow, hz, sub_self] at h
  obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.mp h
  exact ⟨c, (sub_eq_zero.mp hc).symm⟩

end Finite

end Polynomial

end POLY
