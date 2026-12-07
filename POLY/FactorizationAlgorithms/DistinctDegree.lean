/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Finite.Extension
import POLY.FactorizationAlgorithms.Basic

/-!
# Distinct-degree factorization

Let `f ∈ 𝔽_q[x]` be monic and squarefree. Put `f₀ = f` and, for `i ≥ 1`,
`gᵢ = gcd(x^{qⁱ} - x, f_{i-1})` and `fᵢ = f_{i-1} / gᵢ`. This file defines the sequences
`(fᵢ)` and `(gᵢ)` and states that `gᵢ` is the product of the monic irreducible factors of `f` of
degree `i` (synopsis item 10.1). The gcd is the normalized (monic) gcd of `K[X]`.

The cost bounds of the source (`O(n³ log(nq))` operations, and `O~(n² log q)` with fast
arithmetic) concern a cost model that is not formalized here.

## Main definitions

* `POLY.Polynomial.distinctDegreeRemainder f i`: the polynomial `fᵢ`.
* `POLY.Polynomial.distinctDegreeFactor f i`: the polynomial `gᵢ`.

## Main results

* `POLY.Polynomial.gcd_X_pow_card_pow_sub_X_eq_prod`: for squarefree `f`, `gcd(x^{qⁱ} - x, f)`
  is the product of the monic irreducible factors of `f` of degree dividing `i`.
* `POLY.Polynomial.distinctDegreeFactor_eq_prod`: for `i ≥ 1`, `gᵢ` is the product of the
  monic irreducible factors of `f` of degree `i`.
* `POLY.Polynomial.prod_distinctDegreeFactor`: `g₁ ⋯ g_n = f` for `n = deg f`.
* `POLY.Polynomial.distinctDegreeRemainder_eq_one`: `fᵢ = 1` once `i` is at least the largest
  degree of an irreducible factor of `f`.
* `POLY.Polynomial.card_roots_toFinset_eq_natDegree_gcd`: the number of distinct roots of
  `f ≠ 0` in `𝔽_q` is `deg gcd(x^q - x, f)`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Theorem 14.2, p. 380, and
  Algorithm 14.3 and Theorem 14.4, p. 381.
* I. E. Shparlinski, *Finite Fields: Theory and Computation*, §1.1, p. 7.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The remainders `fᵢ` of distinct-degree factorization: `f₀ = f` and
`f_{i+1} = fᵢ / gcd(x^{q^{i+1}} - x, fᵢ)`, where `q = |K|`. See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Algorithm 14.3, p. 381. -/
noncomputable def distinctDegreeRemainder (f : K[X]) : ℕ → K[X]
  | 0 => f
  | i + 1 => distinctDegreeRemainder f i /
      gcd (X ^ Fintype.card K ^ (i + 1) - X) (distinctDegreeRemainder f i)

/-- The factors `gᵢ = gcd(x^{qⁱ} - x, f_{i-1})` of distinct-degree factorization, for `i ≥ 1`.
(The value at `i = 0` is `gcd(0, f)`, the normalization of `f`, and plays no role.)
See von zur Gathen–Gerhard, *Modern Computer Algebra*, Algorithm 14.3, p. 381. -/
noncomputable def distinctDegreeFactor (f : K[X]) (i : ℕ) : K[X] :=
  gcd (X ^ Fintype.card K ^ i - X) (distinctDegreeRemainder f (i - 1))

/-- The remainder `f₀` is `f`. -/
@[simp]
theorem distinctDegreeRemainder_zero (f : K[X]) : distinctDegreeRemainder f 0 = f := by
  rw [distinctDegreeRemainder]

/-- The recursion `f_{i+1} = fᵢ / g_{i+1}`. -/
theorem distinctDegreeRemainder_succ (f : K[X]) (i : ℕ) :
    distinctDegreeRemainder f (i + 1) =
      distinctDegreeRemainder f i / distinctDegreeFactor f (i + 1) := by
  rw [distinctDegreeRemainder, distinctDegreeFactor, Nat.add_sub_cancel]

/-- Defining equation of `gᵢ`. -/
theorem distinctDegreeFactor_def (f : K[X]) (i : ℕ) :
    distinctDegreeFactor f i =
      gcd (X ^ Fintype.card K ^ i - X) (distinctDegreeRemainder f (i - 1)) := by
  rw [distinctDegreeFactor]

/-- For squarefree `f ∈ 𝔽_q[x]` and every `i` (including `i = 0`), `gcd(x^{qⁱ} - x, f)` is the
product of the monic irreducible factors of `f` whose degree divides `i`. See von zur
Gathen–Gerhard, *Modern Computer Algebra*, Theorem 14.2, p. 380. -/
theorem gcd_X_pow_card_pow_sub_X_eq_prod {f : K[X]} (hsq : Squarefree f) (i : ℕ) :
    gcd (X ^ Fintype.card K ^ i - X) f =
      ((normalizedFactors f).filter (·.natDegree ∣ i)).prod := by
  classical
  rw [gcd_eq_prod_filter_normalizedFactors hsq]
  congr 1
  refine Multiset.filter_congr fun g hg ↦ ?_
  rw [(irreducible_of_normalized_factor g hg).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
    Nat.card_eq_fintype_card]

/-- One step of distinct-degree factorization: if `fⱼ` is the product of the irreducible factors
of `f` of degree greater than `j`, then `g_{j+1}` is the product of those of degree `j + 1`. -/
theorem distinctDegreeFactor_succ_eq_prod {f : K[X]} (hsq : Squarefree f) {j : ℕ}
    (hj : distinctDegreeRemainder f j =
      ((normalizedFactors f).filter (j < ·.natDegree)).prod) :
    distinctDegreeFactor f (j + 1) =
      ((normalizedFactors f).filter (·.natDegree = j + 1)).prod := by
  classical
  rw [distinctDegreeFactor_def, Nat.add_sub_cancel, hj,
    gcd_eq_prod_filter_normalizedFactors
      (hsq.squarefree_of_dvd (prod_filter_normalizedFactors_dvd_self f _)),
    normalizedFactors_prod_filter, Multiset.filter_filter]
  congr 1
  refine Multiset.filter_congr fun p hp ↦ ?_
  rw [← Nat.card_eq_fintype_card,
    ← (irreducible_of_normalized_factor p hp).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
  constructor
  · rintro ⟨hd, hlt⟩
    have := Nat.le_of_dvd j.succ_pos hd
    omega
  · rintro h
    rw [h]
    exact ⟨dvd_rfl, j.lt_succ_self⟩

/-- **Invariant of distinct-degree factorization**: for monic squarefree `f`, the remainder
`fⱼ` is the product of the irreducible factors of `f` of degree greater than `j`. -/
theorem distinctDegreeRemainder_eq_prod {f : K[X]} (hm : f.Monic) (hsq : Squarefree f)
    (j : ℕ) :
    distinctDegreeRemainder f j = ((normalizedFactors f).filter (j < ·.natDegree)).prod := by
  induction j with
  | zero =>
    rw [distinctDegreeRemainder_zero, Multiset.filter_eq_self.mpr fun p hp ↦
      (irreducible_of_normalized_factor p hp).natDegree_pos,
      prod_normalizedFactors_eq hsq.ne_zero, hm.normalize_eq_self]
  | succ j ih =>
    rw [distinctDegreeRemainder_succ, distinctDegreeFactor_succ_eq_prod hsq ih, ih]
    have hsplit := Multiset.filter_add_not (·.natDegree = j + 1)
      ((normalizedFactors f).filter (j < ·.natDegree))
    rw [Multiset.filter_filter, Multiset.filter_filter] at hsplit
    have e₁ : (normalizedFactors f).filter (fun a ↦ a.natDegree = j + 1 ∧ j < a.natDegree) =
        (normalizedFactors f).filter (·.natDegree = j + 1) :=
      Multiset.filter_congr fun _ _ ↦ by omega
    have e₂ : (normalizedFactors f).filter (fun a ↦ ¬a.natDegree = j + 1 ∧ j < a.natDegree) =
        (normalizedFactors f).filter (j + 1 < ·.natDegree) :=
      Multiset.filter_congr fun _ _ ↦ by omega
    rw [← hsplit, Multiset.prod_add, e₁, e₂,
      mul_div_cancel_left₀ _ (Multiset.prod_ne_zero fun h ↦ ?_)]
    exact (irreducible_of_normalized_factor 0 (Multiset.mem_of_mem_filter h)).ne_zero rfl

/-- **Distinct-degree factorization**: let `f ∈ 𝔽_q[x]` be monic and squarefree. For every
`i ≥ 1`, `gᵢ = gcd(x^{qⁱ} - x, f_{i-1})` is the product of all monic irreducible factors of `f`
of degree `i`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, Theorem 14.4, p. 381. -/
theorem distinctDegreeFactor_eq_prod {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) {i : ℕ}
    (hi : 1 ≤ i) :
    distinctDegreeFactor f i = ((normalizedFactors f).filter (·.natDegree = i)).prod := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact distinctDegreeFactor_succ_eq_prod hsq (distinctDegreeRemainder_eq_prod hm hsq j)

/-- **Termination of distinct-degree factorization**: let `f ∈ 𝔽_q[x]` be monic and squarefree.
If `i` is at least the degree of every irreducible factor of `f`, then `fᵢ = 1`.
See von zur Gathen–Gerhard, *Modern Computer Algebra*, Theorem 14.4, p. 381. -/
theorem distinctDegreeRemainder_eq_one {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) {i : ℕ}
    (hi : ∀ g ∈ normalizedFactors f, g.natDegree ≤ i) :
    distinctDegreeRemainder f i = 1 := by
  rw [distinctDegreeRemainder_eq_prod hm hsq, Multiset.filter_eq_nil.mpr fun g hg ↦ by
    have := hi g hg
    omega, Multiset.prod_zero]

/-- **The distinct-degree factors multiply to `f`**: for monic squarefree `f ∈ 𝔽_q[x]` of degree
`n`, `g₁ g₂ ⋯ g_n = f`. For `f = 1` the product is empty. See von zur Gathen–Gerhard, *Modern
Computer Algebra*, Theorem 14.4, p. 381. -/
theorem prod_distinctDegreeFactor {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, distinctDegreeFactor f i = f := by
  classical
  have hf0 := hm.ne_zero
  rw [Finset.prod_congr rfl fun i hi ↦
    distinctDegreeFactor_eq_prod hm hsq (Finset.mem_Icc.mp hi).1]
  have key : ∀ s : Multiset K[X], (∀ g ∈ s, g.natDegree ∈ Finset.Icc 1 f.natDegree) →
      ∏ i ∈ Finset.Icc 1 f.natDegree, (s.filter (·.natDegree = i)).prod = s.prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      rw [Multiset.prod_cons, ← ih (fun g hg ↦ h g (Multiset.mem_cons_of_mem hg))]
      simp only [Multiset.filter_cons, Multiset.prod_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single_of_mem a.natDegree ha
        (fun i _ hi ↦ by simp [Ne.symm hi])]
      simp
  rw [key _ (fun g hg ↦ ?_)]
  · have hassoc := prod_normalizedFactors hf0
    have hmon : (normalizedFactors f).prod.Monic := by
      simpa using monic_multiset_prod_of_monic (normalizedFactors f) id
        (fun g hg ↦ monic_of_mem_normalizedFactors hg)
    exact eq_of_monic_of_associated hmon hm hassoc
  · have hirr := irreducible_of_normalized_factor g hg
    have hd := dvd_of_mem_normalizedFactors hg
    exact Finset.mem_Icc.mpr ⟨natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr),
      natDegree_le_of_dvd hd hf0⟩

/-- **Counting roots**: for nonzero `f ∈ 𝔽_q[x]` the number of distinct roots of `f` in `𝔽_q`
is `deg gcd(x^q - x, f)`. The source states this for squarefree monic `f`; it holds for every
nonzero `f`, since `x^q - x = ∏_{c ∈ 𝔽_q} (x - c)` is squarefree. See Shparlinski,
*Finite Fields: Theory and Computation*, §1.1, p. 7. -/
theorem card_roots_toFinset_eq_natDegree_gcd {f : K[X]} (hf : f ≠ 0) :
    f.roots.toFinset.card = (gcd (X ^ Fintype.card K - X) f).natDegree := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hP0 : (X ^ Fintype.card K - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero hq
  have hgP : gcd (X ^ Fintype.card K - X) f ∣ X ^ Fintype.card K - X := gcd_dvd_left _ _
  have hg0 : gcd (X ^ Fintype.card K - X) f ≠ 0 := fun h ↦ hf ((gcd_eq_zero_iff _ _).mp h).2
  have hPs : Splits (X ^ Fintype.card K - X : K[X]) := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, Finset.card_val,
      Finset.card_univ, natDegree_X_pow_sub_X hq]
  have hnd : (gcd (X ^ Fintype.card K - X) f).roots.Nodup := by
    refine Multiset.nodup_of_le (roots.le_of_dvd hP0 hgP) ?_
    rw [FiniteField.roots_X_pow_card_sub_X]
    exact Finset.nodup _
  rw [(hPs.of_dvd hP0 hgP).natDegree_eq_card_roots, ← Multiset.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp only [Multiset.mem_toFinset, mem_roots hf, mem_roots hg0, ← dvd_iff_isRoot, dvd_gcd_iff]
  refine (and_iff_right ?_).symm
  rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]

end Polynomial

end POLY
