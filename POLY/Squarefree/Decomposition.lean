/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Radical.Basic

import Mathlib.RingTheory.Polynomial.Radical

/-!
# Squarefree decomposition and Yun's algorithm

Let `F` be a field. Every monic `f ∈ F[X]` can be written uniquely as `f = g₁ g₂² ⋯ gₘᵐ` with
`g₁, …, gₘ` monic, squarefree and pairwise coprime and `gₘ ≠ 1`; here `gᵢ` is the product of the
monic irreducible factors of `f` of multiplicity exactly `i`. This file defines `gᵢ` as
`POLY.Polynomial.squarefreeFactor f i` and states (synopsis item 3.7):

* existence: `f = ∏_{1 ≤ i ≤ deg f} gᵢⁱ`, with `gᵢ` monic, squarefree, pairwise coprime, and
  `gᵢ = 1` for `i > deg f`;
* uniqueness: any decomposition with these properties consists of the `gᵢ`;
* if `ringChar F = 0` or `deg f < ringChar F` (in particular in characteristic `0`):
  `gcd(f, f') = g₂ g₃² ⋯ gₘ^(m-1)` and `f / gcd(f, f') = g₁ ⋯ gₘ`;
* under the same hypothesis, correctness of **Yun's algorithm**: with `u = gcd(f, f')`,
  `v₁ = f / u`, `w₁ = f' / u` and, for `i ≥ 1`, `gᵢ = gcd(vᵢ, wᵢ - vᵢ')`, `vᵢ₊₁ = vᵢ / gᵢ`,
  `wᵢ₊₁ = (wᵢ - vᵢ') / gᵢ`, the computed `gᵢ` are the squarefree factors, through the
  invariants `vᵢ = gᵢ ⋯ gₘ` and `wᵢ - vᵢ' = ∑_{j ≥ i} (j - i) gⱼ' ∏_{k ≥ i, k ≠ j} gₖ`.

The hypothesis `ringChar F = 0 ∨ deg f < ringChar F` makes every multiplicity `j ≤ deg f`
nonzero in `F` and every irreducible factor of `f` separable. It cannot be dropped: over `𝔽_ℓ`
the polynomial `f = Xˡ` has `f' = 0`, so `gcd(f, f') = f` and Yun's algorithm returns only
trivial factors.

The last invariant is the identity `wᵢ - vᵢ' = gᵢ (vᵢ / gᵢ) ∑_{j ≥ i} (j - i) gⱼ' / gⱼ` of the
synopsis with the denominators cleared. The number of operations is not formalized. Here `gcd`
is the normalized (monic) gcd of `F[X]` and `/` is polynomial division.

## Main definitions

* `POLY.Polynomial.squarefreeFactor f i`: the product of the monic irreducible factors of `f`
  of multiplicity exactly `i`.
* `POLY.Polynomial.yunState`, `POLY.Polynomial.yunV`, `POLY.Polynomial.yunW`,
  `POLY.Polynomial.yunFactor`: the sequences `vᵢ`, `wᵢ`, `gᵢ` of Yun's algorithm.

## Main results

* `POLY.Polynomial.prod_squarefreeFactor_pow`: `f = ∏ gᵢⁱ` for monic `f`.
* `POLY.Polynomial.squarefreeFactor_eq_of_prod_pow_eq`: uniqueness of the decomposition.
* `POLY.Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow`: `gcd(f, f') = ∏ gᵢ^(i-1)`.
* `POLY.Polynomial.div_gcd_derivative_eq_prod_squarefreeFactor`: `f / gcd(f, f') = ∏ gᵢ`.
* `POLY.Polynomial.yunFactor_eq_squarefreeFactor`: Yun's algorithm computes the `gᵢ`.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Algorithm 14.19 and
  Theorem 14.20, p. 394, Algorithm 14.21 and Lemma 14.22, p. 395, Theorem 14.23, p. 396.
* F. Winkler, *Polynomial Algorithms in Computer Algebra*, §4.4, p. 102.
* M. Mignotte, *Mathematics for Computer Algebra*, Ch. 6, §3, pp. 245–246.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- The `i`-th **squarefree factor** of `f`: the product of the distinct monic irreducible
factors of `f` whose multiplicity in `f` is exactly `i`. It is `1` for `i = 0` and for `i` larger
than every multiplicity. -/
noncomputable def squarefreeFactor (f : F[X]) (i : ℕ) : F[X] :=
  ∏ p ∈ (normalizedFactors f).toFinset with (normalizedFactors f).count p = i, p

/-- Unfolding `squarefreeFactor`. -/
theorem squarefreeFactor_def (f : F[X]) (i : ℕ) :
    squarefreeFactor f i =
      ∏ p ∈ (normalizedFactors f).toFinset with (normalizedFactors f).count p = i, p := by
  rw [squarefreeFactor]

/-- The squarefree factor of index `0` is `1`. -/
@[simp]
theorem squarefreeFactor_zero (f : F[X]) : squarefreeFactor f 0 = 1 := by
  rw [squarefreeFactor_def, Finset.prod_eq_one]
  intro p hp
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
  exact absurd hp.2 (Multiset.count_ne_zero.mpr hp.1)

/-- Each squarefree factor is monic. (von zur Gathen–Gerhard, Theorem 14.23, p. 396.) -/
theorem monic_squarefreeFactor (f : F[X]) (i : ℕ) : (squarefreeFactor f i).Monic := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [squarefreeFactor_def]
  rw [squarefreeFactor_def]
  refine monic_prod_of_monic _ _ fun p hp ↦ ?_
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
  exact ((Polynomial.mem_normalizedFactors_iff hf).mp hp.1).2.1

/-- Two distinct monic irreducible factors of a polynomial over a field are coprime. -/
theorem isCoprime_of_mem_normalizedFactors {f p q : F[X]} (hp : p ∈ normalizedFactors f)
    (hq : q ∈ normalizedFactors f) (hpq : p ≠ q) : IsCoprime p q := by
  have hf : f ≠ 0 := fun h ↦ by simp [h] at hp
  rw [Polynomial.mem_normalizedFactors_iff hf] at hp hq
  refine (hp.1.coprime_iff_not_dvd).mpr fun hdvd ↦ hpq ?_
  exact eq_of_monic_of_associated hp.2.1 hq.2.1 (hp.1.associated_of_dvd hq.1 hdvd)

/-- Each squarefree factor is squarefree. (von zur Gathen–Gerhard, Theorem 14.23, p. 396.) -/
theorem squarefree_squarefreeFactor (f : F[X]) (i : ℕ) : Squarefree (squarefreeFactor f i) := by
  rw [squarefreeFactor_def]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_) fun p hp ↦ ?_
  · simp only [Finset.coe_filter, Multiset.mem_toFinset, Set.mem_ofPred_eq] at hp hq
    exact (isCoprime_of_mem_normalizedFactors hp.1 hq.1 hpq).isRelPrime
  · simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
    exact (irreducible_of_normalized_factor p hp.1).squarefree

/-- Squarefree factors of distinct indices are coprime. (von zur Gathen–Gerhard, Theorem 14.23,
p. 396.) -/
theorem isCoprime_squarefreeFactor (f : F[X]) {i j : ℕ} (hij : i ≠ j) :
    IsCoprime (squarefreeFactor f i) (squarefreeFactor f j) := by
  rw [squarefreeFactor_def, squarefreeFactor_def]
  refine IsCoprime.prod_left fun p hp ↦ IsCoprime.prod_right fun q hq ↦ ?_
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp hq
  exact isCoprime_of_mem_normalizedFactors hp.1 hq.1 fun h ↦ hij (hp.2 ▸ hq.2 ▸ h ▸ rfl)

/-- The number of irreducible factors of `f`, counted with multiplicity, is at most `deg f`. -/
theorem card_normalizedFactors_le_natDegree (f : F[X]) :
    Multiset.card (normalizedFactors f) ≤ f.natDegree := by
  rw [← sum_natDegree_normalizedFactors]
  have := Multiset.card_nsmul_le_sum (s := (normalizedFactors f).map natDegree) (a := 1)
    fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
      exact (irreducible_of_normalized_factor p hp).natDegree_pos
  simpa using this

/-- The squarefree factors of `f` of index larger than `deg f` are `1`. -/
theorem squarefreeFactor_eq_one_of_natDegree_lt {f : F[X]} {i : ℕ}
    (hi : f.natDegree < i) : squarefreeFactor f i = 1 := by
  rw [squarefreeFactor_def, Finset.prod_eq_one]
  intro p hp
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
  have := (Multiset.count_le_card p _).trans (card_normalizedFactors_le_natDegree f)
  omega

/-- Regrouping by multiplicity: for every exponent function `e`,
`∏_{1 ≤ i ≤ deg f} gᵢ^(e i) = ∏_p p^(e (mult_p f))`, the product over the distinct monic
irreducible factors `p` of `f`. -/
theorem prod_squarefreeFactor_pow_eq (f : F[X]) (e : ℕ → ℕ) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ e i =
      ∏ p ∈ (normalizedFactors f).toFinset, p ^ e ((normalizedFactors f).count p) := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.Icc 1 f.natDegree)
    (g := fun p ↦ (normalizedFactors f).count p)]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [squarefreeFactor_def, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  · intro p hp
    rw [Multiset.mem_toFinset] at hp
    have := (Multiset.count_le_card p _).trans (card_normalizedFactors_le_natDegree f)
    have := Multiset.count_pos.mpr hp
    simp only [Finset.mem_Icc]
    omega

/-- The product of the squarefree factors of `f` is the radical of `f`, the product of its
distinct monic irreducible factors. -/
theorem prod_squarefreeFactor_eq_radical (f : F[X]) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i = radical f := by
  have h := prod_squarefreeFactor_pow_eq f fun _ ↦ 1
  simp only [pow_one] at h
  rw [h, radical, primeFactors]
  exact Finset.prod_congr (by congr; funext a b; exact Subsingleton.elim _ _) fun _ _ ↦ rfl

/-- **Existence of the squarefree decomposition.** A monic polynomial `f` over a field is
`f = ∏_{1 ≤ i ≤ deg f} gᵢⁱ` with `gᵢ` its squarefree factors. (von zur Gathen–Gerhard,
Theorem 14.23, p. 396; Winkler, §4.4, p. 102.) -/
theorem prod_squarefreeFactor_pow {f : F[X]} (hf : f.Monic) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ i = f := by
  conv_rhs => rw [← leadingCoeff_mul_prod_normalizedFactors f, hf.leadingCoeff, C_1, one_mul,
    Finset.prod_multiset_count]
  exact prod_squarefreeFactor_pow_eq f id

/-- The multiplicity of `p` in `∏_{k ∈ S} gₖᵏ` is `∑_{k ∈ S} k · mult_p(gₖ)`, if all `gₖ ≠ 0`. -/
theorem count_normalizedFactors_prod_pow (S : Finset ℕ) {g : ℕ → F[X]} (hg : ∀ k ∈ S, g k ≠ 0)
    (p : F[X]) :
    (normalizedFactors (∏ k ∈ S, g k ^ k)).count p =
      ∑ k ∈ S, k * (normalizedFactors (g k)).count p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hS : ∀ k ∈ S, g k ≠ 0 := fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert ha, normalizedFactors_mul (pow_ne_zero _ (hg a (by simp)))
      (Finset.prod_ne_zero_iff.mpr fun k hk ↦ pow_ne_zero _ (hS k hk)), Multiset.count_add,
      normalizedFactors_pow, Multiset.count_nsmul, ih hS, Finset.sum_insert ha]

/-- In a decomposition `f = ∏_{1 ≤ k ≤ m} gₖᵏ` into monic, squarefree, pairwise coprime `gₖ`, a
monic irreducible factor `p` of `gⱼ` has multiplicity exactly `j` in `f`. -/
theorem count_normalizedFactors_of_prod_pow_eq {f : F[X]} {m : ℕ} {g : ℕ → F[X]}
    (hmonic : ∀ i ∈ Finset.Icc 1 m, (g i).Monic)
    (hsq : ∀ i ∈ Finset.Icc 1 m, Squarefree (g i))
    (hcop : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i ≠ j → IsCoprime (g i) (g j))
    (hf : ∏ i ∈ Finset.Icc 1 m, g i ^ i = f) {p : F[X]} {j : ℕ} (hj : j ∈ Finset.Icc 1 m)
    (hp : p ∈ normalizedFactors (g j)) : (normalizedFactors f).count p = j := by
  rw [← hf, count_normalizedFactors_prod_pow _ fun k hk ↦ (hmonic k hk).ne_zero,
    Finset.sum_eq_single j]
  · rw [Multiset.count_eq_one_of_mem
      ((squarefree_iff_nodup_normalizedFactors (hmonic j hj).ne_zero).mp (hsq j hj)) hp, mul_one]
  · intro k hk hkj
    rw [Multiset.count_eq_zero.mpr, mul_zero]
    intro hpk
    have hu := (hcop k hk j hj hkj).isUnit_of_dvd' (dvd_of_mem_normalizedFactors hpk)
      (dvd_of_mem_normalizedFactors hp)
    exact (irreducible_of_normalized_factor p hp).not_isUnit hu
  · exact fun h ↦ absurd hj h

/-- **Uniqueness of the squarefree decomposition.** If `f = ∏_{1 ≤ i ≤ m} gᵢⁱ` with
`g₁, …, gₘ` monic, squarefree and pairwise coprime, then `gᵢ` is the `i`-th squarefree factor of
`f` for `1 ≤ i ≤ m`, and the squarefree factors of index `i > m` are `1`. (von zur
Gathen–Gerhard, Theorem 14.23, p. 396.) -/
theorem squarefreeFactor_eq_of_prod_pow_eq {f : F[X]} {m : ℕ} {g : ℕ → F[X]}
    (hmonic : ∀ i ∈ Finset.Icc 1 m, (g i).Monic)
    (hsq : ∀ i ∈ Finset.Icc 1 m, Squarefree (g i))
    (hcop : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i ≠ j → IsCoprime (g i) (g j))
    (hf : ∏ i ∈ Finset.Icc 1 m, g i ^ i = f) {i : ℕ} (hi : 1 ≤ i) :
    squarefreeFactor f i = if i ≤ m then g i else 1 := by
  have hcount : ∀ {p : F[X]} {j : ℕ}, j ∈ Finset.Icc 1 m → p ∈ normalizedFactors (g j) →
      (normalizedFactors f).count p = j := fun hj hp ↦
    count_normalizedFactors_of_prod_pow_eq hmonic hsq hcop hf hj hp
  have hne : ∀ k ∈ Finset.Icc 1 m, g k ≠ 0 := fun k hk ↦ (hmonic k hk).ne_zero
  have hex : ∀ p, (normalizedFactors f).count p ≠ 0 →
      ∃ k ∈ Finset.Icc 1 m, p ∈ normalizedFactors (g k) := fun p hp ↦ by
    rw [← hf, count_normalizedFactors_prod_pow _ hne] at hp
    obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact ⟨k, hk, Multiset.count_ne_zero.mp (right_ne_zero_of_mul hk0)⟩
  rw [squarefreeFactor_def]
  split_ifs with him
  · have him' : i ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hi, him⟩
    have hset : {p ∈ (normalizedFactors f).toFinset | (normalizedFactors f).count p = i} =
        (normalizedFactors (g i)).toFinset := by
      ext p
      simp only [Finset.mem_filter, Multiset.mem_toFinset]
      refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
      · obtain ⟨k, hk, hpk⟩ := hex p (by omega)
        rwa [← hp, hcount hk hpk]
      · have := hcount him' hp
        exact ⟨Multiset.count_ne_zero.mp (by omega), this⟩
    rw [hset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.Nodup.dedup ((squarefree_iff_nodup_normalizedFactors (hne i him')).mp
        (hsq i him')), Multiset.map_id']
    have := leadingCoeff_mul_prod_normalizedFactors (g i)
    rwa [(hmonic i him').leadingCoeff, C_1, one_mul] at this
  · refine Finset.prod_eq_one fun p hp ↦ ?_
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
    obtain ⟨k, hk, hpk⟩ := hex p (by omega)
    have := hcount hk hpk
    have := (Finset.mem_Icc.mp hk).2
    omega

/-- For monic `f`, the quotient of `f` by its radical is `∏_{1 ≤ i ≤ deg f} gᵢ^(i-1)`. -/
theorem prod_squarefreeFactor_pow_sub_one_eq_divRadical {f : F[X]} (hf : f.Monic) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) =
      EuclideanDomain.divRadical f := by
  refine EuclideanDomain.eq_divRadical ?_
  rw [← prod_squarefreeFactor_eq_radical, ← Finset.prod_mul_distrib]
  conv_rhs => rw [← prod_squarefreeFactor_pow hf]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]

omit [DecidableEq F] in
/-- If `ringChar F = 0` or `deg f < ringChar F`, then every `n` with `0 < n ≤ deg f` is nonzero
in `F`. -/
theorem natCast_ne_zero_of_le_natDegree {f : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) {n : ℕ} (hn0 : n ≠ 0)
    (hn : n ≤ f.natDegree) : (n : F) ≠ 0 := by
  rw [Ne, ringChar.spec]
  intro hdvd
  rcases hchar with h | h
  · rw [h, zero_dvd_iff] at hdvd
    exact hn0 hdvd
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    omega

omit [DecidableEq F] in
/-- An irreducible polynomial whose degree is nonzero in `F` is separable. -/
theorem separable_of_natCast_natDegree_ne_zero {p : F[X]} (hp : Irreducible p)
    (hd : (p.natDegree : F) ≠ 0) : p.Separable := by
  refine (separable_iff_derivative_ne_zero hp).mpr fun h0 ↦ ?_
  have hpos := hp.natDegree_pos
  have h := congrArg (fun q : F[X] ↦ q.coeff (p.natDegree - 1)) h0
  simp only [coeff_derivative, coeff_zero] at h
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos, coeff_natDegree, mul_eq_zero,
    leadingCoeff_eq_zero] at h
  exact h.elim hp.ne_zero hd

omit [DecidableEq F] in
/-- If `ringChar F = 0` or `deg f < ringChar F`, then every irreducible divisor of `f ≠ 0` is
separable. -/
theorem separable_of_irreducible_of_dvd {f p : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (hf : f ≠ 0) (hp : Irreducible p)
    (hpf : p ∣ f) : p.Separable :=
  separable_of_natCast_natDegree_ne_zero hp <| natCast_ne_zero_of_le_natDegree hchar
    hp.natDegree_pos.ne' (natDegree_le_of_dvd hpf hf)

/-- If `ringChar F = 0` or `deg f < ringChar F`, then each squarefree factor of `f` is
separable. Some hypothesis is needed: over `F = 𝔽_p(t)`, the polynomial `f = Xᵖ - t` is
irreducible, so `g₁ = f`, but `f' = 0`. -/
theorem separable_squarefreeFactor {f : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (i : ℕ) :
    (squarefreeFactor f i).Separable := by
  rw [squarefreeFactor_def]
  refine separable_prod' (fun p hp q hq hpq ↦ ?_) fun p hp ↦ ?_
  · simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp hq
    exact isCoprime_of_mem_normalizedFactors hp.1 hq.1 hpq
  · simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
    have hf : f ≠ 0 := fun h ↦ by simp [h] at hp
    exact separable_of_irreducible_of_dvd hchar hf (irreducible_of_normalized_factor p hp.1)
      (dvd_of_mem_normalizedFactors hp.1)

omit [DecidableEq F] in
/-- If `p` is irreducible and separable, `j` is nonzero in `F` and `f = pʲ h` with `p ∤ h`, then
`pʲ ∤ f'`: the multiplicity of `p` drops by exactly one under differentiation. Both hypotheses
are needed in characteristic `ℓ > 0`: `(Xˡ)' = 0` for `p = X`, `j = ℓ`, `h = 1`; and over
`𝔽_ℓ(t)`, `(Xˡ - t)' = 0` for the inseparable irreducible `p = Xˡ - t`, `j = 1`, `h = 1`. -/
theorem not_pow_dvd_derivative {p h : F[X]} (hp : Irreducible p) (hsep : p.Separable) {j : ℕ}
    (hj : (j : F) ≠ 0) (hph : ¬p ∣ h) : ¬p ^ j ∣ derivative (p ^ j * h) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by rcases j with _ | j <;> simp_all⟩
  intro hdvd
  rw [derivative_mul, derivative_pow_succ] at hdvd
  have h1 : p ^ (k + 1) ∣ C ((k : F) + 1) * p ^ k * derivative p * h :=
    (dvd_add_left (dvd_mul_right _ _)).mp hdvd
  have h1' : p ^ k * p ∣ p ^ k * (C ((k : F) + 1) * (derivative p * h)) := by
    rw [← pow_succ]
    convert h1 using 1
    ring
  have hu : IsUnit (C ((k : F) + 1)) := isUnit_C.mpr (by exact_mod_cast hj : (k : F) + 1 ≠ 0).isUnit
  rcases hp.prime.dvd_or_dvd ((hu.dvd_mul_left).mp
    ((mul_dvd_mul_iff_left (pow_ne_zero k hp.ne_zero)).mp h1')) with h2 | h2
  · exact hp.not_isUnit (((separable_def p).mp hsep).isUnit_of_dvd' dvd_rfl h2)
  · exact hph h2

/-- Let `f` be monic and `p` an irreducible divisor of the squarefree factor `gⱼ`. Then
`f = pʲ h` with `p ∤ h`. -/
theorem exists_eq_pow_mul_of_dvd_squarefreeFactor {f p : F[X]} (hf : f.Monic)
    (hp : Irreducible p) {j : ℕ} (hj : j ∈ Finset.Icc 1 f.natDegree)
    (hpj : p ∣ squarefreeFactor f j) : ∃ h, f = p ^ j * h ∧ ¬p ∣ h := by
  obtain ⟨r, hr⟩ := hpj
  have hpr : ¬p ∣ r := fun ⟨t, ht⟩ ↦ hp.not_isUnit
    (squarefree_squarefreeFactor f j p ⟨t, by rw [hr, ht, mul_assoc]⟩)
  refine ⟨r ^ j * ∏ i ∈ (Finset.Icc 1 f.natDegree).erase j, squarefreeFactor f i ^ i, ?_, ?_⟩
  · conv_lhs => rw [← prod_squarefreeFactor_pow hf, ← Finset.mul_prod_erase _ _ hj, hr]
    ring
  · intro hdvd
    rcases hp.prime.dvd_or_dvd hdvd with h1 | h1
    · exact hpr (hp.prime.dvd_of_dvd_pow h1)
    · obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h1
      have hij := (Finset.mem_erase.mp hi).1
      exact hp.not_isUnit ((isCoprime_squarefreeFactor f hij).isUnit_of_dvd'
        (hp.prime.dvd_of_dvd_pow hpi) (hr ▸ dvd_mul_right p r))

/-- **The gcd of `f` and `f'`.** If `ringChar F = 0` or `deg f < ringChar F` (in particular in
characteristic `0`, by `ringChar.eq_zero`), a monic `f` with squarefree factors `gᵢ` satisfies
`gcd(f, f') = ∏_{1 ≤ i ≤ deg f} gᵢ^(i-1)`. The hypothesis cannot be dropped: over `𝔽_ℓ`, the
polynomial `f = Xˡ` has `gcd(f, f') = Xˡ` but `∏ gᵢ^(i-1) = Xˡ⁻¹`. (von zur Gathen–Gerhard,
Theorem 14.20, p. 394, and Lemma 14.22, p. 395.) -/
theorem gcd_derivative_eq_prod_squarefreeFactor_pow {f : F[X]} (hf : f.Monic)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) :
    gcd f (derivative f) = ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) := by
  set u := ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) with hu_def
  have hu : u = EuclideanDomain.divRadical f := prod_squarefreeFactor_pow_sub_one_eq_divRadical hf
  have hf0 := hf.ne_zero
  have hu0 : u ≠ 0 := hu ▸ EuclideanDomain.divRadical_ne_zero hf0
  have hd0 : gcd f (derivative f) ≠ 0 := gcd_ne_zero_of_left hf0
  have hud : u ∣ gcd f (derivative f) := dvd_gcd (hu ▸ EuclideanDomain.divRadical_dvd_self f)
    (hu ▸ divRadical_dvd_derivative f)
  obtain ⟨e, he⟩ := hud
  have hfw : f = u * radical f := by
    rw [hu, mul_comm, EuclideanDomain.radical_mul_divRadical]
  have hew : e ∣ radical f := by
    rw [← mul_dvd_mul_iff_left hu0, ← he, ← hfw]
    exact gcd_dvd_left _ _
  have he_unit : IsUnit e := by
    by_contra hne
    obtain ⟨p, hp, hpe⟩ := WfDvdMonoid.exists_irreducible_factor hne
      (right_ne_zero_of_mul (he ▸ hd0))
    rw [← prod_squarefreeFactor_eq_radical] at hew
    obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hpe.trans hew)
    obtain ⟨h, hfh, hph⟩ := exists_eq_pow_mul_of_dvd_squarefreeFactor hf hp hj hpj
    have hj' := Finset.mem_Icc.mp hj
    refine not_pow_dvd_derivative hp
      (separable_of_irreducible_of_dvd hchar hf0 hp (hfh ▸ dvd_mul_of_dvd_left
        (dvd_pow_self p (by omega)) h))
      (natCast_ne_zero_of_le_natDegree hchar (by omega) hj'.2) hph (hfh ▸ ?_)
    have h1 : p ^ (j - 1) ∣ u :=
      (pow_dvd_pow_of_dvd hpj _).trans (Finset.dvd_prod_of_mem _ hj)
    have h2 : p ^ j ∣ u * e := by
      rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1, pow_succ]
      exact mul_dvd_mul h1 hpe
    exact h2.trans (he ▸ gcd_dvd_right _ _)
  refine eq_of_monic_of_associated ?_ (monic_prod_of_monic _ _ fun i _ ↦
    (monic_squarefreeFactor f i).pow _) ⟨he_unit.unit⁻¹, ?_⟩
  · rw [← normalize_gcd]
    exact monic_normalize hd0
  · rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]

/-- **The squarefree part.** If `ringChar F = 0` or `deg f < ringChar F`, a monic `f` satisfies
`f / gcd(f, f') = ∏_{1 ≤ i ≤ deg f} gᵢ`, the product of the distinct monic irreducible factors
of `f`. The hypothesis cannot be dropped: over `𝔽_ℓ`, `f = Xˡ` gives `f / gcd(f, f') = 1`.
(von zur Gathen–Gerhard, Theorem 14.20, p. 394.) -/
theorem div_gcd_derivative_eq_prod_squarefreeFactor {f : F[X]} (hf : f.Monic)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) :
    f / gcd f (derivative f) = ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i := by
  rw [gcd_derivative_eq_prod_squarefreeFactor_pow hf hchar,
    prod_squarefreeFactor_pow_sub_one_eq_divRadical hf,
    prod_squarefreeFactor_eq_radical]
  conv_lhs => arg 1; rw [← EuclideanDomain.divRadical_mul_radical (a := f)]
  exact mul_div_cancel_left₀ _ (EuclideanDomain.divRadical_ne_zero hf.ne_zero)

/-- The state of **Yun's algorithm**: `yunState f k = (vₖ₊₁, wₖ₊₁)`, where `u = gcd(f, f')`,
`v₁ = f / u`, `w₁ = f' / u`, and `vᵢ₊₁ = vᵢ / gᵢ`, `wᵢ₊₁ = (wᵢ - vᵢ') / gᵢ` with
`gᵢ = gcd(vᵢ, wᵢ - vᵢ')`. -/
noncomputable def yunState (f : F[X]) : ℕ → F[X] × F[X]
  | 0 => (f / gcd f (derivative f), derivative f / gcd f (derivative f))
  | k + 1 =>
    let p := yunState f k
    (p.1 / gcd p.1 (p.2 - derivative p.1),
      (p.2 - derivative p.1) / gcd p.1 (p.2 - derivative p.1))

/-- The polynomial `vᵢ` of Yun's algorithm, for `i ≥ 1`. -/
noncomputable def yunV (f : F[X]) (i : ℕ) : F[X] := (yunState f (i - 1)).1

/-- The polynomial `wᵢ` of Yun's algorithm, for `i ≥ 1`. -/
noncomputable def yunW (f : F[X]) (i : ℕ) : F[X] := (yunState f (i - 1)).2

/-- The factor `gᵢ = gcd(vᵢ, wᵢ - vᵢ')` computed by Yun's algorithm, for `i ≥ 1`. -/
noncomputable def yunFactor (f : F[X]) (i : ℕ) : F[X] :=
  gcd (yunV f i) (yunW f i - derivative (yunV f i))

/-- `v₁ = f / gcd(f, f')`. -/
theorem yunV_one (f : F[X]) : yunV f 1 = f / gcd f (derivative f) := by
  rw [yunV, Nat.sub_self, yunState]

/-- `w₁ = f' / gcd(f, f')`. -/
theorem yunW_one (f : F[X]) : yunW f 1 = derivative f / gcd f (derivative f) := by
  rw [yunW, Nat.sub_self, yunState]

/-- `gᵢ = gcd(vᵢ, wᵢ - vᵢ')`. -/
theorem yunFactor_def (f : F[X]) (i : ℕ) :
    yunFactor f i = gcd (yunV f i) (yunW f i - derivative (yunV f i)) := by
  rw [yunFactor]

/-- The recursion `vᵢ₊₁ = vᵢ / gᵢ` for `i ≥ 1`. -/
theorem yunV_succ (f : F[X]) {i : ℕ} (hi : 1 ≤ i) :
    yunV f (i + 1) = yunV f i / yunFactor f i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [yunV, Nat.add_sub_cancel, yunState, yunFactor_def, yunV, yunW, Nat.add_sub_cancel]

/-- The recursion `wᵢ₊₁ = (wᵢ - vᵢ') / gᵢ` for `i ≥ 1`. -/
theorem yunW_succ (f : F[X]) {i : ℕ} (hi : 1 ≤ i) :
    yunW f (i + 1) = (yunW f i - derivative (yunV f i)) / yunFactor f i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [yunW, Nat.add_sub_cancel, yunState, yunFactor_def, yunV, yunW, Nat.add_sub_cancel]

omit [DecidableEq F] in
/-- Lowering coefficients by one: if `c j ≥ 1` on `S`, then
`∑_{j ∈ S} c_j gⱼ' ∏_{k ≠ j} gₖ - (∏_{k ∈ S} gₖ)' = ∑_{j ∈ S} (c_j - 1) gⱼ' ∏_{k ≠ j} gₖ`. -/
theorem sum_natCast_mul_derivative_mul_prod_erase_sub (S : Finset ℕ) (g : ℕ → F[X]) (c : ℕ → ℕ)
    (hc : ∀ j ∈ S, 1 ≤ c j) :
    ∑ j ∈ S, (c j : F[X]) * derivative (g j) * ∏ k ∈ S.erase j, g k -
        derivative (∏ k ∈ S, g k) =
      ∑ j ∈ S, ((c j - 1 : ℕ) : F[X]) * derivative (g j) * ∏ k ∈ S.erase j, g k := by
  rw [derivative_prod_finset, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_sub (hc j hj), Nat.cast_one]
  ring

omit [DecidableEq F] in
/-- Splitting off the first factor of the sum `∑_{i ≤ j ≤ n} (j - i) gⱼ' ∏_{k ≠ j} gₖ`: its
term `j = i` vanishes and all other terms contain `gᵢ`. -/
theorem sum_Icc_mul_derivative_mul_prod_erase_eq (g : ℕ → F[X]) {i n : ℕ} (h : i ≤ n) :
    ∑ j ∈ Finset.Icc i n, ((j - i : ℕ) : F[X]) * derivative (g j) *
        ∏ k ∈ (Finset.Icc i n).erase j, g k =
      g i * ∑ j ∈ Finset.Icc (i + 1) n, ((j - i : ℕ) : F[X]) * derivative (g j) *
        ∏ k ∈ (Finset.Icc (i + 1) n).erase j, g k := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc h, Finset.sum_insert (by simp), Nat.sub_self,
    Nat.cast_zero, zero_mul, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := by simp at hj; omega
  rw [Finset.erase_insert_of_ne hij, Finset.prod_insert (by simp)]
  ring

/-- `∏_{i ≤ j ≤ deg f} gⱼ = gᵢ ∏_{i < j ≤ deg f} gⱼ` for the squarefree factors `gⱼ` of `f`. -/
theorem prod_Icc_squarefreeFactor_eq_mul (f : F[X]) (i : ℕ) :
    ∏ j ∈ Finset.Icc i f.natDegree, squarefreeFactor f j =
      squarefreeFactor f i * ∏ j ∈ Finset.Icc (i + 1) f.natDegree, squarefreeFactor f j := by
  rcases le_or_gt i f.natDegree with h | h
  · rw [← Finset.insert_Icc_add_one_left_eq_Icc h, Finset.prod_insert (by simp)]
  · simp [Finset.Icc_eq_empty_of_lt h, Finset.Icc_eq_empty_of_lt (h.trans (Nat.lt_succ_self i)),
      squarefreeFactor_eq_one_of_natDegree_lt h]

/-- `∑_{i ≤ j ≤ deg f} (j - i) gⱼ' ∏_{k ≠ j} gₖ = gᵢ ∑_{i < j ≤ deg f} (j - i) gⱼ' ∏_{k ≠ j} gₖ`
for the squarefree factors `gⱼ` of `f`. -/
theorem sum_Icc_squarefreeFactor_eq_mul (f : F[X]) (i : ℕ) :
    ∑ j ∈ Finset.Icc i f.natDegree, ((j - i : ℕ) : F[X]) * derivative (squarefreeFactor f j) *
        ∏ k ∈ (Finset.Icc i f.natDegree).erase j, squarefreeFactor f k =
      squarefreeFactor f i * ∑ j ∈ Finset.Icc (i + 1) f.natDegree, ((j - i : ℕ) : F[X]) *
        derivative (squarefreeFactor f j) *
          ∏ k ∈ (Finset.Icc (i + 1) f.natDegree).erase j, squarefreeFactor f k := by
  rcases le_or_gt i f.natDegree with h | h
  · exact sum_Icc_mul_derivative_mul_prod_erase_eq _ h
  · simp [Finset.Icc_eq_empty_of_lt h, Finset.Icc_eq_empty_of_lt (h.trans (Nat.lt_succ_self i))]

omit [DecidableEq F] in
/-- A natural number that is nonzero in `F` is a unit of `F[X]`. -/
theorem isUnit_natCast {n : ℕ} (hn : (n : F) ≠ 0) : IsUnit (n : F[X]) := by
  rw [← C_eq_natCast]
  exact isUnit_C.mpr hn.isUnit

/-- If `ringChar F = 0` or `deg f < ringChar F`, the product `∏_{i < j ≤ deg f} gⱼ` is coprime
to `∑_{i < j ≤ deg f} (j - i) gⱼ' ∏_{k ≠ j} gₖ`. The hypothesis cannot be dropped: over `𝔽₂`,
`f = X²(X + 1)` and `i = 0` give the product `X(X + 1)` and the sum `X`. -/
theorem isCoprime_prod_Icc_squarefreeFactor {f : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (i : ℕ) :
    IsCoprime (∏ j ∈ Finset.Icc (i + 1) f.natDegree, squarefreeFactor f j)
      (∑ j ∈ Finset.Icc (i + 1) f.natDegree, ((j - i : ℕ) : F[X]) *
        derivative (squarefreeFactor f j) *
          ∏ k ∈ (Finset.Icc (i + 1) f.natDegree).erase j, squarefreeFactor f k) := by
  refine IsCoprime.prod_left fun j hj ↦ isCoprime_of_prime_dvd
    (fun h ↦ (monic_squarefreeFactor f j).ne_zero h.1) fun p hp hpj hpT ↦ ?_
  have hij : i < j := by simp at hj; omega
  rw [← Finset.add_sum_erase _ _ hj] at hpT
  have hrest : p ∣ ∑ l ∈ (Finset.Icc (i + 1) f.natDegree).erase j, ((l - i : ℕ) : F[X]) *
      derivative (squarefreeFactor f l) *
        ∏ k ∈ (Finset.Icc (i + 1) f.natDegree).erase l, squarefreeFactor f k := by
    refine Finset.dvd_sum fun l hl ↦ dvd_mul_of_dvd_right (hpj.trans ?_) _
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1.symm, hj⟩)
  have hterm := (dvd_add_left hrest).mp hpT
  rcases hp.dvd_or_dvd hterm with h1 | h1
  · rcases hp.dvd_or_dvd h1 with h2 | h2
    · have hjf := (Finset.mem_Icc.mp hj).2
      exact hp.not_isUnit (isUnit_of_dvd_unit h2
        (isUnit_natCast (natCast_ne_zero_of_le_natDegree hchar (by omega) (by omega))))
    · have hsep := (separable_def _).mp (separable_squarefreeFactor hchar j)
      exact hp.not_isUnit (hsep.isUnit_of_dvd' hpj h2)
  · obtain ⟨k, hk, hpk⟩ := (hp.dvd_finsetProd_iff _).mp h1
    exact hp.not_isUnit ((isCoprime_squarefreeFactor f (Finset.mem_erase.mp hk).1).isUnit_of_dvd'
      hpk hpj)

/-- If `ringChar F = 0` or `deg f < ringChar F`, then
`gcd(∏_{i ≤ j ≤ deg f} gⱼ, ∑_{i ≤ j ≤ deg f} (j - i) gⱼ' ∏_{k ≠ j} gₖ)` is the squarefree
factor `gᵢ`. -/
theorem gcd_prod_Icc_squarefreeFactor {f : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (i : ℕ) :
    gcd (∏ j ∈ Finset.Icc i f.natDegree, squarefreeFactor f j)
      (∑ j ∈ Finset.Icc i f.natDegree, ((j - i : ℕ) : F[X]) * derivative (squarefreeFactor f j) *
        ∏ k ∈ (Finset.Icc i f.natDegree).erase j, squarefreeFactor f k) =
      squarefreeFactor f i := by
  rw [prod_Icc_squarefreeFactor_eq_mul, sum_Icc_squarefreeFactor_eq_mul, gcd_mul_left,
    (monic_squarefreeFactor f i).normalize_eq_self, ← normalize_gcd,
    normalize_eq_one.mpr ((gcd_isUnit_iff _ _).mpr (isCoprime_prod_Icc_squarefreeFactor hchar i)),
    mul_one]

/-- For monic `f` with squarefree factors `gⱼ`,
`f' = (∏_{1 ≤ j ≤ deg f} gⱼ^(j-1)) ∑_{1 ≤ j ≤ deg f} j gⱼ' ∏_{k ≠ j} gₖ`. -/
theorem derivative_eq_prod_squarefreeFactor_pow_mul {f : F[X]} (hf : f.Monic) :
    derivative f = (∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1)) *
      ∑ j ∈ Finset.Icc 1 f.natDegree, (j : F[X]) * derivative (squarefreeFactor f j) *
        ∏ k ∈ (Finset.Icc 1 f.natDegree).erase j, squarefreeFactor f k := by
  conv_lhs => rw [← prod_squarefreeFactor_pow hf]
  rw [derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hpow : ∏ k ∈ (Finset.Icc 1 f.natDegree).erase j, squarefreeFactor f k ^ k =
      (∏ k ∈ (Finset.Icc 1 f.natDegree).erase j, squarefreeFactor f k ^ (k - 1)) *
        ∏ k ∈ (Finset.Icc 1 f.natDegree).erase j, squarefreeFactor f k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).1
    rw [← pow_succ, Nat.sub_add_cancel this]
  rw [← Finset.mul_prod_erase _ _ hj, hpow, derivative_pow, C_eq_natCast]
  ring

/-- **Yun's invariants.** If `ringChar F = 0` or `deg f < ringChar F`, for monic `f` and `i ≥ 1`,
`vᵢ = ∏_{i ≤ j ≤ deg f} gⱼ` and `wᵢ - vᵢ' = ∑_{i ≤ j ≤ deg f} (j - i) gⱼ' ∏_{k ≠ j} gₖ`.
(von zur Gathen–Gerhard, Lemma 14.22, p. 395.) -/
theorem yun_invariants {f : F[X]} (hf : f.Monic)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) {i : ℕ} (hi : 1 ≤ i) :
    yunV f i = ∏ j ∈ Finset.Icc i f.natDegree, squarefreeFactor f j ∧
      yunW f i - derivative (yunV f i) =
        ∑ j ∈ Finset.Icc i f.natDegree, ((j - i : ℕ) : F[X]) *
          derivative (squarefreeFactor f j) *
            ∏ k ∈ (Finset.Icc i f.natDegree).erase j, squarefreeFactor f k := by
  induction i, hi using Nat.le_induction with
  | base =>
    have hV := div_gcd_derivative_eq_prod_squarefreeFactor hf hchar
    refine ⟨by rw [yunV_one, hV], ?_⟩
    have hu0 : ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (monic_squarefreeFactor f i).ne_zero
    have h := sum_natCast_mul_derivative_mul_prod_erase_sub (Finset.Icc 1 f.natDegree)
      (squarefreeFactor f) (fun j ↦ j) fun j hj ↦ (Finset.mem_Icc.mp hj).1
    rw [yunV_one, yunW_one, hV, gcd_derivative_eq_prod_squarefreeFactor_pow hf hchar]
    conv_lhs => arg 1; arg 1; rw [derivative_eq_prod_squarefreeFactor_pow_mul hf]
    rw [mul_div_cancel_left₀ _ hu0]
    exact h
  | succ i hi ih =>
    have hg := gcd_prod_Icc_squarefreeFactor hchar i
    rw [← ih.1, ← ih.2, ← yunFactor_def] at hg
    have hg0 := (monic_squarefreeFactor f i).ne_zero
    have hV : yunV f (i + 1) = ∏ j ∈ Finset.Icc (i + 1) f.natDegree, squarefreeFactor f j := by
      rw [yunV_succ f hi, hg, ih.1, prod_Icc_squarefreeFactor_eq_mul, mul_div_cancel_left₀ _ hg0]
    refine ⟨hV, ?_⟩
    have h := sum_natCast_mul_derivative_mul_prod_erase_sub (Finset.Icc (i + 1) f.natDegree)
      (squarefreeFactor f) (fun j ↦ j - i) fun j hj ↦ by simp at hj; omega
    simp only [Nat.sub_sub] at h
    rw [yunW_succ f hi, hg, ih.2, sum_Icc_squarefreeFactor_eq_mul, mul_div_cancel_left₀ _ hg0, hV]
    exact h

/-- **Yun's invariant for `vᵢ`.** If `ringChar F = 0` or `deg f < ringChar F`, for monic `f` and
`i ≥ 1`, `vᵢ = ∏_{i ≤ j ≤ deg f} gⱼ`; in particular `vᵢ = 1` exactly from the first index beyond
the largest multiplicity on. (von zur Gathen–Gerhard, Lemma 14.22, p. 395.) -/
theorem yunV_eq_prod_squarefreeFactor {f : F[X]} (hf : f.Monic)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) {i : ℕ} (hi : 1 ≤ i) :
    yunV f i = ∏ j ∈ Finset.Icc i f.natDegree, squarefreeFactor f j :=
  (yun_invariants hf hchar hi).1

/-- **Yun's invariant for `wᵢ - vᵢ'`.** If `ringChar F = 0` or `deg f < ringChar F`, for monic
`f` and `i ≥ 1`, `wᵢ - vᵢ' = ∑_{i ≤ j ≤ deg f} (j - i) gⱼ' ∏_{i ≤ k ≤ deg f, k ≠ j} gₖ`, that is,
`gᵢ (vᵢ / gᵢ) ∑_{j ≥ i} (j - i) gⱼ' / gⱼ` with denominators cleared. (von zur Gathen–Gerhard,
Lemma 14.22, p. 395.) -/
theorem yunW_sub_derivative_yunV {f : F[X]} (hf : f.Monic)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) {i : ℕ} (hi : 1 ≤ i) :
    yunW f i - derivative (yunV f i) =
      ∑ j ∈ Finset.Icc i f.natDegree, ((j - i : ℕ) : F[X]) * derivative (squarefreeFactor f j) *
        ∏ k ∈ (Finset.Icc i f.natDegree).erase j, squarefreeFactor f k :=
  (yun_invariants hf hchar hi).2

/-- **Correctness of Yun's algorithm.** If `ringChar F = 0` or `deg f < ringChar F` (in
particular in characteristic `0`), for monic `f` and `i ≥ 1`, the factor `gᵢ = gcd(vᵢ, wᵢ - vᵢ')`
computed by Yun's algorithm is the `i`-th squarefree factor of `f`. The hypothesis cannot be
dropped: over `𝔽_ℓ`, `f = Xˡ` has `f' = 0`, so `v₁ = 1` and every computed factor is `1`, while
`gₗ = X`. (von zur Gathen–Gerhard, Algorithm 14.21 and Theorem 14.23, pp. 395–396.) -/
theorem yunFactor_eq_squarefreeFactor {f : F[X]} (hf : f.Monic)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) {i : ℕ} (hi : 1 ≤ i) :
    yunFactor f i = squarefreeFactor f i := by
  rw [yunFactor_def, (yun_invariants hf hchar hi).2, (yun_invariants hf hchar hi).1,
    gcd_prod_Icc_squarefreeFactor hchar]

end Polynomial

end POLY
