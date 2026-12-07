/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Cyclotomic.CoefficientTable
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.PrimeCounting.Asymptotics
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Coefficients of cyclotomic polynomials

This file proves the classical results on the coefficients of the integer cyclotomic
polynomials `Φₙ = Polynomial.cyclotomic n ℤ` (synopsis item 8.6).

## Main results

* `POLY.Polynomial.coeff_cyclotomic_mul_mem` (Migotti): for distinct primes `p ≠ q` every
  coefficient of `Φ_{pq}` lies in `{-1, 0, 1}`.
* `POLY.Polynomial.coeff_cyclotomic_mem_of_card_odd_primeFactors_le_two`: the same for `Φₙ`
  whenever `n` has at most two odd prime factors.
* `POLY.Polynomial.coeff_cyclotomic_mem_of_lt_105`: all coefficients of `Φₙ` with `n < 105` lie
  in `{-1, 0, 1}`.
* `POLY.Polynomial.coeff_cyclotomic_105_seven`, `POLY.Polynomial.coeff_cyclotomic_105_forty_one`
  and `POLY.Polynomial.coeff_cyclotomic_105_mem`: `Φ₁₀₅` has the coefficient `-2` at `x⁷` and at
  `x⁴¹`, and all its other coefficients lie in `{-1, 0, 1}`.
* `POLY.Polynomial.coeff_cyclotomic_prod_max'_eq` (Schur): if `t` is odd and
  `p₁ < ⋯ < p_t` are primes with `p₁ + p₂ > p_t`, the coefficient of `x^{p_t}` in
  `Φ_{p₁⋯p_t}` is `1 - t`.
* `POLY.Polynomial.exists_primes_schur`: such primes exist for every odd `t ≥ 3`.
* `POLY.Polynomial.exists_lt_abs_coeff_cyclotomic`: the coefficients of the cyclotomic
  polynomials are unbounded.
* `POLY.Polynomial.exists_coeff_cyclotomic_eq` (Suzuki): every integer is a coefficient of some
  `Φₙ`.

Migotti's theorem follows from the identity `Φ_{pq} (x^{pq} - 1) = (x - 1) A B` with
`A = ∑_{a < q} x^{pa}`, `B = ∑_{b < p} x^{qb}`, whose product `A B` has all coefficients in
`{0, 1}`; since `deg Φ_{pq} < pq`, each coefficient of `Φ_{pq}` is a difference of two
coefficients of `A B`. The extension to `n` with at most two odd prime factors uses Mathlib's
`Polynomial.cyclotomic_expand_eq_cyclotomic` (`Φ_{np}(x) = Φₙ(x^p)` for `p ∣ n`) and
`Φ_{2n}(x) = Φₙ(-x)` for odd `n > 1` (`POLY.Polynomial.cyclotomic_two_mul_of_odd`).

Part (b) is proved by evaluation in the kernel of TauCeti's verified coefficient list
`TauCeti.cyclotomicCoeffs` (`TauCeti.ofCoeffList_reverse_cyclotomicCoeffs`); the evaluations are
in `POLY.Cyclotomic.CoefficientTable`. The primes for Schur's theorem are found in an interval
`(N, 2N]`, which contains arbitrarily many primes by TauCeti's consequence
`TauCeti.tendsto_primeCounting_mul_sub_mul_div` of the prime number theorem.

Schur's theorem is proved modulo `x^{M+1}` (`POLY.Polynomial.mk_cyclotomic_prod_mul`): adding
one prime at a time with Mathlib's `Polynomial.cyclotomic_expand_eq_cyclotomic_mul`, one finds
`Φ_{p₁⋯p_t} · (1 - x) ≡ 1 - x^{p₁} - ⋯ - x^{p_t}` for odd `t`, so the low coefficients of
`Φ_{p₁⋯p_t}` count primes (`POLY.Polynomial.coeff_cyclotomic_prod_eq`). Suzuki's theorem uses
the coefficients of `x^{p_t}` and `x^{p_t - 2}` in `Φ_{p₁⋯p_t}` and in `Φ_{2p₁⋯p_t}(x) =
Φ_{p₁⋯p_t}(-x)` (`POLY.Polynomial.cyclotomic_two_mul_of_odd`).

## References

* I. Stewart, *Galois Theory*, Exercises 21.10–21.12, p. 264.
* S. Lang, *Algebra*, p. 281 (the coefficient `-2` of `Φ₁₀₅`).
* N. Bourbaki, *Algebra II*, Chapter V, §11, Exercise 19, p. A.V.165 (Schur's theorem).
* V. V. Prasolov, *Polynomials*, §3.3.7, pp. 96–97 (Suzuki's theorem).
-/

public section

open Polynomial Filter Topology

namespace POLY

namespace Polynomial

/-- For distinct primes `p, q`: `Φ_{pq} (x^p - 1)(x^q - 1) = (x^{pq} - 1)(x - 1)`. -/
theorem cyclotomic_mul_mul_X_pow_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * ((X ^ p - 1) * (X ^ q - 1)) = (X ^ (p * q) - 1) * (X - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hqp : ¬ q ∣ p := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have h1 := cyclotomic_expand_eq_cyclotomic_mul hq hqp ℤ
  have h2 := congrArg (expand ℤ q) (cyclotomic_prime_mul_X_sub_one ℤ p)
  simp only [map_mul, map_sub, map_one, map_pow, expand_X, h1] at h2
  have h3 := cyclotomic_prime_mul_X_sub_one ℤ p
  rw [← pow_mul, mul_comm q p] at h2
  linear_combination (X - 1) * h2 - (cyclotomic (p * q) ℤ * (X ^ q - 1)) * h3

/-- For distinct primes `p, q`: `Φ_{pq} (x^{pq} - 1) = (x - 1) A B` with
`A = ∑_{a < q} x^{pa}` and `B = ∑_{b < p} x^{qb}`. -/
theorem cyclotomic_mul_mul_X_pow_sub_one' {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * (X ^ (p * q) - 1) =
      (X - 1) * ((∑ a ∈ Finset.range q, X ^ (p * a)) * ∑ b ∈ Finset.range p, X ^ (q * b)) := by
  have h := cyclotomic_mul_mul_X_pow_sub_one hp hq hpq
  have hA : (∑ a ∈ Finset.range q, (X : ℤ[X]) ^ (p * a)) * (X ^ p - 1) = X ^ (p * q) - 1 := by
    simp_rw [pow_mul]
    exact geom_sum_mul _ _
  have hB : (∑ b ∈ Finset.range p, (X : ℤ[X]) ^ (q * b)) * (X ^ q - 1) = X ^ (p * q) - 1 := by
    rw [mul_comm p q]
    simp_rw [pow_mul]
    exact geom_sum_mul _ _
  have hne : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) ≠ 0 := mul_ne_zero
    (X_pow_sub_C_ne_zero hp.pos 1) (X_pow_sub_C_ne_zero hq.pos 1)
  refine mul_right_cancel₀ hne ?_
  linear_combination (X ^ (p * q) - 1) * h - (X - 1) * (X ^ (p * q) - 1) * hB
    - (X - 1) * (X ^ q - 1) * (∑ b ∈ Finset.range p, (X : ℤ[X]) ^ (q * b)) * hA

/-- For distinct primes `p, q` every coefficient of `(∑_{a < q} x^{pa}) (∑_{b < p} x^{qb})` is
`0` or `1`: an integer has at most one representation `pa + qb` with `a < q` and `b < p`. -/
theorem coeff_sum_mul_sum_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    ((∑ a ∈ Finset.range q, (X : ℤ[X]) ^ (p * a)) *
      ∑ b ∈ Finset.range p, X ^ (q * b)).coeff n ∈ ({0, 1} : Set ℤ) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', finsetSum_coeff]
  simp only [← pow_add, coeff_X_pow]
  rw [Finset.sum_boole]
  have : (Finset.filter (fun x : ℕ × ℕ ↦ n = p * x.1 + q * x.2)
      (Finset.range q ×ˢ Finset.range p)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
    have hcop : IsCoprime (p : ℤ) q :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq)
    have hdvd : (p : ℤ) ∣ q * ((y.2 : ℤ) - x.2) := ⟨(x.1 : ℤ) - y.1, by
      have := congrArg (fun m : ℕ ↦ (m : ℤ)) (hx.2.symm.trans hy.2)
      push_cast at this
      linarith⟩
    have h2 : (y.2 : ℤ) - x.2 = 0 :=
      Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_left hdvd) (by
        rw [abs_lt]; constructor <;> lia)
    have hx2 : x.2 = y.2 := by lia
    have h1 : p * x.1 = p * y.1 := by
      rw [hx2] at hx
      lia
    have := Nat.eq_of_mul_eq_mul_left hp.pos h1
    exact Prod.ext this (by lia)
  interval_cases h : (Finset.filter (fun x : ℕ × ℕ ↦ n = p * x.1 + q * x.2)
      (Finset.range q ×ˢ Finset.range p)).card <;> simp

/-- **Migotti's theorem**: if `p` and `q` are distinct primes, every coefficient of the
cyclotomic polynomial `Φ_{pq}` lies in `{-1, 0, 1}`. See Stewart, *Galois Theory*,
Exercise 21.10, p. 264. -/
theorem coeff_cyclotomic_mul_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (i : ℕ) : (cyclotomic (p * q) ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  have hdeg : (cyclotomic (p * q) ℤ).natDegree < p * q := by
    rw [natDegree_cyclotomic, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq),
      Nat.totient_prime hp, Nat.totient_prime hq]
    have := hp.pos
    have := hq.pos
    exact Nat.mul_lt_mul'' (by lia) (by lia)
  rcases le_or_gt (p * q) i with hi | hi
  · simp [coeff_eq_zero_of_natDegree_lt (hdeg.trans_le hi)]
  have h := congrArg (fun f : ℤ[X] ↦ f.coeff i) (cyclotomic_mul_mul_X_pow_sub_one' hp hq hpq)
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', not_le.mpr hi, ↓reduceIte,
    sub_mul, one_mul, zero_sub] at h
  have hD := coeff_sum_mul_sum_mem hp hq hpq i
  rcases i with _ | i
  · rw [coeff_X_mul_zero] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD ⊢
    lia
  · rw [coeff_X_mul] at h
    have hD' := coeff_sum_mul_sum_mem hp hq hpq i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD hD' ⊢
    lia

/-- Substituting `-x` multiplies the coefficient of `x^k` by `(-1)^k`. -/
theorem coeff_comp_neg_X (f : ℤ[X]) (k : ℕ) : (f.comp (-X)).coeff k = (-1) ^ k * f.coeff k := by
  rw [show (-X : ℤ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, mul_comm]

/-- For odd `n > 1`, `Φ_{2n}(x) = Φₙ(-x)`. -/
theorem cyclotomic_two_mul_of_odd {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    cyclotomic (2 * n) ℤ = (cyclotomic n ℤ).comp (-X) := by
  have hn0 : 0 < n := by lia
  have hζ := Complex.isPrimitiveRoot_exp (2 * n) (by lia)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ))
  have hneg : ζ ^ n = -1 :=
    (hζ.pow (by lia) (by ring : 2 * n = n * 2)).eq_neg_one_of_two_right
  obtain ⟨m, rfl⟩ := hn
  have hprim : IsPrimitiveRoot (-ζ) (2 * m + 1) := by
    have h2 := hζ.pow (a := 2) (b := 2 * m + 1) (by lia) rfl
    have h3 := h2.pow_of_coprime (m + 1) (by
      rw [show 2 * m + 1 = (m + 1) + m by ring, Nat.coprime_self_add_right]
      simp)
    have h4 : (ζ ^ 2) ^ (m + 1) = -ζ := by
      rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, hneg, neg_one_mul]
    rwa [h4] at h3
  have hdvd : cyclotomic (2 * (2 * m + 1)) ℤ ∣ (cyclotomic (2 * m + 1) ℤ).comp (-X) := by
    rw [cyclotomic_eq_minpoly hζ (by lia)]
    refine minpoly.isIntegrallyClosed_dvd (hζ.isIntegral (by lia)) ?_
    rw [aeval_comp, aeval_neg, aeval_X, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (isRoot_cyclotomic_iff.mpr hprim)
  have hdeg : ((cyclotomic (2 * m + 1) ℤ).comp (-X)).natDegree = (2 * m + 1).totient := by
    rw [natDegree_comp, natDegree_cyclotomic]
    simp
  have heven : Even (2 * m + 1).totient := Nat.totient_even (by lia)
  have hmonic : ((cyclotomic (2 * m + 1) ℤ).comp (-X)).Monic := by
    have := (cyclotomic.monic (2 * m + 1) ℤ).neg_one_pow_natDegree_mul_comp_neg_X
    rwa [natDegree_cyclotomic, heven.neg_one_pow, one_mul] at this
  refine (eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic _ ℤ) hmonic hdvd ?_).symm
  rw [hdeg, natDegree_cyclotomic, Nat.totient_mul (by simp), Nat.totient_two, one_mul]

private lemma mem_of_neg_one_pow_mul {k : ℕ} {c : ℤ} (h : c ∈ ({-1, 0, 1} : Set ℤ)) :
    (-1) ^ k * c ∈ ({-1, 0, 1} : Set ℤ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases neg_one_pow_eq_or ℤ k with h' | h' <;> rw [h'] <;> lia

/-- Every coefficient of `Φ_p`, `p` prime, lies in `{-1, 0, 1}` (it is `0` or `1`). -/
theorem coeff_cyclotomic_prime_mem {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (cyclotomic p ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cyclotomic_prime, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> simp

/-- If `n` is squarefree with at most two prime factors, the coefficients of `Φₙ` lie in
`{-1, 0, 1}`. -/
private lemma coeff_cyclotomic_mem_of_squarefree {n : ℕ} (hsq : Squarefree n)
    (hn : n.primeFactors.card ≤ 2) (i : ℕ) :
    (cyclotomic n ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  interval_cases hc : n.primeFactors.card
  · obtain rfl : n = 1 := by
      have := hsq.ne_zero
      rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hc) with h | h <;> lia
    rw [cyclotomic_one, coeff_sub, coeff_X, coeff_one]
    split_ifs <;> simp_all
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hP := Nat.prime_of_mem_primeFactors (n := n) (p := p) (by rw [hp]; simp)
    rw [hp, Finset.prod_singleton] at hprod
    rw [← hprod]
    exact coeff_cyclotomic_prime_mem hP i
  · obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp hc
    have hP := Nat.prime_of_mem_primeFactors (n := n) (p := p) (by rw [hpq']; simp)
    have hQ := Nat.prime_of_mem_primeFactors (n := n) (p := q) (by rw [hpq']; simp)
    rw [hpq', Finset.prod_pair hpq] at hprod
    rw [← hprod]
    exact coeff_cyclotomic_mul_mem hP hQ hpq i

/-- If `n` has at most two odd prime factors, every coefficient of `Φₙ` lies in `{-1, 0, 1}`.
This follows from Migotti's theorem by the change-of-index rules. See Stewart, *Galois Theory*,
Exercises 21.10 and 21.11, p. 264. -/
theorem coeff_cyclotomic_mem_of_card_odd_primeFactors_le_two {n : ℕ}
    (hn : {p ∈ n.primeFactors | Odd p}.card ≤ 2) (i : ℕ) :
    (cyclotomic n ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [cyclotomic_zero, coeff_one]
    split_ifs <;> simp
  by_cases hsq : Squarefree n
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · have hm : Odd m := by
        refine Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp fun h2 ↦ ?_)
        have := hsq 2 (by rw [← two_mul]; exact mul_dvd_mul_left 2 h2)
        simp at this
      rcases Nat.lt_or_ge m 2 with hm1 | hm1
      · obtain rfl : m = 1 := by lia
        rw [cyclotomic_two, coeff_add, coeff_X, coeff_one]
        split_ifs <;> simp_all
      rw [← two_mul, cyclotomic_two_mul_of_odd hm (by lia), coeff_comp_neg_X]
      refine mem_of_neg_one_pow_mul (ih m (by lia) (le_trans (Finset.card_le_card ?_) hn) i)
      refine Finset.filter_subset_filter _ (Nat.primeFactors_mono ⟨2, by ring⟩ (by lia))
    · have hall : {p ∈ n.primeFactors | Odd p} = n.primeFactors := by
        refine Finset.filter_true_of_mem fun p hp ↦ ?_
        exact (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two fun h ↦ by
          have := Nat.dvd_of_mem_primeFactors hp
          rw [h] at this
          exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
      exact coeff_cyclotomic_mem_of_squarefree hsq (hall ▸ hn) i
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, m, hm⟩ := hsq
    have hpm : p ∣ p * m := dvd_mul_right p m
    have hm0 : 0 < p * m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hm; lia
      · exact Nat.mul_pos hp.pos h
    rw [hm, show p * p * m = p * m * p by ring, ← cyclotomic_expand_eq_cyclotomic hp hpm,
      coeff_expand hp.pos]
    split_ifs
    · refine ih (p * m) (by rw [hm]; nlinarith [hp.two_le]) ?_ _
      rwa [hm, show p * p * m = p * (p * m) by ring, Nat.primeFactors_mul hp.ne_zero hm0.ne',
        hp.primeFactors, Finset.union_eq_right.mpr] at hn
      exact Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0.ne'⟩)
    · simp

/-- For `n < 105` every coefficient of `Φₙ` lies in `{-1, 0, 1}`. (For `n = 0` this is the
convention `Φ₀ = 1`.) See Lang, *Algebra*, p. 281, and Stewart, *Galois Theory*,
Exercise 21.12, p. 264. -/
theorem coeff_cyclotomic_mem_of_lt_105 {n : ℕ} (hn : n < 105) (i : ℕ) :
    (cyclotomic n ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [coeff_cyclotomic_eq_getD]
  rcases lt_or_ge i (TauCeti.cyclotomicCoeffs n).reverse.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    simpa using forall_mem_cyclotomicCoeffs_of_lt_105 n hn _
      (List.mem_reverse.mp (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ h]
    simp

/-- The coefficient of `x⁷` in `Φ₁₀₅` is `-2`. See Lang, *Algebra*, p. 281. -/
theorem coeff_cyclotomic_105_seven : (cyclotomic 105 ℤ).coeff 7 = -2 := by
  rw [coeff_cyclotomic_eq_getD, cyclotomicCoeffs_105]
  rfl

/-- The coefficient of `x⁴¹` in `Φ₁₀₅` is `-2`. See Lang, *Algebra*, p. 281. -/
theorem coeff_cyclotomic_105_forty_one : (cyclotomic 105 ℤ).coeff 41 = -2 := by
  rw [coeff_cyclotomic_eq_getD, cyclotomicCoeffs_105]
  rfl

/-- Apart from the coefficients of `x⁷` and `x⁴¹`, every coefficient of `Φ₁₀₅` lies in
`{-1, 0, 1}`. See Lang, *Algebra*, p. 281. -/
theorem coeff_cyclotomic_105_mem {i : ℕ} (h₇ : i ≠ 7) (h₄₁ : i ≠ 41) :
    (cyclotomic 105 ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  have key : ∀ j < 49, j ≠ 7 → j ≠ 41 →
      (TauCeti.cyclotomicCoeffs 105).reverse.getD j 0 ∈ ({-1, 0, 1} : Finset ℤ) := by
    rw [cyclotomicCoeffs_105]
    decide
  rw [coeff_cyclotomic_eq_getD]
  rcases lt_or_ge i 49 with h | h
  · simpa using key i h h₇ h₄₁
  · rw [List.getD_eq_default _ _ (by simpa [cyclotomicCoeffs_105] using h)]
    simp

private lemma mk_X_pow_eq_zero {M e : ℕ} (he : M < e) :
    Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)}) (X ^ e) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow X he

private lemma mk_expand_eq {M p : ℕ} (hp : 0 < p) {f g : ℤ[X]}
    (h : Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)}) f =
      Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)}) g) :
    Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)}) (expand ℤ p f) =
      Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)}) (expand ℤ p g) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h ⊢
  have h2 := map_dvd (expand ℤ p) h
  rw [map_sub, map_pow, expand_X] at h2
  exact dvd_trans (pow_dvd_pow_of_dvd (dvd_pow_self X hp.ne') _) h2

/-- **Truncation of `Φ_{p₁⋯pₖ}`**: let `s` be a set of primes such that the sum of any two
distinct elements exceeds `M`, and let `S ⊆ s` be nonempty. Modulo `x^{M+1}`, writing
`σ = ∑_{q ∈ S} x^q`, the cyclotomic polynomial `Φ = Φ_{∏ S}` satisfies `Φ · (1 - x) ≡ 1 - σ`
when `|S|` is odd and `Φ · (1 - σ) ≡ 1 - x` when `|S|` is even. The proof is by induction on
`S` with `Φ_{mp} Φ_m = Φ_m(x^p)` for a prime `p ∤ m`. -/
theorem mk_cyclotomic_prod_mul {s : Finset ℕ} {M : ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hsum : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q) {S : Finset ℕ} (hS : S ⊆ s)
    (hne : S.Nonempty) :
    (Odd S.card → Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)})
        (cyclotomic (∏ p ∈ S, p) ℤ * (1 - X)) =
      Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)}) (1 - ∑ q ∈ S, X ^ q)) ∧
    (Even S.card → Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)})
        (cyclotomic (∏ p ∈ S, p) ℤ * (1 - ∑ q ∈ S, X ^ q)) =
      Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)}) (1 - X)) := by
  set π := Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (M + 1)}) with hπ
  induction hne using Finset.Nonempty.cons_induction with
  | singleton p =>
    have hp : Fact p.Prime := ⟨hs p (hS (Finset.mem_singleton_self p))⟩
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
    have := cyclotomic_prime_mul_X_sub_one ℤ p
    rw [Finset.prod_singleton, Finset.sum_singleton]
    congr 1
    linear_combination -this
  | cons p S hpS hSne ih =>
    rw [Finset.cons_subset] at hS
    have hp := hs p hS.1
    have hpm : ¬ p ∣ ∏ q ∈ S, q := by
      rw [hp.prime.dvd_finsetProd_iff]
      rintro ⟨q, hq, hpq⟩
      rw [(Nat.prime_dvd_prime_iff_eq hp (hs q (hS.2 hq)))] at hpq
      exact hpS (hpq ▸ hq)
    have key := congrArg π (cyclotomic_expand_eq_cyclotomic_mul hp hpm ℤ)
    have h4 : π X ^ p * ∑ q ∈ S, π X ^ q = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [← pow_add, ← map_pow]
      exact mk_X_pow_eq_zero (hsum p hS.1 q (hS.2 hq) (fun h ↦ hpS (h ▸ hq)))
    have h5 : ∑ q ∈ S, π X ^ (p * q) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have h1 := hsum p hS.1 q (hS.2 hq) (fun h ↦ hpS (h ▸ hq))
      have h2 := hp.two_le
      have h3 := (hs q (hS.2 hq)).two_le
      rw [← map_pow]
      exact mk_X_pow_eq_zero (by nlinarith)
    rw [Finset.prod_cons, Finset.sum_cons, Finset.card_cons, mul_comm p]
    simp only [map_mul, map_sub, map_one, map_add, map_sum, map_pow] at key ⊢
    rcases Nat.even_or_odd S.card with he | ho
    · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr he.add_one)⟩
      have h2 := (ih hS.2).2 he
      have h3 := mk_expand_eq (p := p) hp.pos h2
      simp only [map_mul, map_sub, map_one, map_sum, map_pow, expand_X, ← pow_mul,
        map_pow, ← hπ, h5] at h3 h2
      linear_combination -(1 - ∑ x ∈ S, π X ^ x) * key - π (cyclotomic ((∏ x ∈ S, x) * p) ℤ) * h2
        + (1 - ∑ x ∈ S, π X ^ x) * h3 + h4
    · refine ⟨fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ho.add_one), fun _ ↦ ?_⟩
      have h2 := (ih hS.2).1 ho
      have h3 := mk_expand_eq (p := p) hp.pos h2
      simp only [map_mul, map_sub, map_one, map_sum, map_pow, expand_X, ← pow_mul,
        map_pow, ← hπ, h5] at h3 h2
      linear_combination -(1 - π X ^ p) * (1 - π X) * key
        - π (cyclotomic ((∏ x ∈ S, x) * p) ℤ) * (1 - π X ^ p) * h2 + (1 - π X) * h3
        - π (cyclotomic ((∏ x ∈ S, x) * p) ℤ) * h4

/-- In the situation of Schur's theorem, the coefficients of `Φ_{∏ s}` up to `x^M` count primes:
if `s` is a set of an odd number of primes such that the sum of any two distinct elements exceeds
`M`, then for `k ≤ M` the coefficient of `x^k` in `Φ_{∏ s}` is `1 - #{q ∈ s | q ≤ k}`. -/
theorem coeff_cyclotomic_prod_eq {s : Finset ℕ} {M : ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hsum : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q) (hodd : Odd s.card) {k : ℕ} (hk : k ≤ M) :
    (cyclotomic (∏ p ∈ s, p) ℤ).coeff k = 1 - ∑ q ∈ s, if q ≤ k then 1 else 0 := by
  have hne : s.Nonempty := Finset.card_pos.mp hodd.pos
  have h := (mk_cyclotomic_prod_mul hs hsum subset_rfl hne).1 hodd
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have hc : ∀ j ≤ M, (cyclotomic (∏ p ∈ s, p) ℤ * (1 - X)).coeff j =
      (if j = 0 then 1 else 0) - ∑ q ∈ s, if j = q then 1 else 0 := by
    intro j hj
    have := h j (by lia)
    rw [coeff_sub, sub_eq_zero] at this
    rw [this, coeff_sub, coeff_one, finsetSum_coeff]
    simp only [coeff_X_pow]
  induction k with
  | zero =>
    have := hc 0 (Nat.zero_le _)
    simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_zero, sub_zero, ↓reduceIte] at this
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have := (hs q hq).two_le
    simp only [Nat.le_zero, eq_comm (a := 0)]
  | succ k ih =>
    have := hc (k + 1) hk
    simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X, ih (by lia),
      Nat.add_one_ne_zero, ↓reduceIte, zero_sub] at this
    rw [sub_eq_iff_eq_add] at this
    have hsplit : ∑ q ∈ s, (if q ≤ k + 1 then (1 : ℤ) else 0) =
        ∑ q ∈ s, ((if k + 1 = q then 1 else 0) + if q ≤ k then 1 else 0) :=
      Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> lia
    rw [this, hsplit, Finset.sum_add_distrib]
    ring

/-- **Schur's theorem**: let `s` be a set of `t` primes, `t` odd, such that the sum of any
two distinct elements of `s` exceeds its largest element `p_t` (equivalently `p₁ + p₂ > p_t`
for the two smallest elements `p₁ < p₂`). Then the coefficient of `x^{p_t}` in the cyclotomic
polynomial `Φ_{p₁⋯p_t}` is `1 - t`. See Bourbaki, *Algebra II*, Chapter V, §11, Exercise 19,
p. A.V.165, and Prasolov, *Polynomials*, §3.3.7, pp. 96–97. -/
theorem coeff_cyclotomic_prod_max'_eq {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hodd : Odd s.card) (hne : s.Nonempty)
    (hsum : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → s.max' hne < p + p') :
    (cyclotomic (∏ p ∈ s, p) ℤ).coeff (s.max' hne) = 1 - s.card := by
  rw [coeff_cyclotomic_prod_eq hs hsum hodd le_rfl, Finset.card_eq_sum_ones, Nat.cast_sum,
    Nat.cast_one]
  congr 1
  exact Finset.sum_congr rfl fun q hq ↦ by simp [s.le_max' q hq]

/-- For every odd `t ≥ 3` there are `t` primes `p₁ < ⋯ < p_t` with `p₁ + p₂ > p_t`, in the
form required by Schur's theorem: the sum of any two distinct ones exceeds the largest.
See Bourbaki, *Algebra II*, Chapter V, §11, Exercise 19, p. A.V.165. -/
theorem exists_primes_schur {t : ℕ} (ht : 3 ≤ t) :
    ∃ (s : Finset ℕ) (hne : s.Nonempty), s.card = t ∧ (∀ p ∈ s, p.Prime) ∧
      ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → s.max' hne < p + p' := by
  have hlim : Tendsto (fun x : ℝ ↦ ((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) -
      Nat.primeCounting ⌊x⌋₊) / (x / Real.log x)) atTop (𝓝 (2 - 1)) := by
    simpa only [one_mul] using TauCeti.tendsto_primeCounting_mul_sub_mul_div (a := 1) (b := 2)
      (by norm_num) (by norm_num)
  have hinf : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) -
      Nat.primeCounting ⌊x⌋₊) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop (by norm_num) hlim
      TauCeti.Real.tendsto_div_log_atTop).congr' ?_
    filter_upwards [TauCeti.Real.tendsto_div_log_atTop.eventually_gt_atTop 0] with x hx
    exact div_mul_cancel₀ _ hx.ne'
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hinf.eventually_ge_atTop (t : ℝ))
  set N := ⌈max X 0⌉₊
  have hN := hX N ((le_max_left _ _).trans (Nat.le_ceil _))
  rw [show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
    Nat.floor_natCast] at hN
  have hsub : Nat.primesLE N ⊆ Nat.primesLE (2 * N) := Nat.primesLE_mono (by lia)
  have hcard : t ≤ (Nat.primesLE (2 * N) \ Nat.primesLE N).card := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
    have hmono := Nat.monotone_primeCounting (show N ≤ 2 * N by lia)
    rw [← Nat.cast_sub hmono] at hN
    exact_mod_cast hN
  obtain ⟨s, hs, hst⟩ := Finset.exists_subset_card_eq hcard
  have hne : s.Nonempty := Finset.card_pos.mp (by lia)
  have hmem : ∀ p ∈ s, N < p ∧ p ≤ 2 * N ∧ p.Prime := fun p hp ↦ by
    have := hs hp
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, not_and] at this
    exact ⟨by by_contra h; exact this.2 (by lia) this.1.2, this.1.1, this.1.2⟩
  refine ⟨s, hne, hst, fun p hp ↦ (hmem p hp).2.2, fun p hp p' hp' _ ↦ ?_⟩
  have h1 := (hmem _ (s.max'_mem hne)).2.1
  have h2 := (hmem p hp).1
  have h3 := (hmem p' hp').1
  lia

private theorem two_notMem_of_schur {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (h3 : 3 ≤ s.card)
    (hne : s.Nonempty) (hsum : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → s.max' hne < p + p') : 2 ∉ s := by
  intro h2
  have hM := s.max'_mem hne
  obtain ⟨q, hq, hq2, hqM⟩ : ∃ q ∈ s, q ≠ 2 ∧ q ≠ s.max' hne := by
    by_contra! H
    have : s ⊆ {2, s.max' hne} := fun q hq ↦ by
      by_cases hq2 : q = 2
      · simp [hq2]
      · simp [H q hq hq2]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    lia
  have hqle := s.le_max' q hq
  have hq2' := (hs q hq).two_le
  have hlt := hsum 2 h2 q hq (Ne.symm hq2)
  rcases (hs q hq).eq_two_or_odd' with h | ⟨a, ha⟩
  · exact hq2 h
  rcases (hs _ hM).eq_two_or_odd' with h | ⟨b, hb⟩
  · lia
  · lia

private theorem le_max'_sub_two_of_schur {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (h3 : 3 ≤ s.card)
    (hne : s.Nonempty) (hsum : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → s.max' hne < p + p') {q : ℕ}
    (hq : q ∈ s) (hqM : q ≠ s.max' hne) : q ≤ s.max' hne - 2 := by
  have h2 := two_notMem_of_schur hs h3 hne hsum
  have hqle := s.le_max' q hq
  rcases (hs q hq).eq_two_or_odd' with h | ⟨a, ha⟩
  · exact absurd (h ▸ hq) h2
  rcases (hs _ (s.max'_mem hne)).eq_two_or_odd' with h | ⟨b, hb⟩
  · exact absurd (h ▸ s.max'_mem hne) h2
  · lia

/-- For every odd `t ≥ 3`, each of `1 - t`, `2 - t`, `t - 1`, `t - 2` is a coefficient of some
cyclotomic polynomial: the coefficients of `x^{p_t}` and `x^{p_t - 2}` in `Φ_{p₁⋯p_t}` and in
`Φ_{2p₁⋯p_t}` for primes as in `POLY.Polynomial.exists_primes_schur`. -/
theorem exists_coeff_cyclotomic_of_odd {t : ℕ} (ht : 3 ≤ t) (hodd : Odd t) :
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = 1 - t) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = 2 - t) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = t - 1) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = t - 2) := by
  obtain ⟨s, hne, rfl, hs, hsum⟩ := exists_primes_schur ht
  have hM := s.max'_mem hne
  have h2 := two_notMem_of_schur hs ht hne hsum
  have hMo : Odd (s.max' hne) := ((hs _ hM).eq_two_or_odd').resolve_left
    (fun h ↦ h2 (h ▸ hM))
  have hM3 : 3 ≤ s.max' hne := by
    have := (hs _ hM).two_le
    rcases hMo with ⟨a, ha⟩
    lia
  have hn : ¬ 2 ∣ ∏ p ∈ s, p := by
    rw [Nat.prime_two.prime.dvd_finsetProd_iff]
    rintro ⟨q, hq, h2q⟩
    exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs q hq)).mp h2q ▸ hq)
  have hn0 : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp ↦ (hs p hp).pos
  have hn1 : 1 < ∏ p ∈ s, p := lt_of_lt_of_le (by lia)
    (Nat.le_of_dvd hn0 (Finset.dvd_prod_of_mem _ hM))
  have hnodd : Odd (∏ p ∈ s, p) := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hn)
  have c1 := coeff_cyclotomic_prod_max'_eq hs hodd hne hsum
  have c2 : (cyclotomic (∏ p ∈ s, p) ℤ).coeff (s.max' hne - 2) = 2 - s.card := by
    rw [coeff_cyclotomic_prod_eq hs hsum hodd (Nat.sub_le _ _)]
    have : ∑ q ∈ s, (if q ≤ s.max' hne - 2 then (1 : ℤ) else 0) =
        ∑ q ∈ s, (1 - if s.max' hne = q then 1 else 0) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      by_cases hqM : q = s.max' hne
      · have : ¬ s.max' hne ≤ s.max' hne - 2 := by lia
        simp [hqM, this]
      · have := le_max'_sub_two_of_schur hs ht hne hsum hq hqM
        simp [this, Ne.symm hqM]
    rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [hM, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hneg := cyclotomic_two_mul_of_odd hnodd hn1
  refine ⟨⟨_, _, hn0, c1⟩, ⟨_, _, hn0, c2⟩, ⟨2 * ∏ p ∈ s, p, s.max' hne, by lia, ?_⟩,
    ⟨2 * ∏ p ∈ s, p, s.max' hne - 2, by lia, ?_⟩⟩
  · rw [hneg, coeff_comp_neg_X, c1, hMo.neg_one_pow]
    ring
  · have : Odd (s.max' hne - 2) := by
      rcases hMo with ⟨a, ha⟩
      exact ⟨a - 1, by lia⟩
    rw [hneg, coeff_comp_neg_X, c2, this.neg_one_pow]
    ring

/-- **Suzuki's theorem**: every integer is a coefficient of some cyclotomic polynomial `Φₙ`
with `n ≥ 1`. See Prasolov, *Polynomials*, §3.3.7, pp. 96–97. -/
theorem exists_coeff_cyclotomic_eq (z : ℤ) :
    ∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = z := by
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rcases Nat.lt_or_ge u 2 with hu | hu
    · interval_cases u
      · exact ⟨1, 2, one_pos, by simp [coeff_X, coeff_one]⟩
      · exact ⟨1, 1, one_pos, by simp [coeff_X, coeff_one]⟩
    rcases Nat.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
    · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 1) (by lia)
        ⟨a, by lia⟩).2.2.1
      exact ⟨n, i, hn, by rw [h]; push_cast; ring⟩
    · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 2) (by lia)
        ⟨a + 1, by lia⟩).2.2.2
      exact ⟨n, i, hn, by rw [h]; push_cast; ring⟩
  · rcases Nat.eq_zero_or_pos u with rfl | hu
    · exact ⟨1, 2, one_pos, by simp [coeff_X, coeff_one]⟩
    rcases Nat.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
    · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 1) (by lia)
        ⟨a, by lia⟩).1
      exact ⟨n, i, hn, by rw [h]; push_cast; ring⟩
    · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 2) (by lia)
        ⟨a + 1, by lia⟩).2.1
      exact ⟨n, i, hn, by rw [h]; push_cast; ring⟩

/-- The coefficients of the cyclotomic polynomials are unbounded: for every bound `B` some
coefficient of some `Φₙ` exceeds `B` in absolute value. See Bourbaki, *Algebra II*, Chapter V,
§11, Exercise 19, p. A.V.165. -/
theorem exists_lt_abs_coeff_cyclotomic (B : ℕ) :
    ∃ n i : ℕ, (B : ℤ) < |(cyclotomic n ℤ).coeff i| := by
  obtain ⟨n, i, -, h⟩ := exists_coeff_cyclotomic_eq (B + 1)
  exact ⟨n, i, by rw [h, abs_of_nonneg (by positivity)]; lia⟩

end Polynomial

end POLY
