/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Computable

/-!
# Coefficients of cyclotomic polynomials

This file states the classical results on the coefficients of the integer cyclotomic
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
* `POLY.Polynomial.coeff_cyclotomic_prod_max'_eq` (Schur): if `t ≥ 3` is odd and
  `p₁ < ⋯ < p_t` are primes with `p₁ + p₂ > p_t`, the coefficient of `x^{p_t}` in
  `Φ_{p₁⋯p_t}` is `1 - t`.
* `POLY.Polynomial.exists_primes_schur`: such primes exist for every odd `t ≥ 3`.
* `POLY.Polynomial.exists_lt_abs_coeff_cyclotomic`: the coefficients of the cyclotomic
  polynomials are unbounded.
* `POLY.Polynomial.exists_coeff_cyclotomic_eq` (Suzuki): every integer is a coefficient of some
  `Φₙ`.

Part (b) is proved by evaluation in the kernel of TauCeti's verified coefficient list
`TauCeti.cyclotomicCoeffs` (`TauCeti.ofCoeffList_reverse_cyclotomicCoeffs`).

## References

* I. Stewart, *Galois Theory*, Exercises 21.10–21.12, p. 264.
* S. Lang, *Algebra*, p. 281 (the coefficient `-2` of `Φ₁₀₅`).
* N. Bourbaki, *Algebra II*, Chapter V, §11, Exercise 19, p. A.V.165 (Schur's theorem).
* V. V. Prasolov, *Polynomials*, §3.3.7, pp. 96–97 (Suzuki's theorem).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- **Migotti's theorem**: if `p` and `q` are distinct primes, every coefficient of the
cyclotomic polynomial `Φ_{pq}` lies in `{-1, 0, 1}`. See Stewart, *Galois Theory*,
Exercise 21.10, p. 264. -/
theorem coeff_cyclotomic_mul_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (i : ℕ) : (cyclotomic (p * q) ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  sorry

/-- If `n` has at most two odd prime factors, every coefficient of `Φₙ` lies in `{-1, 0, 1}`.
This follows from Migotti's theorem by the change-of-index rules. See Stewart, *Galois Theory*,
Exercises 21.10 and 21.11, p. 264. -/
theorem coeff_cyclotomic_mem_of_card_odd_primeFactors_le_two {n : ℕ}
    (hn : {p ∈ n.primeFactors | Odd p}.card ≤ 2) (i : ℕ) :
    (cyclotomic n ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  sorry

/-- The coefficients of `Φₙ` read off TauCeti's computed coefficient list
`TauCeti.cyclotomicCoeffs n`, which lists them from the leading one down. -/
theorem coeff_cyclotomic_eq_getD (n i : ℕ) :
    (cyclotomic n ℤ).coeff i = (TauCeti.cyclotomicCoeffs n).reverse.getD i 0 := by
  rw [← TauCeti.ofCoeffList_reverse_cyclotomicCoeffs, coeff_ofCoeffList]

set_option maxRecDepth 100000 in
/-- The coefficients of `Φ₁₀₅`, from `x⁴⁸` down to `x⁰`, computed in the kernel. -/
theorem cyclotomicCoeffs_105 : TauCeti.cyclotomicCoeffs 105 =
    [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0,
      -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- For `n < 105` every entry of TauCeti's coefficient list of `Φₙ` is `-1`, `0` or `1`; this is
checked by evaluation in the kernel. -/
theorem forall_mem_cyclotomicCoeffs_of_lt_105 :
    ∀ n < 105, ∀ x ∈ TauCeti.cyclotomicCoeffs n, x = -1 ∨ x = 0 ∨ x = 1 := by
  decide +kernel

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

/-- **Schur's theorem**: let `s` be a set of `t` primes, `t ≥ 3` odd, such that the sum of any
two distinct elements of `s` exceeds its largest element `p_t` (equivalently `p₁ + p₂ > p_t`
for the two smallest elements `p₁ < p₂`). Then the coefficient of `x^{p_t}` in the cyclotomic
polynomial `Φ_{p₁⋯p_t}` is `1 - t`. See Bourbaki, *Algebra II*, Chapter V, §11, Exercise 19,
p. A.V.165, and Prasolov, *Polynomials*, §3.3.7, pp. 96–97. -/
theorem coeff_cyclotomic_prod_max'_eq {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hodd : Odd s.card) (h3 : 3 ≤ s.card) (hne : s.Nonempty)
    (hsum : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → s.max' hne < p + p') :
    (cyclotomic (∏ p ∈ s, p) ℤ).coeff (s.max' hne) = 1 - s.card := by
  sorry

/-- For every odd `t ≥ 3` there are `t` primes `p₁ < ⋯ < p_t` with `p₁ + p₂ > p_t`, in the
form required by Schur's theorem: the sum of any two distinct ones exceeds the largest.
See Bourbaki, *Algebra II*, Chapter V, §11, Exercise 19, p. A.V.165. -/
theorem exists_primes_schur {t : ℕ} (ht : 3 ≤ t) :
    ∃ (s : Finset ℕ) (hne : s.Nonempty), s.card = t ∧ (∀ p ∈ s, p.Prime) ∧
      ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → s.max' hne < p + p' := by
  sorry

/-- **Suzuki's theorem**: every integer is a coefficient of some cyclotomic polynomial `Φₙ`
with `n ≥ 1`. See Prasolov, *Polynomials*, §3.3.7, pp. 96–97. -/
theorem exists_coeff_cyclotomic_eq (z : ℤ) :
    ∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = z := by
  sorry

/-- The coefficients of the cyclotomic polynomials are unbounded: for every bound `B` some
coefficient of some `Φₙ` exceeds `B` in absolute value. See Bourbaki, *Algebra II*, Chapter V,
§11, Exercise 19, p. A.V.165. -/
theorem exists_lt_abs_coeff_cyclotomic (B : ℕ) :
    ∃ n i : ℕ, (B : ℤ) < |(cyclotomic n ℤ).coeff i| := by
  obtain ⟨n, i, -, h⟩ := exists_coeff_cyclotomic_eq (B + 1)
  exact ⟨n, i, by rw [h, abs_of_nonneg (by positivity)]; lia⟩

end Polynomial

end POLY
