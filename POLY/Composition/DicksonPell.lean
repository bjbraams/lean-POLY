/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Dickson

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import POLY.Composition.Descent
import POLY.Composition.DicksonFactor

/-!
# The polynomial Pell equation `P² - (x² - 4) Q² = 4`

Over a field of characteristic different from `2`, the solutions of the polynomial Pell equation
`P² - (x² - 4) Q² = 4` with `P` of degree `n ≥ 1` are `P = ± Dₙ(x, 1)`, the Dickson polynomials
(Schinzel, §1.4, Lemma 4, in the normalization used in §1.5).

The proof passes to an algebraic closure and substitutes `x = t + 1/t`. Then
`x² - 4 = (t - 1/t)²` and the equation factors as
`(A + B)(A - B) = 4 t ^ (2n)` with the polynomials `A = tⁿ P(t + 1/t)` and
`B = tⁿ⁻¹ (t² - 1) Q(t + 1/t)` in `t`. Both factors divide a power of `t`, hence are monomials,
and comparing the constant and leading coefficients of `A` gives `A = ±(1 + t ^ (2n))`, that is
`P(t + 1/t) = ±(tⁿ + t⁻ⁿ) = ±Dₙ(t + 1/t, 1)`.

## Main definitions

* `POLY.Polynomial.recip n p`: the polynomial `tⁿ p(t + 1/t)` in `t`, for `deg p ≤ n`.

## Main results

* `POLY.Polynomial.eq_C_mul_dickson_of_sq_sub_mul_sq`: the solutions of the Pell equation.
* `POLY.Polynomial.exists_dickson_of_sq_sub_C_eq`: the Pell equation
  `u² - d² = α² (x - η₁)(x - η₂) Q²` with `η₁ ≠ η₂`, reduced to the normalized form by an affine
  change of variable.
* `POLY.Polynomial.exists_eq_dickson_of_sub_C_mul_sub_C_eq`: the Pell equation
  `(Q - q₁)(Q - q₂) = (x - ξ₁)(x - ξ₂) S²` with `q₁ ≠ q₂`, `ξ₁ ≠ ξ₂`, with the explicit linear
  changes of variable.
* `POLY.Polynomial.exists_dickson_of_sub_C_eq`: a polynomial with two critical values `c₁, c₂`
  and `f - cᵢ = α (x - ηᵢ) Gᵢ²` is a Dickson polynomial up to linear changes.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemma 4, and §1.5, proof of Lemma 3, p. 54.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The polynomial `tⁿ p(t + 1/t)` in `t`, for `p` of degree at most `n`. -/
noncomputable def recip (n : ℕ) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X ^ 2 + 1) ^ k * X ^ (n - k)

/-- The constant coefficient of `tⁿ p(t + 1/t)` is the coefficient of `xⁿ` in `p`. -/
theorem coeff_recip_zero (n : ℕ) (p : R[X]) : (recip n p).coeff 0 = p.coeff n := by
  rw [coeff_zero_eq_eval_zero, recip, eval_finsetSum, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    rw [Finset.mem_range] at hk
    simp [zero_pow (by omega : n - k ≠ 0)]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

/-- The coefficient of `t ^ (2n)` in `tⁿ p(t + 1/t)` is the coefficient of `xⁿ` in `p`. -/
theorem coeff_recip_two_mul [Nontrivial R] (n : ℕ) (p : R[X]) :
    (recip n p).coeff (2 * n) = p.coeff n := by
  have hmon : ∀ k, ((X ^ 2 + 1 : R[X]) ^ k).Monic ∧ ((X ^ 2 + 1 : R[X]) ^ k).natDegree = 2 * k :=
    fun k ↦ by
      have hm : (X ^ 2 + C 1 : R[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
      rw [C_1] at hm
      refine ⟨hm.pow k, ?_⟩
      rw [hm.natDegree_pow, ← C_1, natDegree_X_pow_add_C, mul_comm]
  rw [recip, finsetSum_coeff, Finset.sum_eq_single n]
  · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul, ← (hmon n).2, (hmon n).1.coeff_natDegree,
      mul_one]
  · intro k hk hkn
    rw [Finset.mem_range] at hk
    refine coeff_eq_zero_of_natDegree_lt ?_
    refine (natDegree_mul_le.trans
      (add_le_add (natDegree_C_mul_le _ _) (natDegree_X_pow_le _))).trans_lt ?_
    rw [(hmon k).2]
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

end CommRing

section Field

variable {K : Type*} [Field K]

/-- `tⁿ p(t + 1/t)` evaluated at `t ≠ 0`. -/
theorem eval_recip {t : K} (ht : t ≠ 0) {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) :
    (recip n p).eval t = t ^ n * p.eval (t + t⁻¹) := by
  rw [recip, eval_finsetSum, eval_eq_sum_range' (n := n + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h1 : t ^ 2 + 1 = (t + t⁻¹) * t := by field_simp
  have h2 : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, h1, h2, mul_pow]
  ring

/-- A divisor of `Xᴺ` over a field is a monomial `c Xⁱ` with `c ≠ 0` and `i ≤ N`. -/
theorem exists_eq_C_mul_X_pow_of_dvd {q : K[X]} {N : ℕ} (hq : q ∣ X ^ N) :
    ∃ c : K, c ≠ 0 ∧ ∃ i ≤ N, q = C c * X ^ i := by
  obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow prime_X N).1 hq
  have hu' : IsUnit (↑u⁻¹ : K[X]) := Units.isUnit _
  have hc := eq_C_of_degree_eq_zero (isUnit_iff_degree_eq_zero.1 hu')
  refine ⟨(↑u⁻¹ : K[X]).coeff 0, fun h0 ↦ hu'.ne_zero (by rw [hc, h0, map_zero]), i, hi, ?_⟩
  rw [← hc, ← hu, mul_comm, Units.mul_inv_cancel_right]

/-- If `2 A = c + d X ^ (2n)` with `c d = 4`, and the constant and top coefficients of `A` both
equal `ℓ`, then `ℓ² = 1` and `A = ℓ (1 + X ^ (2n))`. -/
theorem eq_of_two_mul_eq (h2 : (2 : K) ≠ 0) {A : K[X]} {c d ℓ : K} {N : ℕ} (hN : N ≠ 0)
    (hcd : c * d = 4) (hA : 2 * A = C c + C d * X ^ N) (h0 : A.coeff 0 = ℓ)
    (hN' : A.coeff N = ℓ) : ℓ ^ 2 = 1 ∧ A = C ℓ * (1 + X ^ N) := by
  have e0 := congrArg (fun p : K[X] ↦ p.coeff 0) hA
  have eN := congrArg (fun p : K[X] ↦ p.coeff N) hA
  simp only [coeff_ofNat_mul, h0, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_C, ↓reduceIte, mul_coeff_zero, coeff_X_pow, Ne.symm hN, mul_zero, add_zero, hN', hN,
    coeff_C_mul, mul_one, zero_add] at e0 eN
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    linear_combination (2 * ℓ) * e0 + c * eN + hcd
  · have hC2 : (C 2 : K[X]) ≠ 0 := C_ne_zero.2 h2
    apply mul_left_cancel₀ hC2
    rw [← C_ofNat] at hA
    rw [hA, ← e0, ← eN]
    simp only [map_mul]
    ring

/-- The polynomial Pell equation over an algebraically closed field: the substitution
`x = t + 1/t` needs a root `t` of `t² - x t + 1` for every `x`. -/
private theorem eq_C_mul_dickson_of_sq_sub_mul_sq_of_isAlgClosed [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {P R : K[X]} {n : ℕ} (hn : n ≠ 0) (hP : P.natDegree = n)
    (hR : R.natDegree ≤ n - 1) (h : P ^ 2 - (X ^ 2 - C 4) * R ^ 2 = C 4) :
    ∃ ε : K, ε ^ 2 = 1 ∧ P = C ε * dickson 1 1 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hR
  have h4 : (4 : K) ≠ 0 := by
    have h22 : (2 : K) * 2 = 4 := by norm_num
    exact h22 ▸ mul_ne_zero h2 h2
  set A := recip (m + 1) P
  set B := (X ^ 2 - 1) * recip m R
  have hAt : ∀ t : K, t ≠ 0 → A.eval t = t ^ (m + 1) * P.eval (t + t⁻¹) :=
    fun t ht ↦ eval_recip ht hP.le
  have hAB : (A - B) * (A + B) = C 4 * X ^ (2 * (m + 1)) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : K)).infinite_compl.mono ?_)
    intro t ht
    have ht0 : t ≠ 0 := ht
    have hs := congrArg (eval (t + t⁻¹)) h
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hs
    have hs' : ((t + t⁻¹) ^ 2 - 4) * t ^ 2 = (t ^ 2 - 1) ^ 2 := by
      field_simp
      ring
    simp only [Set.mem_ofPred_eq, eval_mul, eval_sub, eval_add, hAt t ht0, B, eval_recip ht0 hR,
      eval_pow, eval_X, eval_one, eval_C]
    linear_combination t ^ (2 * m + 2) * hs + (t ^ (2 * m) * R.eval (t + t⁻¹) ^ 2) * hs'
  have hdvd : A - B ∣ X ^ (2 * (m + 1)) := ⟨C 4⁻¹ * (A + B), by
    rw [mul_left_comm, hAB, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h4, C_1, one_mul]⟩
  obtain ⟨c, hc, i, hi, hci⟩ := exists_eq_C_mul_X_pow_of_dvd hdvd
  have hplus : A + B = C (4 / c) * X ^ (2 * (m + 1) - i) := by
    refine mul_left_cancel₀ (a := A - B) ?_ ?_
    · rw [hci]
      exact mul_ne_zero (C_ne_zero.2 hc) (pow_ne_zero _ X_ne_zero)
    · rw [hAB, hci, mul_mul_mul_comm, ← C_mul, ← pow_add, Nat.add_sub_cancel' hi,
        mul_div_cancel₀ _ hc]
  have h2A : 2 * A = (A - B) + (A + B) := by ring
  rw [hci, hplus] at h2A
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP; omega
  have hc0 : A.coeff 0 = P.leadingCoeff := by rw [coeff_recip_zero, leadingCoeff, hP]
  have hcN : A.coeff (2 * (m + 1)) = P.leadingCoeff := by
    rw [coeff_recip_two_mul, leadingCoeff, hP]
  obtain ⟨hℓ, hAℓ⟩ : P.leadingCoeff ^ 2 = 1 ∧ A = C P.leadingCoeff * (1 + X ^ (2 * (m + 1))) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine eq_of_two_mul_eq h2 (by omega) (mul_div_cancel₀ _ hc) ?_ hc0 hcN
      rw [h2A, pow_zero, mul_one, Nat.sub_zero]
    rcases hi.eq_or_lt with rfl | hiN
    · refine eq_of_two_mul_eq h2 (by omega) (div_mul_cancel₀ _ hc) ?_ hc0 hcN
      rw [h2A, Nat.sub_self, pow_zero, mul_one, add_comm]
    · have e0 := congrArg (fun p : K[X] ↦ p.coeff 0) h2A
      have hi1 : 0 ≠ i := by omega
      have hi2 : 0 ≠ 2 * (m + 1) - i := by omega
      simp only [coeff_ofNat_mul, hc0, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        mul_coeff_zero, coeff_C, ↓reduceIte, coeff_X_pow, hi1, mul_zero, hi2, add_zero,
        mul_eq_zero, h2, leadingCoeff_eq_zero, false_or] at e0
      exact absurd e0 hP0
  refine ⟨P.leadingCoeff, hℓ, funext fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 4) two_pos
  set t := (x + s) / 2
  have ht : t ^ 2 - x * t + 1 = 0 := by
    simp only [t]
    field_simp
    linear_combination hs
  clear_value t
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0] at ht; norm_num at ht
  have hx : x = t + t⁻¹ := by
    field_simp
    linear_combination -ht
  rw [hx, eval_mul, eval_C, dickson_one_eval_add_of_mul_eq (mul_inv_cancel₀ ht0)]
  refine mul_left_cancel₀ (pow_ne_zero (m + 1) ht0) ?_
  rw [← hAt t ht0, hAℓ]
  simp only [eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X]
  have h1 : t ^ (m + 1) * t⁻¹ ^ (m + 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
  linear_combination (-P.leadingCoeff) * h1

/-- **The polynomial Pell equation** (Schinzel, §1.4, Lemma 4). Over a field of characteristic
different from `2`, if `P² - (x² - 4) R² = 4` with `deg P = n ≥ 1` and `deg R ≤ n - 1`, then
`P = ε Dₙ(x, 1)` with `ε² = 1`, that is, `ε = ±1`. -/
theorem eq_C_mul_dickson_of_sq_sub_mul_sq (h2 : (2 : K) ≠ 0) {P R : K[X]} {n : ℕ} (hn : n ≠ 0)
    (hP : P.natDegree = n) (hR : R.natDegree ≤ n - 1)
    (h : P ^ 2 - (X ^ 2 - C 4) * R ^ 2 = C 4) :
    ∃ ε : K, ε ^ 2 = 1 ∧ P = C ε * dickson 1 1 n := by
  set φ := algebraMap K (AlgebraicClosure K)
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := by
    rw [← map_ofNat φ 2]
    exact (map_ne_zero φ).2 h2
  have h' : (P.map φ) ^ 2 - (X ^ 2 - C 4) * (R.map φ) ^ 2 = C 4 := by
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_ofNat,
      Polynomial.map_ofNat] using congrArg (Polynomial.map φ) h
  obtain ⟨ε, hε, hPε⟩ := eq_C_mul_dickson_of_sq_sub_mul_sq_of_isAlgClosed h2' hn
    (P := P.map φ) (R := R.map φ) (by rwa [natDegree_map]) (natDegree_map_le.trans hR) h'
  have key : ∀ η : K, η ^ 2 = 1 → φ η = ε → ∃ ε : K, ε ^ 2 = 1 ∧ P = C ε * dickson 1 1 n :=
    fun η hη he ↦ ⟨η, hη, Polynomial.map_injective φ φ.injective (by
      rw [hPε, ← he, Polynomial.map_mul, map_C, map_dickson, map_one])⟩
  rcases mul_self_eq_one_iff.mp ((sq ε).symm.trans hε) with rfl | rfl
  · exact key 1 (one_pow 2) (map_one φ)
  · exact key (-1) (by ring) (by rw [map_neg, map_one])

/-- If `u² - W² = e` with `e ≠ 0` a constant, then `u` is constant (for `2 ≠ 0`). -/
theorem natDegree_eq_zero_of_sq_sub_sq_eq_C (h2 : (2 : K) ≠ 0) {u W : K[X]} {e : K} (he : e ≠ 0)
    (h : u ^ 2 - W ^ 2 = C e) : u.natDegree = 0 := by
  have hW : (u - W) * (u + W) = C e := by linear_combination h
  have hne : (u - W) * (u + W) ≠ 0 := by
    rw [hW]
    exact C_ne_zero.2 he
  have hdeg := congrArg natDegree hW
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), natDegree_C] at hdeg
  have h2u : u = C 2⁻¹ * ((u - W) + (u + W)) := by
    have hsum : (u - W) + (u + W) = C 2 * u := by rw [C_ofNat]; ring
    rw [hsum, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h2, C_1, one_mul]
  rw [h2u]
  refine Nat.eq_zero_of_le_zero ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans ?_))
  omega

/-- **The Pell equation with two distinct simple roots.** Over an algebraically closed field of
characteristic different from `2`, if `u² - d² = α² (x - η₁)(x - η₂) Q²` with `d ≠ 0`, `η₁ ≠ η₂`,
`deg u = n ≥ 1` and `deg Q ≤ n - 1`, then `u = α' Dₙ(x + b, a)` with `α' ≠ 0`. The proof moves
`η₁, η₂` to `2, -2` by an affine change of variable and applies
`POLY.Polynomial.eq_C_mul_dickson_of_sq_sub_mul_sq`. -/
theorem exists_dickson_of_sq_sub_C_eq [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {u Q : K[X]}
    {α d η₁ η₂ : K} (hn : u.natDegree ≠ 0) (hd : d ≠ 0) (hη : η₁ ≠ η₂)
    (hQ : Q.natDegree ≤ u.natDegree - 1)
    (key : u ^ 2 - C (d ^ 2) = C (α ^ 2) * ((X - C η₁) * (X - C η₂)) * Q ^ 2) :
    ∃ α' a b : K, α' ≠ 0 ∧ u = C α' * (dickson 1 a u.natDegree).comp (X + C b) := by
  set n := u.natDegree
  have h4 : (4 : K) ≠ 0 := by
    have h22 : (2 : K) * 2 = 4 := by norm_num
    exact h22 ▸ mul_ne_zero h2 h2
  set l := (η₁ - η₂) / 4
  set b := (η₁ + η₂) / 2
  have hl : l ≠ 0 := div_ne_zero (sub_ne_zero.2 hη) h4
  set q := C l * X + C b
  have hq : q.natDegree = 1 := natDegree_linear hl
  have key' : ∀ x : K, (u.comp q).eval x ^ 2 - d ^ 2 =
      α ^ 2 * l ^ 2 * (x ^ 2 - 4) * (Q.comp q).eval x ^ 2 := by
    intro x
    have := congrArg (eval (l * x + b)) key
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X] at this
    have hx : q.eval x = l * x + b := by simp [q]
    rw [eval_comp, eval_comp, hx, this]
    generalize eval (l * x + b) Q = v
    simp only [l, b]
    field_simp
    ring
  set P := C (2 / d) * u.comp q
  set R := C (2 * α * l / d) * Q.comp q
  have hPell : P ^ 2 - (X ^ 2 - C 4) * R ^ 2 = C 4 := by
    refine funext fun x ↦ ?_
    simp only [P, R, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    have := key' x
    field_simp
    linear_combination 4 * this
  have hP : P.natDegree = n := by
    rw [natDegree_C_mul (div_ne_zero h2 hd), natDegree_comp, hq, mul_one]
  have hR : R.natDegree ≤ n - 1 :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_comp, hq, mul_one]; exact hQ)
  obtain ⟨ε, hε, hPε⟩ := eq_C_mul_dickson_of_sq_sub_mul_sq h2 hn hP hR hPell
  have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε; norm_num at hε
  -- undo the change of variable
  have hD : (dickson 1 (1 : K) n).comp (C l⁻¹ * X) = C (l⁻¹ ^ n) * dickson 1 (l ^ 2) n := by
    have := dickson_one_comp_C_mul_X l⁻¹ (l ^ 2) n
    rwa [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hl)] at this
  have hqq : q.comp ((C l⁻¹ * X).comp (X + C (-b))) = X := by
    simp only [q, add_comp, mul_comp, C_comp, X_comp, C_neg]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
    ring
  have huq : u.comp q = C (d / 2 * ε) * dickson 1 1 n := by
    have h1 : d / 2 * (2 / d) = 1 := by field_simp
    rw [map_mul, mul_assoc, ← hPε, ← mul_assoc, ← C_mul, h1, C_1, one_mul]
  refine ⟨d / 2 * ε * l⁻¹ ^ n, l ^ 2, -b,
    mul_ne_zero (mul_ne_zero (div_ne_zero hd h2) hε0) (pow_ne_zero _ (inv_ne_zero hl)), ?_⟩
  conv_lhs => rw [← comp_X (p := u), ← hqq, ← comp_assoc]
  rw [huq, mul_comp, C_comp, ← comp_assoc, hD, mul_comp, C_comp, ← mul_assoc, ← C_mul]

/-- The Pell equation `(Q - (c + d))(Q - (c - d)) = (x - (b + 2l))(x - (b - 2l)) S²` for
nonconstant `Q`, with `d ≠ 0` and `l ≠ 0`: `Q = ε (d/2) Dₙ((x - b)/l, 1) + c` with `ε = ±1`. -/
private theorem exists_eq_dickson_of_sub_C_mul_sub_C_eq_of_natDegree_ne_zero (h2 : (2 : K) ≠ 0)
    {Q S : K[X]} {c d b l : K} (hd : d ≠ 0) (hl : l ≠ 0) (hn : Q.natDegree ≠ 0)
    (h : (Q - C (c + d)) * (Q - C (c - d)) = (X - C (b + 2 * l)) * (X - C (b - 2 * l)) * S ^ 2) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      Q = (C (ε * d / 2) * X + C c).comp
        ((dickson 1 (1 : K) Q.natDegree).comp (C l⁻¹ * (X - C b))) := by
  have hq : (C l * X + C b).natDegree = 1 := natDegree_linear hl
  have hQ1 : (Q - C (c + d)).natDegree = Q.natDegree := natDegree_sub_C
  have hQ2 : (Q - C (c - d)).natDegree = Q.natDegree := natDegree_sub_C
  have hQ1' : Q - C (c + d) ≠ 0 := fun h0 ↦ hn (by rw [← hQ1, h0, natDegree_zero])
  have hQ2' : Q - C (c - d) ≠ 0 := fun h0 ↦ hn (by rw [← hQ2, h0, natDegree_zero])
  have hS : S ≠ 0 := by
    intro hS0
    rw [hS0, zero_pow two_ne_zero, mul_zero] at h
    exact mul_ne_zero hQ1' hQ2' h
  have hdeg := congrArg natDegree h
  rw [natDegree_mul hQ1' hQ2', hQ1, hQ2,
    natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (pow_ne_zero 2 hS),
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C,
    natDegree_pow] at hdeg
  have hdi : (C d : K[X]) * C d⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hd, C_1]
  have hPell : (C (2 * d⁻¹) * (Q - C c).comp (C l * X + C b)) ^ 2 -
      (X ^ 2 - C 4) * (C (2 * l * d⁻¹) * S.comp (C l * X + C b)) ^ 2 = C 4 := by
    have key := congrArg (fun p ↦ p.comp (C l * X + C b)) h
    simp only [sub_comp, mul_comp, pow_comp, C_comp, X_comp] at key
    simp only [C_add, C_sub, C_mul, C_ofNat] at key
    simp only [sub_comp, C_comp, C_mul, C_ofNat]
    linear_combination (4 * C d⁻¹ ^ 2) * key + 4 * (C d * C d⁻¹ + 1) * hdi
  have hP : (C (2 * d⁻¹) * (Q - C c).comp (C l * X + C b)).natDegree = Q.natDegree := by
    rw [natDegree_C_mul (mul_ne_zero h2 (inv_ne_zero hd)), natDegree_comp, hq, mul_one,
      natDegree_sub_C]
  have hR : (C (2 * l * d⁻¹) * S.comp (C l * X + C b)).natDegree ≤ Q.natDegree - 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp, hq, mul_one]
    omega
  obtain ⟨ε, hε, hPε⟩ := eq_C_mul_dickson_of_sq_sub_mul_sq h2 hn hP hR hPell
  refine ⟨ε, mul_self_eq_one_iff.mp ((sq ε).symm.trans hε), ?_⟩
  have hqq : (C l * X + C b).comp (C l⁻¹ * (X - C b)) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul, sub_add_cancel]
  have h1 := congrArg (fun p ↦ p.comp (C l⁻¹ * (X - C b))) hPε
  simp only [mul_comp, C_comp, comp_assoc, hqq, comp_X] at h1
  have h3 : Q - C c =
      C (ε * d / 2) * (dickson 1 (1 : K) Q.natDegree).comp (C l⁻¹ * (X - C b)) := by
    have e : C (d / 2) * (C (2 * d⁻¹) * (Q - C c)) = Q - C c := by
      rw [← mul_assoc, ← C_mul, show d / 2 * (2 * d⁻¹) = 1 by field_simp, C_1, one_mul]
    rw [← e, h1, ← mul_assoc, ← C_mul, show d / 2 * ε = ε * d / 2 by ring]
  simp only [add_comp, mul_comp, C_comp, X_comp]
  rw [← h3, sub_add_cancel]

/-- The Pell equation `(Q - q₁)(Q - q₂) = (x - ξ₁)(x - ξ₂) S²` for constant `Q`: then `S = 0`
and `Q` is `q₁` or `q₂`, which is the formula of the nonconstant case with `D₀ = 2`. -/
private theorem exists_eq_dickson_of_sub_C_mul_sub_C_eq_of_natDegree_eq_zero (h2 : (2 : K) ≠ 0)
    {Q S : K[X]} {q₁ q₂ ξ₁ ξ₂ : K} (hn : Q.natDegree = 0)
    (h : (Q - C q₁) * (Q - C q₂) = (X - C ξ₁) * (X - C ξ₂) * S ^ 2) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      Q = (C (ε * (q₁ - q₂) / 4) * X + C ((q₁ + q₂) / 2)).comp
        ((dickson 1 (1 : K) Q.natDegree).comp
          (C (4 / (ξ₁ - ξ₂)) * (X - C ((ξ₁ + ξ₂) / 2)))) := by
  have h4 : (4 : K) ≠ 0 := by
    have h22 : (2 : K) * 2 = 4 := by norm_num
    exact h22 ▸ mul_ne_zero h2 h2
  have hQ := eq_C_of_natDegree_eq_zero hn
  have hD0 : dickson 1 (1 : K) 0 = C 2 := by
    rw [dickson_zero, Nat.cast_one, C_ofNat]
    norm_num
  rw [hQ, ← C_sub, ← C_sub, ← C_mul] at h
  have hS : S = 0 := by
    by_contra hS
    have hdeg := congrArg natDegree h
    rw [natDegree_C,
      natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (pow_ne_zero 2 hS),
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
      natDegree_X_sub_C] at hdeg
    omega
  rw [hS, zero_pow two_ne_zero, mul_zero, C_eq_zero] at h
  rw [hn, hD0]
  simp only [C_comp, add_comp, mul_comp, X_comp]
  rcases mul_eq_zero.1 h with h1 | h1
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hQ, sub_eq_zero.1 h1, ← C_mul, ← C_add]
    congr 1
    field_simp
    ring
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hQ, sub_eq_zero.1 h1, ← C_mul, ← C_add]
    congr 1
    field_simp
    ring

/-- **The Pell equation with two distinct values and two distinct simple roots.** Over a field of
characteristic different from `2`, if `(Q - q₁)(Q - q₂) = (x - ξ₁)(x - ξ₂) S²` with `q₁ ≠ q₂`
and `ξ₁ ≠ ξ₂`, then `Q = λ ∘ Dₙ(x, 1) ∘ μ` with `n = deg Q`,
`λ = ε (q₁ - q₂)/4 · x + (q₁ + q₂)/2`, `ε = ±1`, and
`μ = 4 (x - (ξ₁ + ξ₂)/2) / (ξ₁ - ξ₂)`. For constant `Q` this says that `Q` is `q₁` or `q₂`
(Schinzel, §1.4, Lemma 4). -/
theorem exists_eq_dickson_of_sub_C_mul_sub_C_eq (h2 : (2 : K) ≠ 0) {Q S : K[X]}
    {q₁ q₂ ξ₁ ξ₂ : K} (hq : q₁ ≠ q₂) (hξ : ξ₁ ≠ ξ₂)
    (h : (Q - C q₁) * (Q - C q₂) = (X - C ξ₁) * (X - C ξ₂) * S ^ 2) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      Q = (C (ε * (q₁ - q₂) / 4) * X + C ((q₁ + q₂) / 2)).comp
        ((dickson 1 (1 : K) Q.natDegree).comp
          (C (4 / (ξ₁ - ξ₂)) * (X - C ((ξ₁ + ξ₂) / 2)))) := by
  by_cases hn : Q.natDegree = 0
  · exact exists_eq_dickson_of_sub_C_mul_sub_C_eq_of_natDegree_eq_zero h2 hn h
  have h4 : (4 : K) ≠ 0 := by
    have h22 : (2 : K) * 2 = 4 := by norm_num
    exact h22 ▸ mul_ne_zero h2 h2
  have e1 : (q₁ + q₂) / 2 + (q₁ - q₂) / 2 = q₁ := by field_simp; ring
  have e2 : (q₁ + q₂) / 2 - (q₁ - q₂) / 2 = q₂ := by field_simp; ring
  have e3 : (ξ₁ + ξ₂) / 2 + 2 * ((ξ₁ - ξ₂) / 4) = ξ₁ := by field_simp; ring
  have e4 : (ξ₁ + ξ₂) / 2 - 2 * ((ξ₁ - ξ₂) / 4) = ξ₂ := by field_simp; ring
  obtain ⟨ε, hε, hQ⟩ := exists_eq_dickson_of_sub_C_mul_sub_C_eq_of_natDegree_ne_zero h2
    (c := (q₁ + q₂) / 2) (b := (ξ₁ + ξ₂) / 2) (div_ne_zero (sub_ne_zero.2 hq) h2)
    (div_ne_zero (sub_ne_zero.2 hξ) h4) hn (S := S) (by rwa [e1, e2, e3, e4])
  refine ⟨ε, hε, ?_⟩
  have e5 : ε * (q₁ - q₂) / 4 = ε * ((q₁ - q₂) / 2) / 2 := by field_simp; ring
  have e6 : 4 / (ξ₁ - ξ₂) = ((ξ₁ - ξ₂) / 4)⁻¹ := by rw [inv_div]
  rw [e5, e6]
  exact hQ

/-- **Two critical values** (Schinzel, §1.5, end of the proof of Lemma 3). Over an algebraically
closed field of characteristic different from `2`, suppose that `f` has degree `n ≥ 3` and
`f - c₁ = α (x - η₁) G₁²`, `f - c₂ = α (x - η₂) G₂²` with `c₁ ≠ c₂` and `deg G₁ G₂ ≤ n - 1`.
Then `f = α' Dₙ(x + b, a) + c` for some `α' ≠ 0`. -/
theorem exists_dickson_of_sub_C_eq [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {f G₁ G₂ : K[X]}
    {α c₁ c₂ η₁ η₂ : K} (hn : 3 ≤ f.natDegree) (hc : c₁ ≠ c₂)
    (h₁ : f - C c₁ = C α * (X - C η₁) * G₁ ^ 2) (h₂ : f - C c₂ = C α * (X - C η₂) * G₂ ^ 2)
    (hG : (G₁ * G₂).natDegree ≤ f.natDegree - 1) :
    ∃ α' a b c : K, α' ≠ 0 ∧ f = C α' * (dickson 1 a f.natDegree).comp (X + C b) + C c := by
  set c₀ := (c₁ + c₂) / 2
  set d := (c₁ - c₂) / 2
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.2 hc) h2
  set u := f - C c₀
  have hu : u.natDegree = f.natDegree := natDegree_sub_C
  have hu1 : f - C c₁ = u - C d := by
    rw [sub_sub, ← C_add]
    congr 2
    simp only [c₀, d]
    field_simp
    ring
  have hu2 : f - C c₂ = u + C d := by
    rw [sub_add, ← C_sub]
    congr 2
    simp only [c₀, d]
    field_simp
    ring
  have key : u ^ 2 - C (d ^ 2) = C (α ^ 2) * ((X - C η₁) * (X - C η₂)) * (G₁ * G₂) ^ 2 := by
    have : u ^ 2 - C (d ^ 2) = (u - C d) * (u + C d) := by rw [map_pow]; ring
    rw [this, ← hu1, ← hu2, h₁, h₂, map_pow]
    ring
  have hη : η₁ ≠ η₂ := by
    intro heq
    rw [← heq] at key
    have hsq : u ^ 2 - (C α * (X - C η₁) * (G₁ * G₂)) ^ 2 = C (d ^ 2) := by
      simp only [map_pow] at key ⊢
      linear_combination key
    have := natDegree_eq_zero_of_sq_sub_sq_eq_C h2 (pow_ne_zero 2 hd) hsq
    omega
  obtain ⟨α', a, b, hα', hu'⟩ :=
    exists_dickson_of_sq_sub_C_eq h2 (by omega) hd hη (by rw [hu]; exact hG) key
  refine ⟨α', a, b, c₀, hα', ?_⟩
  rw [← hu, ← hu', sub_add_cancel]

end Field

end Polynomial

end POLY
