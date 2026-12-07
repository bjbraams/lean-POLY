/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.FibreProduct
public import Mathlib.RingTheory.PowerSeries.Order

import Mathlib.Algebra.CharP.Lemmas
import POLY.Composition.PowerSeriesRoot

/-!
# Branches of `(y - η) Q(y)^r = (x - ξ) P(x)^r` in characteristic `p ∣ r`

Let `L` have characteristic `p` and `r = p^k r'` with `k ≥ 1`. Over a point `x = x₀ + u` with
`P(x₀) = 0`, write the branches of the curve `(y - η) Q(y)^r = (x - ξ) P(x)^r` through `(x₀, y₀)`,
`Q(y₀) = 0`, as `y = η + (x - ξ) T(u)^r` with a unit power series `T` satisfying
`T · Q(y) = P(x) = u Φ(u)`. Schinzel's coefficient comparison (Lemma 12, (45)–(46)) shows that
there are at most two such branches. We give the comparison in the following form: for two
distinct branches `T₁ ≠ T₂` the identities

* `-u Φ (T₁ - T₂) = T₁ T₂ c (y₁ - y₂)`, where `Q(y₁) - Q(y₂) = (y₁ - y₂) c`, `c(0) = Q'(y₀)`;
* `y₁ - y₂ = (x - ξ) (T₁^{r'} - T₂^{r'})^{p^k}`, `T₁^{r'} - T₂^{r'} = (T₁ - T₂) S`,

force, by comparing orders in `u`, that `p^k = 2`, `T₁(0) = T₂(0)` and that `T₁ - T₂` has order
`1` with a linear coefficient determined by `T₁(0)`. Three distinct branches then give
`ε₁₃ = ε₁₂ + ε₂₃` with all three equal to the same nonzero value, a contradiction.

## Main results

* `POLY.PowerSeries.exists_aeval_sub_aeval_eq`: the divided difference `Q(Y₁) - Q(Y₂)`.
* `POLY.PowerSeries.eq_of_X_pow_mul_eq_X_pow_mul`: `X^a u = X^b v` with unit `u`, `v`.
* `POLY.PowerSeries.branch_pair`: two distinct branches.
* `POLY.PowerSeries.branch_triple`: there are no three distinct branches.
* `POLY.PowerSeries.exists_branch_function`: the series `T` of a branch.
* `POLY.Polynomial.exists_aeval_eq_C_add_X`: the local inverse of `B` at a point with
  `B'(t) ≠ 0` (Hensel's lemma, `POLY.PowerSeries.existsUnique_eval_eq_one`).
* `POLY.Polynomial.eq_of_aeval_eq_of_coeff_one_ne_zero`: if `L(A, B) = L(t)`, a local
  parametrization is determined by `A(τ)` and `B(τ)`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, proof of Lemma 12, pp. 40–41.
-/

public section

open Polynomial
open scoped PowerSeries

namespace POLY

namespace PowerSeries

variable {L : Type*} [Field L]

/-- **Divided differences.** For power series `Y₁`, `Y₂` with the same constant term `y`,
`Q(Y₁) - Q(Y₂) = (Y₁ - Y₂) c` with `c(0) = Q'(y)`. -/
theorem exists_aeval_sub_aeval_eq (Q : L[X]) {Y₁ Y₂ : L⟦X⟧}
    (hY : PowerSeries.constantCoeff Y₁ = PowerSeries.constantCoeff Y₂) :
    ∃ c : L⟦X⟧, aeval Y₁ Q - aeval Y₂ Q = (Y₁ - Y₂) * c ∧
      PowerSeries.constantCoeff c = (derivative Q).eval (PowerSeries.constantCoeff Y₁) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, hc, hc0⟩ := hp
    obtain ⟨d, hd, hd0⟩ := hq
    refine ⟨c + d, ?_, ?_⟩
    · rw [map_add, map_add]
      linear_combination hc + hd
    · rw [map_add, hc0, hd0, derivative_add, eval_add]
  | monomial n a =>
    refine ⟨PowerSeries.C a * ∑ i ∈ Finset.range n, Y₁ ^ i * Y₂ ^ (n - 1 - i), ?_, ?_⟩
    · rw [aeval_monomial, aeval_monomial, Polynomial.powerSeries_algebraMap_eq, ← mul_sub,
        ← geom_sum₂_mul]
      ring
    · rw [map_mul, map_sum, PowerSeries.constantCoeff_C, derivative_monomial, eval_monomial]
      simp only [map_mul, map_pow, ← hY, geom_sum₂_self]
      ring

/-- A power series with nonzero constant term has order `0`. -/
private theorem order_eq_zero_of_constantCoeff_ne_zero {u : L⟦X⟧}
    (hu : PowerSeries.constantCoeff u ≠ 0) : u.order = 0 :=
  PowerSeries.order_zero_of_isUnit (isUnit_of_constantCoeff_ne_zero hu)

/-- **Comparing `X`-adic factorizations**: if `X^a u = X^b v` with `u(0) ≠ 0 ≠ v(0)`, then
`a = b` and `u = v`. -/
theorem eq_of_X_pow_mul_eq_X_pow_mul {a b : ℕ} {u v : L⟦X⟧}
    (hu : PowerSeries.constantCoeff u ≠ 0) (hv : PowerSeries.constantCoeff v ≠ 0)
    (h : PowerSeries.X ^ a * u = PowerSeries.X ^ b * v) : a = b ∧ u = v := by
  have ho := congrArg PowerSeries.order h
  rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_X_pow,
    PowerSeries.order_X_pow, order_eq_zero_of_constantCoeff_ne_zero hu,
    order_eq_zero_of_constantCoeff_ne_zero hv, add_zero, add_zero, Nat.cast_inj] at ho
  subst ho
  exact ⟨rfl, PowerSeries.X_pow_mul_inj.1 h⟩

/-- A nonzero power series is `X^k g` with `g(0) ≠ 0`. -/
theorem exists_eq_X_pow_mul {f : L⟦X⟧} (hf : f ≠ 0) :
    ∃ (k : ℕ) (g : L⟦X⟧), f = PowerSeries.X ^ k * g ∧ PowerSeries.constantCoeff g ≠ 0 :=
  ⟨_, _, PowerSeries.X_pow_order_mul_divXPowOrder.symm, by
    rwa [Ne, PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff]⟩

/-- **Two distinct branches** (Schinzel, Lemma 12, (45)–(46)). Let `L` have characteristic `p`,
`R = p^k r'` with `k ≥ 1`, and let `T₁ ≠ T₂` be power series with nonzero constant terms such that
`Y_i = η + a T_i^R` has constant term `y₀`, `Q'(y₀) ≠ 0` and `T_i Q(Y_i) = X Φ`, where `a(0) ≠ 0`
and `Φ(0) ≠ 0`. Then `p^k = 2`, `T₁(0) = T₂(0) = t`, and the linear coefficient `ε` of `T₁ - T₂`
satisfies `-Φ(0) = t² Q'(y₀) a(0) (r' t^{r' - 1})² ε`. -/
theorem branch_pair {p k r' : ℕ} [hp : Fact p.Prime] [CharP L p] (hk : 0 < k) {Q : L[X]}
    {η y₀ : L} {a Φ : L⟦X⟧} (ha : PowerSeries.constantCoeff a ≠ 0)
    (hΦ : PowerSeries.constantCoeff Φ ≠ 0) (hQ : (derivative Q).eval y₀ ≠ 0) {T₁ T₂ : L⟦X⟧}
    (hT₁ : PowerSeries.constantCoeff T₁ ≠ 0) (hT₂ : PowerSeries.constantCoeff T₂ ≠ 0)
    (hy₁ : PowerSeries.constantCoeff (PowerSeries.C η + a * T₁ ^ (p ^ k * r')) = y₀)
    (hy₂ : PowerSeries.constantCoeff (PowerSeries.C η + a * T₂ ^ (p ^ k * r')) = y₀)
    (h₁ : T₁ * aeval (PowerSeries.C η + a * T₁ ^ (p ^ k * r')) Q = PowerSeries.X * Φ)
    (h₂ : T₂ * aeval (PowerSeries.C η + a * T₂ ^ (p ^ k * r')) Q = PowerSeries.X * Φ)
    (hne : T₁ ≠ T₂) :
    p ^ k = 2 ∧ PowerSeries.constantCoeff T₁ = PowerSeries.constantCoeff T₂ ∧
      -PowerSeries.constantCoeff Φ = PowerSeries.constantCoeff T₁ ^ 2 *
        (derivative Q).eval y₀ * PowerSeries.constantCoeff a *
        ((r' : L) * PowerSeries.constantCoeff T₁ ^ (r' - 1)) ^ 2 *
        PowerSeries.coeff 1 (T₁ - T₂) := by
  have : CharP L⟦X⟧ p := charP_of_injective_algebraMap (algebraMap L L⟦X⟧).injective p
  set q := p ^ k with hq
  have hq2 : 2 ≤ q := (hp.out.two_le).trans (Nat.le_self_pow hk.ne' p)
  set Y₁ := PowerSeries.C η + a * T₁ ^ (q * r')
  set Y₂ := PowerSeries.C η + a * T₂ ^ (q * r')
  set t₁ := PowerSeries.constantCoeff T₁
  set t₂ := PowerSeries.constantCoeff T₂
  set E := T₁ - T₂ with hE
  set W := T₁ ^ r' - T₂ ^ r' with hW
  set S := ∑ i ∈ Finset.range r', T₁ ^ i * T₂ ^ (r' - 1 - i) with hS
  have hSE : S * E = W := geom_sum₂_mul _ _ _
  have hD : Y₁ - Y₂ = a * W ^ q := by
    rw [hW, hq, sub_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm r']
    ring
  obtain ⟨c, hc, hc0⟩ := exists_aeval_sub_aeval_eq Q (hy₁.trans hy₂.symm)
  rw [hy₁] at hc0
  have key : -(PowerSeries.X * Φ) * E = T₁ * T₂ * c * (a * W ^ q) := by
    rw [← hD]
    linear_combination (-T₂) * h₁ + T₁ * h₂ + T₁ * T₂ * hc
  have hΦ0 : Φ ≠ 0 := fun h ↦ hΦ (by rw [h, map_zero])
  have hE0 : E ≠ 0 := sub_ne_zero.2 hne
  have hW0 : W ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by omega), mul_zero, mul_zero, neg_mul, neg_eq_zero] at key
    exact mul_ne_zero (mul_ne_zero PowerSeries.X_ne_zero hΦ0) hE0 key
  have hS0 : S ≠ 0 := fun h ↦ hW0 (by rw [← hSE, h, zero_mul])
  obtain ⟨e, E₀, hEe, hE₀⟩ := exists_eq_X_pow_mul hE0
  obtain ⟨f, W₀, hWf, hW₀⟩ := exists_eq_X_pow_mul hW0
  obtain ⟨s, S₀, hSs, hS₀⟩ := exists_eq_X_pow_mul hS0
  have h1 := eq_of_X_pow_mul_eq_X_pow_mul (u := S₀ * E₀) (v := W₀) (a := s + e) (b := f)
    (by rw [map_mul]; exact mul_ne_zero hS₀ hE₀) hW₀ (by rw [← hWf, ← hSE, hSs, hEe]; ring)
  have hc0' : PowerSeries.constantCoeff c ≠ 0 := hc0 ▸ hQ
  have h2 := eq_of_X_pow_mul_eq_X_pow_mul (u := -(Φ * E₀)) (v := T₁ * T₂ * c * a * W₀ ^ q)
    (a := 1 + e) (b := f * q) (by rw [map_neg, map_mul]; exact neg_ne_zero.2 (mul_ne_zero hΦ hE₀))
    (by simp only [map_mul, map_pow]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hT₁ hT₂) hc0') ha)
          (pow_ne_zero _ hW₀))
    (by rw [hEe, hWf] at key; rw [pow_mul]; linear_combination key)
  have ht : t₁ ^ r' = t₂ ^ r' := by
    have e1 := hy₁.trans hy₂.symm
    simp only [Y₁, Y₂, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
      add_right_inj] at e1
    have e3 : (t₁ ^ r' - t₂ ^ r') ^ q = 0 := by
      rw [hq, sub_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm r', ← hq, mul_left_cancel₀ ha e1,
        sub_self]
    exact sub_eq_zero.1 ((pow_eq_zero_iff (by omega)).1 e3)
  have hf : f ≠ 0 := by
    rintro rfl
    have h0 := congrArg PowerSeries.constantCoeff hWf
    rw [pow_zero, one_mul, hW, map_sub, map_pow, map_pow, ht, sub_self] at h0
    exact hW₀ h0.symm
  obtain ⟨hse, hSEW⟩ := h1
  obtain ⟨heq, hmain⟩ := h2
  have hfq : f * 2 ≤ f * q := Nat.mul_le_mul_left f hq2
  generalize hz : f * q = z at heq hfq
  have hf1 : f = 1 := by omega
  have he1 : e = 1 := by omega
  have hs0 : s = 0 := by omega
  have hq2' : q = 2 := by rw [hf1, one_mul] at hz; omega
  subst hf1 he1 hs0
  have ht12 : t₁ = t₂ := by
    have h0 := congrArg PowerSeries.constantCoeff hEe
    rwa [pow_one, map_mul, PowerSeries.constantCoeff_X, zero_mul, hE, map_sub, sub_eq_zero] at h0
  have hε : PowerSeries.coeff 1 (T₁ - T₂) = PowerSeries.constantCoeff E₀ := by
    rw [← hE, hEe, pow_one, ← zero_add 1, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hσ : PowerSeries.constantCoeff S₀ = r' * t₁ ^ (r' - 1) := by
    rw [pow_zero, one_mul] at hSs
    rw [← hSs, hS, map_sum]
    have h12 : PowerSeries.constantCoeff T₂ = PowerSeries.constantCoeff T₁ := ht12.symm
    simp only [map_mul, map_pow]
    rw [h12, geom_sum₂_self]
  refine ⟨hq2', ht12, mul_right_cancel₀ hE₀ ?_⟩
  have hm := congrArg PowerSeries.constantCoeff hmain
  rw [hq2'] at hm
  simp only [map_neg, map_mul, map_pow] at hm
  rw [← hSEW, map_mul, hσ, hc0] at hm
  rw [hε]
  linear_combination hm - t₁ * (derivative Q).eval y₀ * PowerSeries.constantCoeff a *
    ((r' : L) * t₁ ^ (r' - 1) * PowerSeries.constantCoeff E₀) ^ 2 * ht12

/-- **At most two branches** (Schinzel, Lemma 12, pp. 40–41): under the hypotheses of
`POLY.PowerSeries.branch_pair`, three power series `T₁`, `T₂`, `T₃` cannot be pairwise distinct.
The linear coefficients `ε_{ij}` of `T_i - T_j` all equal the same nonzero value, while
`ε₁₃ = ε₁₂ + ε₂₃`. -/
theorem branch_triple {p k r' : ℕ} [Fact p.Prime] [CharP L p] (hk : 0 < k) {Q : L[X]}
    {η y₀ : L} {a Φ : L⟦X⟧} (ha : PowerSeries.constantCoeff a ≠ 0)
    (hΦ : PowerSeries.constantCoeff Φ ≠ 0) (hQ : (derivative Q).eval y₀ ≠ 0) {T₁ T₂ T₃ : L⟦X⟧}
    (hT : ∀ T ∈ ({T₁, T₂, T₃} : Set L⟦X⟧), PowerSeries.constantCoeff T ≠ 0 ∧
      PowerSeries.constantCoeff (PowerSeries.C η + a * T ^ (p ^ k * r')) = y₀ ∧
      T * aeval (PowerSeries.C η + a * T ^ (p ^ k * r')) Q = PowerSeries.X * Φ)
    (h₁₂ : T₁ ≠ T₂) (h₁₃ : T₁ ≠ T₃) (h₂₃ : T₂ ≠ T₃) : False := by
  obtain ⟨c₁, y₁, e₁⟩ := hT T₁ (by simp)
  obtain ⟨c₂, y₂, e₂⟩ := hT T₂ (by simp)
  obtain ⟨c₃, y₃, e₃⟩ := hT T₃ (by simp)
  obtain ⟨-, h01, k01⟩ := branch_pair hk ha hΦ hQ c₁ c₂ y₁ y₂ e₁ e₂ h₁₂
  obtain ⟨-, -, k12⟩ := branch_pair hk ha hΦ hQ c₂ c₃ y₂ y₃ e₂ e₃ h₂₃
  obtain ⟨-, -, k02⟩ := branch_pair hk ha hΦ hQ c₁ c₃ y₁ y₃ e₁ e₃ h₁₃
  have hadd : PowerSeries.coeff 1 (T₁ - T₃) =
      PowerSeries.coeff 1 (T₁ - T₂) + PowerSeries.coeff 1 (T₂ - T₃) := by
    rw [← map_add, sub_add_sub_cancel]
  rw [← h01] at k12
  rw [hadd] at k02
  exact hΦ (by linear_combination -k01 - k12 + k02)

/-- **Extracting the branch function `T`.** If `(Y - η) Q(Y)^r = a (X Φ)^r` with `r > 0`,
`Y(0) ≠ η` and `a(0)`, `Φ(0)` nonzero, then `Y = η + a T^r` and `T Q(Y) = X Φ` for a power
series `T` with `T(0) ≠ 0`. -/
theorem exists_branch_function {Q : L[X]} {η : L} {r : ℕ} (hr : 0 < r) {Y a Φ : L⟦X⟧}
    (hY : PowerSeries.constantCoeff Y ≠ η) (ha : PowerSeries.constantCoeff a ≠ 0)
    (hΦ : PowerSeries.constantCoeff Φ ≠ 0)
    (h : (Y - PowerSeries.C η) * aeval Y Q ^ r = a * (PowerSeries.X * Φ) ^ r) :
    ∃ T : L⟦X⟧, PowerSeries.constantCoeff T ≠ 0 ∧ Y = PowerSeries.C η + a * T ^ r ∧
      T * aeval Y Q = PowerSeries.X * Φ := by
  have hYη : PowerSeries.constantCoeff (Y - PowerSeries.C η) ≠ 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C]
    exact sub_ne_zero.2 hY
  have hQ0 : aeval Y Q ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hr.ne', mul_zero, eq_comm] at h
    refine (mul_ne_zero (fun h1 ↦ ha (by rw [h1, map_zero])) (pow_ne_zero _ (mul_ne_zero
      PowerSeries.X_ne_zero fun h1 ↦ hΦ (by rw [h1, map_zero])))) h
  obtain ⟨j, U, hU, hU0⟩ := exists_eq_X_pow_mul hQ0
  obtain ⟨hj, hUe⟩ := eq_of_X_pow_mul_eq_X_pow_mul (a := j * r) (b := r)
    (u := (Y - PowerSeries.C η) * U ^ r) (v := a * Φ ^ r)
    (by rw [map_mul, map_pow]; exact mul_ne_zero hYη (pow_ne_zero _ hU0))
    (by rw [map_mul, map_pow]; exact mul_ne_zero ha (pow_ne_zero _ hΦ))
    (by rw [hU] at h; rw [pow_mul]; linear_combination h)
  have hj1 : j = 1 := by
    exact Nat.eq_of_mul_eq_mul_right hr (hj.trans (one_mul r).symm)
  subst hj1
  refine ⟨Φ * U⁻¹, ?_, ?_, ?_⟩
  · rw [map_mul, PowerSeries.constantCoeff_inv]
    exact mul_ne_zero hΦ (inv_ne_zero hU0)
  · have hUr : U ^ r ≠ 0 := pow_ne_zero _ fun h1 ↦ hU0 (by rw [h1, map_zero])
    refine sub_eq_zero.1 (mul_right_cancel₀ hUr ?_)
    rw [zero_mul, sub_mul, add_mul, mul_assoc, ← mul_pow, mul_assoc, PowerSeries.inv_mul_cancel _
      hU0, mul_one]
    linear_combination hUe
  · have hUU := PowerSeries.inv_mul_cancel _ hU0
    rw [hU, pow_one]
    linear_combination PowerSeries.X * Φ * hUU

end PowerSeries

namespace Polynomial

open IntermediateField
open scoped _root_.LaurentSeries

variable {L : Type*} [Field L]

/-- **The local inverse of `B` at an unramified point** (Hensel's lemma): if `B'(t) ≠ 0`, there
is a power series `τ` with `τ(0) = t`, `τ'(0) ≠ 0` and `B(τ) = B(t) + X`. -/
theorem exists_aeval_eq_C_add_X {B : L[X]} {t : L} (hB : (derivative B).eval t ≠ 0) :
    ∃ τ : L⟦X⟧, PowerSeries.constantCoeff τ = t ∧ PowerSeries.coeff 1 τ ≠ 0 ∧
      aeval τ B = PowerSeries.C (B.eval t) + PowerSeries.X := by
  set g := (B - C (B.eval t)) /ₘ (X - C t)
  have hroot : (B - C (B.eval t)).IsRoot t := by simp
  have hfg : B - C (B.eval t) = (X - C t) ^ 1 * g := by
    rw [pow_one, mul_divByMonic_eq_iff_isRoot.2 hroot]
  have hg : g.eval t ≠ 0 := by
    have h := congrArg (fun F ↦ (derivative F).eval t) hfg
    simp only [derivative_sub, derivative_C, sub_zero, pow_one, derivative_mul, derivative_X,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h
    rwa [← h]
  obtain ⟨v, ⟨hv, hv0⟩, -⟩ := POLY.PowerSeries.existsUnique_eval_eq_one (e := 1)
    (by rw [Nat.cast_one]; exact one_ne_zero) (map_constantCoeff_finitePoly g t 1 one_ne_zero)
    (β := (g.eval t)⁻¹) (by rw [pow_one, mul_inv_cancel₀ hg])
  refine ⟨PowerSeries.C t + PowerSeries.X * v, ?_, ?_, ?_⟩
  · simp
  · rw [map_add, PowerSeries.coeff_C, ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero, zero_add,
      ← zero_add 1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hv0]
    exact inv_ne_zero hg
  · have h := aeval_add_mul_eq hfg 1 v
    rwa [hv, mul_one, mul_one, pow_one] at h

/-- **Branches are determined by their germs.** If `L(A, B) = L(t)` and `τ₁`, `τ₂` are power
series with nonzero linear coefficients such that `A(τ₁) = A(τ₂)` and `B(τ₁) = B(τ₂)`, then
`τ₁ = τ₂`. -/
theorem eq_of_aeval_eq_of_coeff_one_ne_zero [IsAlgClosed L] {A B : L[X]}
    (htop : L⟮algebraMap L[X] (_root_.RatFunc L) A, algebraMap L[X] (_root_.RatFunc L) B⟯ = ⊤)
    {τ₁ τ₂ : L⟦X⟧} (h₁ : PowerSeries.coeff 1 τ₁ ≠ 0) (h₂ : PowerSeries.coeff 1 τ₂ ≠ 0)
    (hA : aeval τ₁ A = aeval τ₂ A) (hB : aeval τ₁ B = aeval τ₂ B) : τ₁ = τ₂ := by
  have htr : ∀ τ : L⟦X⟧, PowerSeries.coeff 1 τ ≠ 0 → Transcendental L (τ : L⸨X⸩) :=
    fun τ hτ ↦ transcendental_of_notMem_range fun ⟨c, hc⟩ ↦ hτ (by
      rw [← ofPowerSeries_comp_C, RingHom.comp_apply] at hc
      rw [← HahnSeries.ofPowerSeries_injective hc, PowerSeries.coeff_C,
        ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero])
  refine HahnSeries.ofPowerSeries_injective (POLY.RatFunc.eq_of_aeval_eq_of_adjoin_eq_top htop
    (htr _ h₁) (htr _ h₂) ?_ ?_)
  · rw [aeval_ofPowerSeries, aeval_ofPowerSeries, hA]
  · rw [aeval_ofPowerSeries, aeval_ofPowerSeries, hB]

end Polynomial

end POLY
