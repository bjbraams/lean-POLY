/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.ComputeDegree

/-!
# Commuting polynomials

Two polynomials **commute** if `f ∘ g = g ∘ f`. For a linear polynomial `λ` the pair
`(λ⁻¹ ∘ f ∘ λ, λ⁻¹ ∘ g ∘ λ)` is **conjugate** to `(f, g)`; we write this as
`λ ∘ f₀ = f ∘ λ`, which avoids the inverse. Polynomials have coefficients in a field `K`; the
results below assume that `K` has characteristic zero. This file states the classification of
commuting polynomials:

* the polynomials of degree `k` commuting with `xⁿ` (`n ≥ 2`) are the `ε xᵏ` with
  `εⁿ⁻¹ = 1`, and those commuting with the Chebyshev polynomial `Tₙ` are `Tₖ` if `n` is even
  and `±Tₖ` if `n` is odd;
* a sequence `(pⱼ)_{j ≥ 1}` of pairwise commuting polynomials with `deg pⱼ = j` is conjugate to
  `(xʲ)` or to `(Tⱼ)`;
* (**Ritt**) over an algebraically closed `K`, commuting polynomials of degrees `m, n ≥ 2` are
  conjugate to `(xᵐ, ε xⁿ)` with `εᵐ⁻¹ = 1`, to `(σ Tₘ, τ Tₙ)` with `σ, τ = ±1` and
  `σⁿ⁻¹ = τᵐ⁻¹`, or to `(ε₁ R^{∘k}, ε₂ R^{∘l})` with `R = x P(x^q)` and `ε₁^q = ε₂^q = 1`;
  conversely all such pairs commute over any field.

The Chebyshev polynomials are Mathlib's `Polynomial.Chebyshev.T K n`, indexed by integers.

## Main definitions

* `POLY.Polynomial.IsConjugate`: `(f, g)` is conjugate to `(f₀, g₀)` by a linear polynomial.

## Main results

* `POLY.Polynomial.eq_C_mul_X_pow_of_comp_X_pow`: a solution of `g(xⁿ) = g(x)ⁿ` is a monomial.
* `POLY.Polynomial.pell_of_comp_chebyshev_T_eq`: a polynomial commuting with `Tₙ` satisfies the
  Pell-type identity `(1 - x²) g'² = k² (1 - g²)`.
* `POLY.Polynomial.comp_X_pow_eq_iff`, `POLY.Polynomial.comp_chebyshev_T_eq_iff`: polynomials
  commuting with `xⁿ` and with `Tₙ`.
* `POLY.Polynomial.eq_of_comp_comm`: a polynomial commuting with a quadratic is determined by
  its degree.
* `POLY.Polynomial.exists_chain_eq`: chains of commuting polynomials. The proof conjugates `p₂`
  to `x² + c`, shows `c ∈ {0, -2}` from the cubic `p₃`, and identifies each `pⱼ` by uniqueness.
* `POLY.Polynomial.commute_of_ritt_normalForm`: the normal forms of Ritt's classification
  commute. Ritt's classification itself, `POLY.Polynomial.ritt_commuting`, is proved in
  `POLY.Composition.CommutingRitt`.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley (1990), Theorem 4.1 (Bertram), p. 193,
  Theorem 4.2, p. 194, and Theorem 4.4, pp. 195–196.
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 3.4.4, p. 103.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K]

/-- `(f, g)` is **conjugate** to `(f₀, g₀)` by a linear polynomial `λ`: `λ ∘ f = f₀ ∘ λ` and
`λ ∘ g = g₀ ∘ λ`, that is, `f = λ⁻¹ ∘ f₀ ∘ λ` and `g = λ⁻¹ ∘ g₀ ∘ λ`. -/
def IsConjugate (f g f₀ g₀ : K[X]) : Prop :=
  ∃ l : K[X], l.natDegree = 1 ∧ l.comp f = f₀.comp l ∧ l.comp g = g₀.comp l

/-- The defining property of conjugate pairs. -/
theorem isConjugate_iff {f g f₀ g₀ : K[X]} :
    IsConjugate f g f₀ g₀ ↔
      ∃ l : K[X], l.natDegree = 1 ∧ l.comp f = f₀.comp l ∧ l.comp g = g₀.comp l :=
  Iff.rfl

/-- A pair is conjugate to itself, by `λ = X`. -/
theorem isConjugate_refl (f g : K[X]) : IsConjugate f g f g :=
  ⟨X, natDegree_X, by simp, by simp⟩

variable (K) in
/-- `Tₙ(-x) = (-1)ⁿ Tₙ(x)`. -/
theorem chebyshev_T_comp_neg_X (n : ℕ) :
    (Chebyshev.T K n).comp (-X) = (-1) ^ n * Chebyshev.T K n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have h := Chebyshev.T_add_two K (n : ℤ)
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      push_cast at h h1 ⊢
      rw [h, sub_comp, mul_comp, mul_comp, X_comp, h1, h0]
      simp only [ofNat_comp]
      ring

/-- For `τ = ±1`, `Tₙ(τ p) = τⁿ Tₙ(p)`. -/
theorem chebyshev_T_comp_C_mul {τ : K} (hτ : τ = 1 ∨ τ = -1) (n : ℕ) (p : K[X]) :
    (Chebyshev.T K n).comp (C τ * p) = C (τ ^ n) * (Chebyshev.T K n).comp p := by
  rcases hτ with rfl | rfl
  · simp
  · rw [C_neg, C_1, neg_one_mul, show -p = (-X).comp p by simp, ← comp_assoc,
      chebyshev_T_comp_neg_X, mul_comp]
    simp

/-- The iterates of `h ↦ h ∘ R` are compositions with the iterates of `R`. -/
theorem iterate_comp_X (R : K[X]) (k : ℕ) (p : K[X]) :
    (fun h : K[X] ↦ h.comp R)^[k] p = p.comp ((fun h : K[X] ↦ h.comp R)^[k] X) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, ih (X.comp R), comp_assoc,
      X_comp]

/-- For `R = x P(x^q)` and `ε^q = 1`, every iterate of `R` satisfies `R^{∘k}(εy) = ε R^{∘k}(y)`.
-/
theorem iterate_comp_X_comp_C_mul (P : K[X]) {q : ℕ} {ε : K} (hε : ε ^ q = 1) (k : ℕ)
    (Y : K[X]) : ((fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X).comp (C ε * Y) =
      C ε * ((fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X).comp Y := by
  induction k generalizing Y with
  | zero => simp
  | succ k ih =>
    have hR : (X * P.comp (X ^ q)).comp (C ε * Y) = C ε * (X * P.comp (X ^ q)).comp Y := by
      simp only [mul_comp, X_comp, pow_comp, comp_assoc, mul_pow, ← C_pow, hε, C_1, one_mul]
      ring
    rw [Function.iterate_succ_apply', comp_assoc, hR, ih, comp_assoc]

/-- If `g(xⁿ) = g(x)ⁿ`, then `φ = x g' - k g` satisfies `φ(xⁿ) g = g(xⁿ) φ`. -/
theorem euler_comp_X_pow_mul [CharZero K] {n k : ℕ} (hn : n ≠ 0) {g : K[X]}
    (h : g.comp (X ^ n) = g ^ n) : (X * derivative g - C (k : K) * g).comp (X ^ n) * g =
      g.comp (X ^ n) * (X * derivative g - C (k : K) * g) := by
  have hd := congrArg derivative h
  rw [derivative_comp, derivative_X_pow, derivative_pow] at hd
  have hn' : (C (n : K)) ≠ 0 := by simpa using hn
  have key : X ^ (n - 1) * (derivative g).comp (X ^ n) = g ^ (n - 1) * derivative g := by
    apply mul_left_cancel₀ hn'
    linear_combination hd
  have hXn : (X : K[X]) ^ n = X * X ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hgn : g ^ n = g * g ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  simp only [sub_comp, mul_comp, X_comp, C_comp]
  rw [h]
  linear_combination X * g * key + ((derivative g).comp (X ^ n) * g) * hXn -
    (X * derivative g) * hgn

/-- Over a field of characteristic zero, a polynomial `g` of degree `k ≥ 1` with `g(xⁿ) = g(x)ⁿ`,
`n ≥ 2`, is a monomial. -/
theorem eq_C_mul_X_pow_of_comp_X_pow [CharZero K] {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {g : K[X]}
    (hg : g.natDegree = k) (h : g.comp (X ^ n) = g ^ n) : g = C (g.coeff k) * X ^ k := by
  set φ := X * derivative g - C (k : K) * g with hφ
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; omega
  have hφ0 : φ = 0 := by
    by_contra hφ0
    have hle : φ.natDegree ≤ k := by
      rw [hφ]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hg.le))
      refine (natDegree_mul_le).trans ?_
      have := natDegree_derivative_le g
      rw [natDegree_X]
      omega
    have hk' : φ.coeff k = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [hφ, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
      push_cast
      ring
    have hlt : φ.natDegree < k := lt_of_le_of_ne hle fun he ↦ hφ0 (by
      rw [← leadingCoeff_eq_zero, leadingCoeff, he, hk'])
    have e := congrArg natDegree (euler_comp_X_pow_mul (k := k) (by omega) h)
    have hc : ∀ p : K[X], p ≠ 0 → p.comp (X ^ n) ≠ 0 := fun p hp ↦ by
      rw [← expand_eq_comp_X_pow, Ne, expand_eq_zero (by omega)]
      exact hp
    rw [← hφ, natDegree_mul (hc φ hφ0) hg0, natDegree_mul (hc g hg0) hφ0,
      natDegree_comp, natDegree_comp, natDegree_X_pow, hg] at e
    have : φ.natDegree * n + k ≠ k * n + φ.natDegree := by nlinarith
    exact this e
  ext i
  have hi := congrArg (fun p ↦ p.coeff i) hφ0
  rw [coeff_C_mul_X_pow]
  split_ifs with hik
  · rw [hik]
  rcases i with _ | j
  · simp only [hφ, coeff_sub, mul_coeff_zero, coeff_X_zero, zero_mul, zero_sub, coeff_C_zero,
      coeff_zero, neg_eq_zero, mul_eq_zero, Nat.cast_eq_zero] at hi
    exact hi.resolve_left (by omega)
  · simp only [hφ, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_zero] at hi
    have : ((j : K) + 1 - k) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hik
    exact (mul_eq_zero.mp (by linear_combination hi)).resolve_right this

/-- **Polynomials commuting with `xⁿ`.** Over a field of characteristic zero, for `n ≥ 2`, a
polynomial `g` of degree `k ≥ 1` commutes with `xⁿ` exactly when `g = ε xᵏ` with `εⁿ⁻¹ = 1` (Rivlin,
Theorem 4.1, p. 193, stated there for real polynomials). -/
theorem comp_X_pow_eq_iff [CharZero K] {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {g : K[X]}
    (hg : g.natDegree = k) :
    g.comp (X ^ n) = (X ^ n).comp g ↔ ∃ ε : K, ε ^ (n - 1) = 1 ∧ g = C ε * X ^ k := by
  constructor
  · intro h
    rw [X_pow_comp] at h
    have hgk := eq_C_mul_X_pow_of_comp_X_pow hn hk hg h
    have ha : g.coeff k ≠ 0 := by
      rw [← hg, coeff_natDegree, Ne, leadingCoeff_eq_zero]
      rintro rfl
      simp at hg
      omega
    refine ⟨g.coeff k, ?_, hgk⟩
    rw [hgk] at h
    have e := congrArg (fun p ↦ p.coeff (n * k)) h
    simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_pow, ← C_pow,
      coeff_C_mul_X_pow, mul_comm k n, ↓reduceIte] at e
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ] at e
    exact (mul_eq_right₀ ha).mp e.symm
  · rintro ⟨ε, hε, rfl⟩
    have : ε ^ n = ε := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ, hε, one_mul]
    simp only [pow_comp, X_comp, mul_comp, C_comp, mul_pow, ← C_pow, this, ← pow_mul,
      mul_comm k n]

/-- Composition with a nonconstant polynomial preserves being nonzero. -/
theorem comp_ne_zero_of_one_le_natDegree {p q : K[X]} (hp : p ≠ 0) (hq : 1 ≤ q.natDegree) :
    p.comp q ≠ 0 := by
  rw [Ne, comp_eq_zero_iff, not_or, not_and_or]
  refine ⟨hp, Or.inr fun h ↦ ?_⟩
  rw [h, natDegree_C] at hq
  omega

/-- **Degree comparison.** If `ψ(T) B = ψ B(T)` with `deg T ≥ 2`, `B ≠ 0` and `ψ ≠ 0`, then
`deg ψ = deg B`: the two sides have degrees `deg ψ · deg T + deg B` and
`deg ψ + deg B · deg T`. -/
theorem natDegree_eq_of_comp_mul_eq {T B ψ : K[X]} (hT : 2 ≤ T.natDegree) (hB : B ≠ 0)
    (hψ : ψ ≠ 0) (h : ψ.comp T * B = ψ * B.comp T) : ψ.natDegree = B.natDegree := by
  have e := congrArg natDegree h
  rw [natDegree_mul (comp_ne_zero_of_one_le_natDegree hψ (by omega)) hB,
    natDegree_mul hψ (comp_ne_zero_of_one_le_natDegree hB (by omega)),
    natDegree_comp, natDegree_comp] at e
  rcases lt_trichotomy ψ.natDegree B.natDegree with hl | hl | hl
  · nlinarith
  · exact hl
  · nlinarith

variable (K) in
/-- The Chebyshev differential equation `(1 - x²) Tₙ'' = x Tₙ' - n² Tₙ`. -/
theorem derivative_derivative_chebyshev_T (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (Chebyshev.T K n)) =
      X * derivative (Chebyshev.T K n) - ((n : K[X]) ^ 2) * Chebyshev.T K n := by
  have h := Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := K) n
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    Function.id_comp] at h
  push_cast at h
  exact h

variable (K) in
/-- The Pell-type identity `(1 - x²) Tₙ'² = n² (1 - Tₙ²)`. -/
theorem one_sub_X_sq_mul_derivative_chebyshev_T_sq [CharZero K] (n : ℕ) :
    (1 - X ^ 2) * derivative (Chebyshev.T K n) ^ 2 =
      (n : K[X]) ^ 2 * (1 - Chebyshev.T K n ^ 2) := by
  set T := Chebyshev.T K n
  set P := (1 - X ^ 2) * derivative T ^ 2 + (n : K[X]) ^ 2 * T ^ 2 with hP
  have hd : derivative P = 0 := by
    have h := derivative_derivative_chebyshev_T K n
    simp only [hP, derivative_add, derivative_mul, derivative_sub, derivative_one,
      derivative_X, derivative_pow, derivative_natCast, Nat.cast_ofNat, map_ofNat]
    push_cast
    linear_combination (2 * derivative T) * h
  have hc := eq_C_of_derivative_eq_zero hd
  have h1 : P.eval 1 = (n : K) ^ 2 := by
    simp [hP, T, Chebyshev.T_eval_one]
  rw [hc, eval_C] at h1
  have hP2 : P = (n : K[X]) ^ 2 := by rw [hc, h1]; simp
  linear_combination hP2 - hP


/-- A polynomial `g` of degree `k ≥ 1` commuting with `Tₙ`, `n ≥ 2`, satisfies the Pell-type
identity `(1 - x²) g'² = k² (1 - g²)` of `Tₖ`. -/
theorem pell_of_comp_chebyshev_T_eq [CharZero K] {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {g : K[X]}
    (hg : g.natDegree = k) (h : g.comp (Chebyshev.T K n) = (Chebyshev.T K n).comp g) :
    (1 - X ^ 2) * derivative g ^ 2 = (k : K[X]) ^ 2 * (1 - g ^ 2) := by
  set T := Chebyshev.T K n with hT
  have hTdeg : T.natDegree = n := by rw [hT, Chebyshev.natDegree_T]; simp
  have P1 := one_sub_X_sq_mul_derivative_chebyshev_T_sq K n
  rw [← hT] at P1
  have P2 := congrArg (fun p ↦ p.comp g) P1
  simp only [mul_comp, sub_comp, one_comp, pow_comp, X_comp, natCast_comp] at P2
  have D := congrArg derivative h
  rw [derivative_comp, derivative_comp] at D
  set ψ := (1 - X ^ 2) * derivative g ^ 2 - (k : K[X]) ^ 2 * (1 - g ^ 2) with hψ
  set B := 1 - g ^ 2 with hB
  have key : ψ.comp T * B = ψ * B.comp T := by
    have hn0 : ((n : K[X]) ^ 2) ≠ 0 := by
      rw [← C_eq_natCast, ← C_pow]
      simp
      omega
    apply mul_left_cancel₀ hn0
    simp only [hψ, hB, mul_comp, sub_comp, one_comp, pow_comp, X_comp, natCast_comp]
    linear_combination (-(derivative g).comp T ^ 2 * B) * P1 +
      ((1 - X ^ 2) * B * (derivative T * (derivative g).comp T +
        derivative g * (derivative T).comp g)) * D + ((1 - X ^ 2) * derivative g ^ 2) * P2 +
      ((1 - X ^ 2) * (n : K[X]) ^ 2 * derivative g ^ 2 * (g.comp T + T.comp g)) * h
  have hg2 : (g ^ 2).natDegree = 2 * k := by rw [natDegree_pow, hg, mul_comm]
  have hBdeg : B.natDegree = 2 * k := by
    rw [hB, natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one, hg2]; omega), hg2]
  have hB0 : B ≠ 0 := by rintro hB0; rw [hB0, natDegree_zero] at hBdeg; omega
  rw [← sub_eq_zero, ← hψ]
  by_contra hψ0
  have hdeg := natDegree_eq_of_comp_mul_eq (by omega) hB0 hψ0 key
  have hg' : (derivative g).natDegree ≤ k - 1 := (natDegree_derivative_le g).trans (by omega)
  have hk2 : (k : K[X]) ^ 2 = C ((k : K) ^ 2) := by simp
  have hle : ψ.natDegree ≤ 2 * k := by
    rw [hψ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (1 - X ^ 2 : K[X]).natDegree ≤ 2 := by compute_degree
      have h2 := natDegree_pow_le_of_le 2 hg'
      omega
    · rw [hk2]
      exact (natDegree_C_mul_le _ _).trans (hBdeg.le)
  have hcoeff : ψ.coeff (2 * k) = 0 := by
    have e1 : (derivative g ^ 2).coeff (2 * k) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le_of_le 2 hg').trans_lt (by omega))
    have e2 : (derivative g ^ 2).coeff (2 * k - 2) = ((k : K) * g.coeff k) ^ 2 := by
      rw [show 2 * k - 2 = 2 * (k - 1) by omega, coeff_pow_of_natDegree_le hg', coeff_derivative,
        Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
      ring
    have e3 : (g ^ 2).coeff (2 * k) = g.coeff k ^ 2 := by
      rw [coeff_pow_of_natDegree_le hg.le]
    rw [hψ, hB, hk2, coeff_sub, coeff_C_mul, sub_mul, one_mul, coeff_sub, coeff_sub, coeff_one,
      ite_eq_right (by omega), e1, coeff_X_pow_mul', ite_eq_left (by omega), e2, e3]
    ring
  have : ψ.natDegree < 2 * k := lt_of_le_of_ne hle fun he ↦ hψ0 (by
    rw [← leadingCoeff_eq_zero, leadingCoeff, he, hcoeff])
  omega

/-- A nonconstant solution of `(1 - x²) g'² = k² (1 - g²)` satisfies the Chebyshev
differential equation `(1 - x²) g'' = x g' - k² g`. -/
theorem chebyshev_ode_of_pell [CharZero K] {k : ℕ} {g : K[X]} (hg : g.natDegree ≠ 0)
    (h : (1 - X ^ 2) * derivative g ^ 2 = (k : K[X]) ^ 2 * (1 - g ^ 2)) :
    (1 - X ^ 2) * derivative (derivative g) = X * derivative g - (k : K[X]) ^ 2 * g := by
  have hd := congrArg derivative h
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_pow,
    derivative_natCast, Nat.cast_ofNat, map_ofNat] at hd
  have h0 : (2 : K[X]) * derivative g ≠ 0 := mul_ne_zero two_ne_zero (derivative_ne_zero.mpr hg)
  apply mul_left_cancel₀ h0
  push_cast at hd
  linear_combination hd

/-- The Chebyshev differential equation `(1 - x²) h'' = x h' - k² h` has no nonzero polynomial
solution of degree less than `k`. -/
theorem eq_zero_of_chebyshev_ode [CharZero K] {k : ℕ} {h : K[X]} (hdeg : h.natDegree < k)
    (hode : (1 - X ^ 2) * derivative (derivative h) = X * derivative h - (k : K[X]) ^ 2 * h) :
    h = 0 := by
  by_contra h0
  set d := h.natDegree with hd
  have hlc : h.coeff d ≠ 0 := by rw [hd, coeff_natDegree, Ne, leadingCoeff_eq_zero]; exact h0
  have e := congrArg (fun p ↦ p.coeff d) hode
  have hk2 : (k : K[X]) ^ 2 = C ((k : K) ^ 2) := by simp
  simp only [hk2, sub_mul, one_mul, coeff_sub, coeff_C_mul, coeff_derivative] at e
  rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < d + 1 + 1), zero_mul, zero_mul,
    zero_sub] at e
  have hkd : (k : K) ^ 2 - (d : K) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    norm_cast at he
    rw [Nat.pow_left_injective (by norm_num) |>.eq_iff] at he
    omega
  rcases hdd : d with _ | _ | j
  · rw [hdd] at e hlc hkd
    simp only [mul_coeff_zero, coeff_X_pow, coeff_X_zero, zero_mul] at e
    rw [ite_eq_right (by norm_num)] at e
    push_cast at hkd
    exact hlc ((mul_eq_zero.mp (by linear_combination e)).resolve_left hkd)
  · rw [hdd] at e hlc hkd
    simp only [coeff_X_mul, coeff_X_pow_mul', coeff_derivative] at e
    rw [ite_eq_right (by norm_num)] at e
    push_cast at hkd e
    exact hlc ((mul_eq_zero.mp (by linear_combination e)).resolve_left hkd)
  · rw [hdd] at e hlc hkd
    simp only [coeff_X_mul, coeff_X_pow_mul', coeff_derivative] at e
    rw [ite_eq_left (by omega), show j + 1 + 1 - 2 = j by omega] at e
    push_cast at hkd e
    exact hlc ((mul_eq_zero.mp (by linear_combination e)).resolve_left hkd)

/-- **Polynomial solutions of the Pell-type equation.** Over a field of characteristic zero, a
polynomial `g` of degree `k ≥ 1` with `(1 - x²) g'² = k² (1 - g²)` is `Tₖ` or `-Tₖ`. -/
theorem eq_chebyshev_T_or_eq_neg_of_pell [CharZero K] {k : ℕ} (hk : 1 ≤ k) {g : K[X]}
    (hg : g.natDegree = k) (pell : (1 - X ^ 2) * derivative g ^ 2 = (k : K[X]) ^ 2 * (1 - g ^ 2)) :
    g = Chebyshev.T K k ∨ g = -Chebyshev.T K k := by
  have hTk : (Chebyshev.T K k).natDegree = k := by rw [Chebyshev.natDegree_T]; simp
  have ode := chebyshev_ode_of_pell (by omega) pell
  set c := g.coeff k / 2 ^ (k - 1) with hc
  have hlead : (Chebyshev.T K k).coeff k = 2 ^ (k - 1) := by
    have := coeff_natDegree (p := Chebyshev.T K k)
    rw [hTk, Chebyshev.leadingCoeff_T] at this
    simpa using this
  have hgc : g = C c * Chebyshev.T K k := by
    rw [← sub_eq_zero]
    apply eq_zero_of_chebyshev_ode (k := k)
    · refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hg.le
        ((natDegree_C_mul_le _ _).trans hTk.le))) fun he ↦ ?_
      have hcoeff : (g - C c * Chebyshev.T K k).coeff k = 0 := by
        rw [coeff_sub, coeff_C_mul, hlead, hc, div_mul_cancel₀ _ (by simp), sub_self]
      have hne : g - C c * Chebyshev.T K k ≠ 0 := by
        rintro h0; rw [h0, natDegree_zero] at he; omega
      exact hne (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, he]; exact hcoeff))
    · have hT := derivative_derivative_chebyshev_T K k
      simp only [derivative_sub, derivative_C_mul]
      linear_combination ode - C c * hT
  have pT := one_sub_X_sq_mul_derivative_chebyshev_T_sq K k
  rw [hgc, derivative_C_mul] at pell
  have hc2 : C ((k : K) ^ 2 * (1 - c ^ 2)) = 0 := by
    simp only [map_mul, map_pow, map_sub, map_one, map_natCast]
    linear_combination -pell + C c ^ 2 * pT
  simp only [map_eq_zero, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, Nat.cast_eq_zero, sub_eq_zero] at hc2
  rcases hc2 with hk0 | hc2
  · omega
  rcases (mul_self_eq_one_iff (a := c)).mp (by rw [← pow_two]; exact hc2.symm) with h1 | h1
  · left
    rw [hgc, h1, C_1, one_mul]
  · right
    rw [hgc, h1, C_neg, C_1, neg_one_mul]

/-- **Polynomials commuting with `Tₙ`.** Over a field of characteristic zero, for `n ≥ 2`, a
polynomial `g` of degree `k ≥ 1` commutes with the Chebyshev polynomial `Tₙ` exactly when `g = Tₖ`,
or `n` is odd and `g = -Tₖ` (Rivlin, Theorem 4.2, p. 194, stated there for real polynomials). -/
theorem comp_chebyshev_T_eq_iff [CharZero K] {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {g : K[X]}
    (hg : g.natDegree = k) : g.comp (Chebyshev.T K n) = (Chebyshev.T K n).comp g ↔
      g = Chebyshev.T K k ∨ (Odd n ∧ g = -Chebyshev.T K k) := by
  have hTk : (Chebyshev.T K k).natDegree = k := by rw [Chebyshev.natDegree_T]; simp
  have hTk0 : Chebyshev.T K k ≠ 0 := by
    rintro h0; rw [h0, natDegree_zero] at hTk; omega
  have hTkn : (Chebyshev.T K n).comp (Chebyshev.T K k) = Chebyshev.T K (k * n) := by
    rw [mul_comm (k : ℤ), Chebyshev.T_mul]
  have hTnk : (Chebyshev.T K k).comp (Chebyshev.T K n) = Chebyshev.T K (k * n) := by
    rw [Chebyshev.T_mul]
  have hneg : (Chebyshev.T K n).comp (-Chebyshev.T K k) =
      (-1) ^ n * Chebyshev.T K (k * n) := by
    rw [← neg_one_mul, ← C_1, ← C_neg, chebyshev_T_comp_C_mul (Or.inr rfl), hTkn, C_pow, C_neg,
      C_1]
  constructor
  · intro h
    rcases eq_chebyshev_T_or_eq_neg_of_pell hk hg (pell_of_comp_chebyshev_T_eq hn hk hg h)
      with h1 | h1
    · exact Or.inl h1
    · right
      refine ⟨Nat.not_even_iff_odd.mp fun he ↦ ?_, h1⟩
      rw [h1, hneg, neg_comp, hTnk, he.neg_one_pow, one_mul,
        neg_eq_self] at h
      have := Chebyshev.natDegree_T K ((k : ℤ) * n)
      rw [h, natDegree_zero, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
      have : 0 < k * n := Nat.mul_pos (by omega) (by omega)
      omega
  · rintro (rfl | ⟨hn, rfl⟩)
    · rw [hTkn, hTnk]
    · rw [hneg, neg_comp, hTnk, hn.neg_one_pow, neg_one_mul]

/-! ### Chains of commuting polynomials -/

/-- The leading coefficient of a polynomial commuting with `α x² + c`. -/
theorem leadingCoeff_of_comp_comm {α c : K} (hα : α ≠ 0) {P : K[X]} (hP : 1 ≤ P.natDegree)
    (h : P.comp (C α * X ^ 2 + C c) = (C α * X ^ 2 + C c).comp P) :
    P.leadingCoeff = α ^ (P.natDegree - 1) := by
  have hq : (C α * X ^ 2 + C c).natDegree = 2 := by compute_degree!
  have hql : (C α * X ^ 2 + C c).leadingCoeff = α := by
    rw [leadingCoeff, hq]; simp
  have e := congrArg leadingCoeff h
  rw [leadingCoeff_comp (by omega), leadingCoeff_comp (by omega), hq, hql] at e
  have hP0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hP)
  obtain ⟨k, hk⟩ : ∃ k, P.natDegree = k + 1 := ⟨P.natDegree - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  rw [hk, pow_succ] at e
  have : P.leadingCoeff * (α * (α ^ k - P.leadingCoeff)) = 0 := by linear_combination e
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hP0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hα
    · exact (sub_eq_zero.mp h1).symm

/-- **Uniqueness of commuting polynomials.** Two polynomials of the same positive degree that
commute with `α x² + c`, `α ≠ 0`, are equal (Rivlin, proof of Theorem 4.4, p. 195). -/
theorem eq_of_comp_comm [CharZero K] {α c : K} (hα : α ≠ 0) {P P' : K[X]}
    (hd : P.natDegree = P'.natDegree)
    (hP : 1 ≤ P.natDegree) (h : P.comp (C α * X ^ 2 + C c) = (C α * X ^ 2 + C c).comp P)
    (h' : P'.comp (C α * X ^ 2 + C c) = (C α * X ^ 2 + C c).comp P') : P = P' := by
  by_contra hne
  set d := P - P'
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hl : P.leadingCoeff = P'.leadingCoeff := by
    rw [leadingCoeff_of_comp_comm hα hP h, leadingCoeff_of_comp_comm hα (hd ▸ hP) h', hd]
  have hlt : d.natDegree < P.natDegree := by
    refine natDegree_lt_natDegree hd0 (degree_sub_lt_left ?_ hP0 hl)
    rw [degree_eq_natDegree hP0, degree_eq_natDegree (by rintro rfl; simp at hd; omega), hd]
  have hsum : (P + P').natDegree = P.natDegree := by
    have : P + P' = C 2 * P - d := by simp only [d, map_ofNat]; ring
    rw [this, natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_C_mul two_ne_zero]),
      natDegree_C_mul two_ne_zero]
  have hsum0 : P + P' ≠ 0 := by rintro h0; rw [h0, natDegree_zero] at hsum; omega
  have key : d.comp (C α * X ^ 2 + C c) = C α * (d * (P + P')) := by
    simp only [d, sub_comp, h, h', add_comp, mul_comp, C_comp, X_pow_comp]
    ring
  have hq : (C α * X ^ 2 + C c).natDegree = 2 := by compute_degree!
  have e := congrArg natDegree key
  rw [natDegree_comp, natDegree_C_mul hα, natDegree_mul hd0 hsum0, hsum, hq] at e
  omega

/-- A cubic commutes with `x² + c` only if `c = 0` or `c = -2` (Rivlin, proof of Theorem 4.4,
p. 195). -/
theorem eq_zero_or_eq_neg_two_of_comp_comm [CharZero K] {c : K} {P : K[X]} (hP : P.natDegree = 3)
    (h : P.comp (X ^ 2 + C c) = (X ^ 2 + C c).comp P) : c = 0 ∨ c = -2 := by
  have h1 : P.comp (C 1 * X ^ 2 + C c) = (C 1 * X ^ 2 + C c).comp P := by
    rwa [C_1, one_mul]
  have hl := leadingCoeff_of_comp_comm one_ne_zero (by omega) h1
  rw [one_pow, leadingCoeff, hP] at hl
  set a := P.coeff 2
  set b := P.coeff 1
  set e := P.coeff 0
  have hPe : P = X ^ 3 + C a * X ^ 2 + C b * X + C e := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow P, hP]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hl, C_1, pow_zero, pow_one, a, b, e]
    ring
  have key : P.comp (X ^ 2 + C c) - (X ^ 2 + C c).comp P = C (-2 * a) * X ^ 5 +
      C (3 * c + a - a ^ 2 - 2 * b) * X ^ 4 + C (-(2 * e + 2 * a * b)) * X ^ 3 +
      C (3 * c ^ 2 + 2 * a * c + b - b ^ 2 - 2 * a * e) * X ^ 2 + C (-2 * b * e) * X +
      C (c ^ 3 + a * c ^ 2 + b * c + e - e ^ 2 - c) := by
    rw [hPe]
    simp only [add_comp, mul_comp, C_comp, X_pow_comp, X_comp, map_add, map_sub, map_mul, map_neg,
      map_pow, map_ofNat]
    ring
  rw [h, sub_self] at key
  have c5 := congrArg (fun p : K[X] ↦ p.coeff 5) key
  have c4 := congrArg (fun p : K[X] ↦ p.coeff 4) key
  have c3 := congrArg (fun p : K[X] ↦ p.coeff 3) key
  have c2 := congrArg (fun p : K[X] ↦ p.coeff 2) key
  have c0 := congrArg (fun p : K[X] ↦ p.coeff 0) key
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c5 c4 c3 c2 c0
  norm_num at c5 c4 c3 c2 c0
  have hc : c * (c + 2) = 0 := by
    rw [c5] at c4 c2
    linear_combination (-4 / 3 : K) * c2 + (2 / 3 : K) * (b - 1 + 3 * c / 2) * c4
  rcases mul_eq_zero.mp hc with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (eq_neg_of_add_eq_zero_left h0)

section Conj

variable {l m : K[X]}

/-- Conjugation by an invertible linear polynomial respects composition. -/
theorem conj_comp_conj (hml : m.comp l = X) (f g : K[X]) :
    ((l.comp f).comp m).comp ((l.comp g).comp m) = (l.comp (f.comp g)).comp m := by
  simp only [comp_assoc]
  rw [← comp_assoc m l, hml, X_comp]

/-- The conjugate `λ ∘ f ∘ λ⁻¹` satisfies `(λ ∘ f ∘ λ⁻¹) ∘ λ = λ ∘ f`. -/
theorem conj_comp_self (hml : m.comp l = X) (f : K[X]) :
    ((l.comp f).comp m).comp l = l.comp f := by
  rw [comp_assoc, hml, comp_X]

/-- Conjugation by an invertible linear polynomial preserves the degree. -/
theorem natDegree_conj (hlm : l.comp m = X) (hl : l.natDegree = 1) (f : K[X]) :
    ((l.comp f).comp m).natDegree = f.natDegree := by
  have hm : m.natDegree = 1 := by
    have := congrArg natDegree hlm
    rwa [natDegree_comp, hl, one_mul, natDegree_X] at this
  rw [natDegree_comp, natDegree_comp, hl, hm, one_mul, mul_one]

end Conj

/-- A quadratic polynomial is conjugate, by an invertible linear polynomial, to `x² + c`. -/
theorem exists_conj_X_sq_add_C [CharZero K] {p : K[X]} (hp : p.natDegree = 2) :
    ∃ l m : K[X], ∃ c : K, l.natDegree = 1 ∧ l.comp m = X ∧ m.comp l = X ∧
      l.comp p = (X ^ 2 + C c).comp l := by
  set a := p.coeff 2
  set β := p.coeff 1 / 2
  set e := p.coeff 0
  have ha : a ≠ 0 := by
    simp only [a, ← hp, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hp
  have hpe : p = C a * X ^ 2 + C (2 * β) * X + C e := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow p, hp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, a, β, e,
      mul_div_cancel₀ _ (two_ne_zero (α := K))]
    ring
  refine ⟨C a * X + C β, C a⁻¹ * (X - C β), a * e + β - β ^ 2, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_add_C, natDegree_C_mul_X _ ha]
  · simp only [add_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1,
      one_mul, sub_add_cancel]
  · simp only [mul_comp, sub_comp, C_comp, X_comp, add_sub_cancel_right, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ ha, C_1, one_mul]
  · rw [hpe, add_comp (p := X ^ 2), C_comp]
    simp only [add_comp, mul_comp, C_comp, X_comp, X_pow_comp, map_add, map_sub, map_mul, map_pow,
      map_ofNat]
    ring

variable (K) in
/-- `Tⱼ` commutes with `T₂ = 2x² - 1`. -/
theorem chebyshev_T_comp_comm (j : ℕ) :
    (Chebyshev.T K j).comp (C (2 : K) * X ^ 2 + C (-1 : K)) =
      (C (2 : K) * X ^ 2 + C (-1 : K)).comp (Chebyshev.T K j) := by
  have h2 : C (2 : K) * X ^ 2 + C (-1 : K) = Chebyshev.T K (2 : ℕ) := by
    rw [Nat.cast_ofNat, Chebyshev.T_two, map_neg, C_1, map_ofNat, sub_eq_add_neg]
  rw [h2, ← Chebyshev.T_mul, ← Chebyshev.T_mul, mul_comm]

/-- The chain lemma in the normalized case `p₂ = x² + c` (Rivlin, Theorem 4.4, pp. 195–196). -/
theorem exists_chain_eq_of_comp_eq [CharZero K] {P : ℕ → K[X]} {c : K}
    (hdeg : ∀ j, 1 ≤ j → (P j).natDegree = j)
    (hcomm : ∀ j, 1 ≤ j → (P j).comp (X ^ 2 + C c) = (X ^ 2 + C c).comp (P j)) :
    ∃ l : K[X], l.natDegree = 1 ∧
      ((∀ j, 1 ≤ j → l.comp (P j) = (X ^ j).comp l) ∨
        ∀ j, 1 ≤ j → l.comp (P j) = (Chebyshev.T K j).comp l) := by
  have hcomm1 : ∀ j, 1 ≤ j →
      (P j).comp (C 1 * X ^ 2 + C c) = (C 1 * X ^ 2 + C c).comp (P j) := by
    simpa only [C_1, one_mul] using hcomm
  rcases eq_zero_or_eq_neg_two_of_comp_comm (hdeg 3 (by norm_num)) (hcomm 3 (by norm_num))
    with rfl | rfl
  · refine ⟨X, natDegree_X, Or.inl fun j hj ↦ ?_⟩
    have hXj : (X ^ j : K[X]).comp (C (1 : K) * X ^ 2 + C (0 : K)) =
        (C (1 : K) * X ^ 2 + C (0 : K)).comp (X ^ j) := by
      simp only [C_1, C_0, one_mul, add_zero, X_pow_comp, ← pow_mul, mul_comm]
    rw [X_comp, comp_X, eq_of_comp_comm one_ne_zero (by rw [hdeg j hj, natDegree_X_pow])
      (by rw [hdeg j hj]; exact hj) (hcomm1 j hj) hXj]
  · set L : K[X] := C 2⁻¹ * X
    set L' : K[X] := C 2 * X
    have hLL' : L.comp L' = X := by
      simp only [L, L', mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ (two_ne_zero (α := K)), C_1, one_mul]
    have hL'L : L'.comp L = X := by
      simp only [L, L', mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ (two_ne_zero (α := K)), C_1, one_mul]
    have hL : L.natDegree = 1 := natDegree_C_mul_X _ (inv_ne_zero two_ne_zero)
    have hq : (L.comp (X ^ 2 + C (-2))).comp L' = C (2 : K) * X ^ 2 + C (-1 : K) := by
      simp only [L, L', mul_comp, C_comp, X_comp, add_comp, X_pow_comp, mul_pow, ← C_pow, mul_add,
        ← mul_assoc, ← C_mul]
      norm_num
    refine ⟨L, hL, Or.inr fun j hj ↦ ?_⟩
    have hR : ((L.comp (P j)).comp L').comp (C (2 : K) * X ^ 2 + C (-1 : K)) =
        (C (2 : K) * X ^ 2 + C (-1 : K)).comp ((L.comp (P j)).comp L') := by
      rw [← hq, conj_comp_conj hL'L, conj_comp_conj hL'L, hcomm j hj]
    have hT := eq_of_comp_comm two_ne_zero (by
      rw [natDegree_conj hLL' hL, hdeg j hj, Chebyshev.natDegree_T, Int.natAbs_natCast])
      (by rw [natDegree_conj hLL' hL, hdeg j hj]; exact hj) hR (chebyshev_T_comp_comm K j)
    rw [← hT, conj_comp_self hL'L]

/-- **Chains of commuting polynomials.** If `(pⱼ)_{j ≥ 1}` are pairwise commuting polynomials over a
field `K` of characteristic zero with `deg pⱼ = j`, then for some linear `λ ∈ K[x]` either
`λ ∘ pⱼ = xʲ ∘ λ` for all `j ≥ 1` or `λ ∘ pⱼ = Tⱼ ∘ λ` for all `j ≥ 1` (Rivlin, Theorem 4.4, pp.
195–196). The value `p 0` plays no role. -/
theorem exists_chain_eq [CharZero K] {p : ℕ → K[X]} (hdeg : ∀ j, 1 ≤ j → (p j).natDegree = j)
    (hcomm : ∀ i j, 1 ≤ i → 1 ≤ j → (p i).comp (p j) = (p j).comp (p i)) :
    ∃ l : K[X], l.natDegree = 1 ∧
      ((∀ j, 1 ≤ j → l.comp (p j) = (X ^ j).comp l) ∨
        ∀ j, 1 ≤ j → l.comp (p j) = (Chebyshev.T K j).comp l) := by
  obtain ⟨l₀, m, c, hl₀, hl₀m, hml₀, hq⟩ := exists_conj_X_sq_add_C (hdeg 2 (by norm_num))
  set P : ℕ → K[X] := fun j ↦ (l₀.comp (p j)).comp m
  have hP2 : P 2 = X ^ 2 + C c := by
    simp only [P]
    rw [hq, comp_assoc, hl₀m, comp_X]
  obtain ⟨l, hl, H⟩ := exists_chain_eq_of_comp_eq (P := P) (c := c)
    (fun j hj ↦ by simp only [P]; rw [natDegree_conj hl₀m hl₀, hdeg j hj])
    (fun j hj ↦ by
      rw [← hP2]
      simp only [P]
      rw [conj_comp_conj hml₀, conj_comp_conj hml₀, hcomm j 2 hj (by norm_num)])
  have key : ∀ j (Q : K[X]), l.comp (P j) = Q.comp l →
      (l.comp l₀).comp (p j) = Q.comp (l.comp l₀) := by
    intro j Q hQ
    rw [comp_assoc, ← conj_comp_self hml₀ (p j), ← comp_assoc, hQ, comp_assoc]
  refine ⟨l.comp l₀, by rw [natDegree_comp, hl, hl₀], ?_⟩
  rcases H with H | H
  · exact Or.inl fun j hj ↦ key j _ (H j hj)
  · exact Or.inr fun j hj ↦ key j _ (H j hj)

variable (K) in
/-- **The normal forms commute.** The pairs `(xᵐ, ε xⁿ)` with `εᵐ⁻¹ = 1`, `(σ Tₘ, τ Tₙ)` with
`σ, τ ∈ {1, -1}` and `σⁿ⁻¹ = τᵐ⁻¹`, and `(ε₁ R^{∘k}, ε₂ R^{∘l})` with `R = x P(x^q)`, `q ≥ 1` and
`ε₁^q = ε₂^q = 1`, all commute, for `m, n ≥ 1` (Prasolov, Theorem 3.4.4, p. 103). -/
theorem commute_of_ritt_normalForm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ ε : K, ε ^ (m - 1) = 1 →
        (X ^ m : K[X]).comp (C ε * X ^ n) = (C ε * X ^ n).comp (X ^ m)) ∧
      (∀ σ τ : K, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → σ ^ (n - 1) = τ ^ (m - 1) →
        (C σ * Chebyshev.T K m).comp (C τ * Chebyshev.T K n) =
          (C τ * Chebyshev.T K n).comp (C σ * Chebyshev.T K m)) ∧
      ∀ (P : K[X]) (q k l : ℕ) (ε₁ ε₂ : K), 1 ≤ q → ε₁ ^ q = 1 → ε₂ ^ q = 1 →
        (C ε₁ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X).comp
            (C ε₂ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X) =
          (C ε₂ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X).comp
            (C ε₁ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X) := by
  refine ⟨fun ε hε ↦ ?_, fun σ τ hσ hτ hστ ↦ ?_, fun P q k l ε₁ ε₂ _ h₁ h₂ ↦ ?_⟩
  · have : ε ^ m = ε := by
      rw [← Nat.sub_add_cancel hm, pow_succ, hε, one_mul]
    simp only [pow_comp, X_comp, mul_comp, C_comp, mul_pow, ← C_pow, this, ← pow_mul,
      mul_comm m n]
  · have hστ' : σ * τ ^ m = τ * σ ^ n := by
      rw [← Nat.sub_add_cancel hm, ← Nat.sub_add_cancel hn, pow_succ, pow_succ, ← hστ]
      ring
    rw [mul_comp, C_comp, mul_comp, C_comp, chebyshev_T_comp_C_mul hτ, chebyshev_T_comp_C_mul hσ,
      ← Chebyshev.T_mul, ← Chebyshev.T_mul, mul_comm (n : ℤ), ← mul_assoc, ← mul_assoc,
      ← C_mul, ← C_mul, hστ']
  · rw [mul_comp, C_comp, mul_comp, C_comp, iterate_comp_X_comp_C_mul P h₂,
      iterate_comp_X_comp_C_mul P h₁, ← iterate_comp_X, ← iterate_comp_X,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm l k]
    ring

end Polynomial

end POLY
