/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.Basic
public import POLY.Composition.Commuting
public import POLY.Composition.CommutingRatio
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.GroupTheory.OrderOfElement

/-!
# Ritt's normal forms of commuting pairs

This file introduces the predicate `POLY.Polynomial.RittCommutingNormalForm f g` expressing the
conclusion of Ritt's theorem on commuting polynomials: `(f, g)` is conjugate to
`(xᵐ, ε xⁿ)` with `εᵐ⁻¹ = 1`, to `(σ Tₘ, τ Tₙ)` with `σ, τ = ±1` and `σⁿ⁻¹ = τᵐ⁻¹`, or to
`(ε₁ R^{∘k}, ε₂ R^{∘l})` with `R = x P(x^q)` and `ε₁^q = ε₂^q = 1`. It records how the normal
forms behave under the steps of the Euclidean descent `g = g₁ ∘ f` used in the proof of Ritt's
theorem, and proves the normal form when one polynomial is linear.

## Main definitions

* `POLY.Polynomial.RittCommutingNormalForm`: the conclusion of Ritt's theorem.

## Main results

* `POLY.Polynomial.rittCommutingNormalForm_of_isConjugate_monomial`,
  `POLY.Polynomial.rittCommutingNormalForm_of_isConjugate_chebyshev`: commuting pairs conjugate to
  monomials or to signed Chebyshev polynomials are in normal form.
* `POLY.Polynomial.rittCommutingNormalForm_of_natDegree_eq_one`: the normal form when `g` is
  linear.
* `POLY.Polynomial.RittCommutingNormalForm.comp_right`,
  `POLY.Polynomial.RittCommutingNormalForm.comp_left`: the normal form of `(f, g₁)` gives that of
  `(f, g₁ ∘ f)`, and that of `(g, f₁)` gives that of `(f₁ ∘ g, g)`.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K]

/-- The conclusion of **Ritt's theorem on commuting polynomials**: `(f, g)` is conjugate to
`(xᵐ, ε xⁿ)` with `εᵐ⁻¹ = 1`, to `(σ Tₘ, τ Tₙ)` with `σ, τ ∈ {1, -1}` and `σⁿ⁻¹ = τᵐ⁻¹`, or to
`(ε₁ R^{∘k}, ε₂ R^{∘l})` where `R = x P(x^q)`, `q ≥ 1` and `ε₁^q = ε₂^q = 1`; here
`m = deg f` and `n = deg g`. -/
def RittCommutingNormalForm (f g : K[X]) : Prop :=
  (∃ ε : K, ε ^ (f.natDegree - 1) = 1 ∧
      IsConjugate f g (X ^ f.natDegree) (C ε * X ^ g.natDegree)) ∨
    (∃ σ τ : K, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      σ ^ (g.natDegree - 1) = τ ^ (f.natDegree - 1) ∧
      IsConjugate f g (C σ * Chebyshev.T K f.natDegree) (C τ * Chebyshev.T K g.natDegree)) ∨
    ∃ (P : K[X]) (q k l : ℕ) (ε₁ ε₂ : K), 1 ≤ q ∧ ε₁ ^ q = 1 ∧ ε₂ ^ q = 1 ∧
      IsConjugate f g (C ε₁ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X)
        (C ε₂ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X)

/-- The defining property of `POLY.Polynomial.RittCommutingNormalForm`. -/
theorem rittCommutingNormalForm_iff {f g : K[X]} :
    RittCommutingNormalForm f g ↔
      (∃ ε : K, ε ^ (f.natDegree - 1) = 1 ∧
          IsConjugate f g (X ^ f.natDegree) (C ε * X ^ g.natDegree)) ∨
        (∃ σ τ : K, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
          σ ^ (g.natDegree - 1) = τ ^ (f.natDegree - 1) ∧
          IsConjugate f g (C σ * Chebyshev.T K f.natDegree) (C τ * Chebyshev.T K g.natDegree)) ∨
        ∃ (P : K[X]) (q k l : ℕ) (ε₁ ε₂ : K), 1 ≤ q ∧ ε₁ ^ q = 1 ∧ ε₂ ^ q = 1 ∧
          IsConjugate f g (C ε₁ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X)
            (C ε₂ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X) :=
  Iff.rfl

/-! ### Conjugation -/

/-- Conjugation by a linear polynomial preserves the degree. -/
theorem natDegree_eq_of_comp_eq_comp {l f f₀ : K[X]} (hl : l.natDegree = 1)
    (h : l.comp f = f₀.comp l) : f₀.natDegree = f.natDegree := by
  have e := congrArg natDegree h
  rwa [natDegree_comp, natDegree_comp, hl, one_mul, mul_one, eq_comm] at e

/-- Conjugation by a linear polynomial respects composition. -/
theorem comp_comp_eq_of_comp_eq {l a b a₀ b₀ : K[X]} (ha : l.comp a = a₀.comp l)
    (hb : l.comp b = b₀.comp l) : l.comp (a.comp b) = (a₀.comp b₀).comp l := by
  rw [← comp_assoc, ha, comp_assoc, hb, comp_assoc]

/-- Conjugate pairs: composition of conjugations. -/
theorem IsConjugate.trans {f g f₁ g₁ f₀ g₀ : K[X]} (h₁ : IsConjugate f g f₁ g₁)
    (h₂ : IsConjugate f₁ g₁ f₀ g₀) : IsConjugate f g f₀ g₀ := by
  obtain ⟨l₁, hl₁, hf₁, hg₁⟩ := isConjugate_iff.mp h₁
  obtain ⟨l₂, hl₂, hf₂, hg₂⟩ := isConjugate_iff.mp h₂
  refine isConjugate_iff.mpr ⟨l₂.comp l₁, by rw [natDegree_comp, hl₁, hl₂], ?_, ?_⟩
  · rw [comp_assoc, hf₁, ← comp_assoc, hf₂, comp_assoc]
  · rw [comp_assoc, hg₁, ← comp_assoc, hg₂, comp_assoc]

/-- Conjugate pairs: exchanging the two polynomials. -/
theorem IsConjugate.swap {f g f₀ g₀ : K[X]} (h : IsConjugate f g f₀ g₀) :
    IsConjugate g f g₀ f₀ := by
  obtain ⟨l, hl, hf, hg⟩ := isConjugate_iff.mp h
  exact isConjugate_iff.mpr ⟨l, hl, hg, hf⟩

/-- Conjugation preserves commutation. -/
theorem IsConjugate.comp_comm {f g f₀ g₀ : K[X]} (h : IsConjugate f g f₀ g₀)
    (hfg : f.comp g = g.comp f) : f₀.comp g₀ = g₀.comp f₀ := by
  obtain ⟨l, hl, hf, hg⟩ := isConjugate_iff.mp h
  refine comp_right_cancel (h := l) ?_ (by omega)
  rw [← comp_comp_eq_of_comp_eq hf hg, ← comp_comp_eq_of_comp_eq hg hf, hfg]

/-- A conjugate of `(f, g)` gives a conjugate of `(f, g ∘ f)`. -/
theorem IsConjugate.comp_right {f g f₀ g₀ : K[X]} (h : IsConjugate f g f₀ g₀) :
    IsConjugate f (g.comp f) f₀ (g₀.comp f₀) := by
  obtain ⟨l, hl, hf, hg⟩ := isConjugate_iff.mp h
  exact isConjugate_iff.mpr ⟨l, hl, hf, comp_comp_eq_of_comp_eq hg hf⟩

/-! ### Normal forms from monomials and Chebyshev polynomials -/

/-- `ε xⁿ ∘ a xᵐ = ε aⁿ x^{nm}`. -/
theorem C_mul_X_pow_comp_C_mul_X_pow (a b : K) (m n : ℕ) :
    (C b * X ^ n).comp (C a * X ^ m) = C (b * a ^ n) * X ^ (n * m) := by
  simp only [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul,
    mul_comm m n]

/-- **Monomial pairs.** Over an algebraically closed field: if commuting `f, g` with
`deg f ≥ 2` are conjugate to `(a xⁱ, b xʲ)` with `a, b ≠ 0` and `deg g ≥ 1`, then `(f, g)` is in
Ritt's normal form `(xᵐ, ε xⁿ)`. -/
theorem rittCommutingNormalForm_of_isConjugate_monomial [IsAlgClosed K] {f g : K[X]}
    {a b : K} {i j : ℕ} (hf : 2 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) (ha : a ≠ 0) (hb : b ≠ 0)
    (hfg : f.comp g = g.comp f) (h : IsConjugate f g (C a * X ^ i) (C b * X ^ j)) :
    RittCommutingNormalForm f g := by
  obtain ⟨l, hl, hfl, hgl⟩ := isConjugate_iff.mp h
  have hi : i = f.natDegree := by
    have := natDegree_eq_of_comp_eq_comp hl hfl
    rwa [natDegree_C_mul_X_pow _ _ ha] at this
  have hj : j = g.natDegree := by
    have := natDegree_eq_of_comp_eq_comp hl hgl
    rwa [natDegree_C_mul_X_pow _ _ hb] at this
  subst hi hj
  set m := f.natDegree
  set n := g.natDegree
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < m - 1)
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hw; exact ha hw.symm
  have hwm : w ^ m = w * a := by rw [← hw, ← pow_succ', Nat.sub_add_cancel (by omega)]
  set ε := b / w ^ (n - 1)
  have hcf : (C w * X).comp (C a * X ^ m) = (X ^ m).comp (C w * X) := by
    simp only [mul_comp, C_comp, X_comp, X_pow_comp, mul_pow, ← C_pow, hwm, C_mul, mul_assoc]
  have hcg : (C w * X).comp (C b * X ^ n) = (C ε * X ^ n).comp (C w * X) := by
    simp only [mul_comp, C_comp, X_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    congr 2
    have hwn : w ^ n = w ^ (n - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [ε]
    rw [hwn]
    field_simp
  have hconj : IsConjugate f g (X ^ m) (C ε * X ^ n) :=
    IsConjugate.trans (isConjugate_iff.mpr ⟨l, hl, hfl, hgl⟩)
      (isConjugate_iff.mpr ⟨C w * X, natDegree_C_mul_X _ hw0, hcf, hcg⟩)
  refine rittCommutingNormalForm_iff.mpr (Or.inl ⟨ε, ?_, hconj⟩)
  have hc := hconj.comp_comm hfg
  have e := congrArg (fun p ↦ p.coeff (m * n)) hc
  have hε0 : ε ≠ 0 := div_ne_zero hb (pow_ne_zero _ hw0)
  simp only [X_pow_comp, mul_comp, C_comp, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul,
    coeff_X_pow, mul_comm n m, ↓reduceIte, mul_one] at e
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ] at e
  exact (mul_eq_right₀ hε0).mp e

/-- `Tⱼ ∘ σ Tᵢ = σʲ T_{ij}` for `σ = ±1`. -/
theorem chebyshev_T_comp_C_mul_chebyshev_T {σ : K} (hσ : σ = 1 ∨ σ = -1) (i j : ℕ) :
    (Chebyshev.T K j).comp (C σ * Chebyshev.T K i) = C (σ ^ j) * Chebyshev.T K (j * i) := by
  rw [chebyshev_T_comp_C_mul hσ, Chebyshev.T_mul]

/-- `σ = ±1` when `σ² = 1`. -/
theorem eq_one_or_eq_neg_one_of_sq_eq_one {σ : K} (h : σ ^ 2 = 1) : σ = 1 ∨ σ = -1 :=
  (mul_self_eq_one_iff (a := σ)).mp (by rw [← pow_two]; exact h)

/-- **Chebyshev pairs.** If commuting `f, g` with `deg f ≥ 1` and `deg g ≥ 1` are conjugate to
`(σ Tᵢ, τ Tⱼ)` with `σ, τ = ±1`, then `(f, g)` is in Ritt's normal form `(σ Tₘ, τ Tₙ)`. -/
theorem rittCommutingNormalForm_of_isConjugate_chebyshev [CharZero K] {f g : K[X]} {σ τ : K}
    {i j : ℕ}
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hfg : f.comp g = g.comp f)
    (h : IsConjugate f g (C σ * Chebyshev.T K i) (C τ * Chebyshev.T K j)) :
    RittCommutingNormalForm f g := by
  have hdeg : ∀ (s : K) (k : ℕ), (s = 1 ∨ s = -1) →
      (C s * Chebyshev.T K k).natDegree = k := fun s k hs ↦ by
    rw [natDegree_C_mul (by rcases hs with rfl | rfl <;> norm_num), Chebyshev.natDegree_T]
    simp
  obtain ⟨l, hl, hfl, hgl⟩ := isConjugate_iff.mp h
  have hi : i = f.natDegree := by
    have := natDegree_eq_of_comp_eq_comp hl hfl
    rwa [hdeg _ _ hσ] at this
  have hj : j = g.natDegree := by
    have := natDegree_eq_of_comp_eq_comp hl hgl
    rwa [hdeg _ _ hτ] at this
  subst hi hj
  refine rittCommutingNormalForm_iff.mpr
    (Or.inr (Or.inl ⟨σ, τ, hσ, hτ, ?_, isConjugate_iff.mpr ⟨l, hl, hfl, hgl⟩⟩))
  have hc := IsConjugate.comp_comm (isConjugate_iff.mpr ⟨l, hl, hfl, hgl⟩) hfg
  simp only [mul_comp, C_comp] at hc
  rw [chebyshev_T_comp_C_mul_chebyshev_T hτ, chebyshev_T_comp_C_mul_chebyshev_T hσ,
    mul_comm ((g.natDegree : ℤ))] at hc
  have hT : Chebyshev.T K ((f.natDegree : ℤ) * g.natDegree) ≠ 0 := by
    intro h0
    have := Chebyshev.leadingCoeff_T K ((f.natDegree : ℤ) * g.natDegree)
    rw [h0, leadingCoeff_zero] at this
    exact (pow_ne_zero _ two_ne_zero) this.symm
  have e : σ * τ ^ f.natDegree = τ * σ ^ g.natDegree := by
    refine C_injective (mul_right_cancel₀ hT ?_)
    rw [C_mul, C_mul]
    linear_combination hc
  have hστ : σ * τ ≠ 0 := by rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  rw [← Nat.sub_add_cancel hf, ← Nat.sub_add_cancel hg, pow_succ, pow_succ] at e
  exact (mul_left_cancel₀ hστ (by linear_combination e)).symm

/-! ### The linear case -/

/-- The coefficients of `R(εx)`. -/
theorem coeff_comp_C_mul_X (R : K[X]) (ε : K) (j : ℕ) :
    (R.comp (C ε * X)).coeff j = ε ^ j * R.coeff j := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc,
      ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]; ring
    · ring

/-- A polynomial with `R(0) = 0` whose nonzero coefficients sit in degrees `≡ 1 (mod q)` has the
form `x P(x^q)`. -/
theorem exists_eq_X_mul_comp_X_pow {R : K[X]} {q : ℕ} (hq : 0 < q)
    (h : ∀ j, R.coeff j ≠ 0 → 1 ≤ j ∧ q ∣ j - 1) : ∃ P : K[X], R = X * P.comp (X ^ q) := by
  have h0 : R.coeff 0 = 0 := by
    by_contra h0
    exact absurd (h 0 h0).1 (by norm_num)
  obtain ⟨S, rfl⟩ := X_dvd_iff.mpr h0
  refine ⟨contract q S, ?_⟩
  congr 1
  rw [← expand_eq_comp_X_pow]
  ext k
  rw [coeff_expand hq, coeff_contract hq.ne']
  split_ifs with hk
  · rw [Nat.div_mul_cancel hk]
  · by_contra hS
    have := h (k + 1) (by rwa [coeff_X_mul])
    exact hk (by simpa using this.2)

/-- A polynomial `R` of degree `≥ 2` with `R(εx) = ε R(x)`, `ε ≠ 0`, and `R(0) = 0` has the form
`x P(x^q)` with `q ≥ 1` and `ε^q = 1`. -/
theorem exists_eq_X_mul_comp_X_pow_of_comp_C_mul_X {R : K[X]} {ε : K} (hε0 : ε ≠ 0)
    (hR : 2 ≤ R.natDegree) (hR0 : R.coeff 0 = 0) (h : R.comp (C ε * X) = C ε * R) :
    ∃ (P : K[X]) (q : ℕ), 1 ≤ q ∧ ε ^ q = 1 ∧ R = X * P.comp (X ^ q) := by
  have hc : ∀ j, R.coeff j ≠ 0 → ε ^ j = ε := fun j hj ↦ by
    have := congrArg (fun p ↦ p.coeff j) h
    simp only [coeff_comp_C_mul_X, coeff_C_mul] at this
    exact mul_right_cancel₀ hj this
  have hlc : R.coeff R.natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hR)
  have hfin : IsOfFinOrder ε := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨R.natDegree - 1, by omega, ?_⟩
    have := hc _ hlc
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ R.natDegree), pow_succ] at this
    exact (mul_eq_right₀ hε0).mp this
  obtain ⟨P, hP⟩ := exists_eq_X_mul_comp_X_pow hfin.orderOf_pos (R := R) fun j hj ↦ by
    have hj1 : 1 ≤ j := by
      by_contra hj0
      rw [show j = 0 by omega] at hj
      exact hj hR0
    refine ⟨hj1, orderOf_dvd_of_pow_eq_one ?_⟩
    have := hc j hj
    rw [← Nat.sub_add_cancel hj1, pow_succ] at this
    exact (mul_eq_right₀ hε0).mp this
  exact ⟨P, orderOf ε, hfin.orderOf_pos, pow_orderOf_eq_one ε, hP⟩

/-- A polynomial commuting with a translation `x + b`, `b ≠ 0`, is linear. -/
theorem natDegree_le_one_of_comp_X_add_C [CharZero K] {f : K[X]} {b : K} (hb : b ≠ 0)
    (h : f.comp (X + C b) = (X + C b).comp f) : f.natDegree ≤ 1 := by
  have hk : ∀ k : ℕ, f.eval (k * b) = f.eval 0 + k * b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := congrArg (eval ((k : K) * b)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at this
      push_cast
      rw [add_mul, one_mul, this, ih]
      ring
  have hfeq : f = X + C (f.eval 0) := by
    refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ (Set.infinite_range_of_injective
      (f := fun k : ℕ ↦ (k : K) * b) fun i j hij ↦ by
        simpa [mul_left_inj' hb] using hij))
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_add, eval_X, eval_C, hk]
    ring
  rw [hfeq]
  exact (natDegree_add_C).le.trans natDegree_X_le

/-- **The linear case.** Over an algebraically closed field of characteristic zero: if `f` with
`deg f ≥ 2` commutes with a linear polynomial `g`, then `(f, g)` is conjugate to `(R, εx)` with
`R = x P(x^q)` and `ε^q = 1`; this is Ritt's normal form with `k = 1` and `l = 0`. -/
theorem rittCommutingNormalForm_of_natDegree_eq_one [IsAlgClosed K] [CharZero K] {f g : K[X]}
    (hf : 2 ≤ f.natDegree)
    (hg : g.natDegree = 1) (hfg : f.comp g = g.comp f) : RittCommutingNormalForm f g := by
  set a := g.coeff 1
  set b := g.coeff 0
  have hge : g = C a * X + C b := eq_X_add_C_of_natDegree_le_one hg.le
  have ha : a ≠ 0 := by
    rw [show a = g.leadingCoeff by rw [leadingCoeff, hg]]
    exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hg)
  -- a fixed point of `g`, which is also fixed by `f` when `g = x`
  obtain ⟨z, hz, hfz⟩ : ∃ z : K, a * z + b = z ∧ (a = 1 → f.eval z = z) := by
    by_cases ha1 : a = 1
    · have hb : b = 0 := by
        by_contra hb
        have h1 : f.comp (X + C b) = (X + C b).comp f := by
          rw [← one_mul X, ← C_1, ← ha1, ← hge, hfg]
        have := natDegree_le_one_of_comp_X_add_C hb h1
        omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (f - X) (by
        rw [degree_eq_natDegree (by rintro h0; rw [sub_eq_zero] at h0; rw [h0] at hf; simp at hf),
          natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)]
        exact_mod_cast (by omega : f.natDegree ≠ 0))
      refine ⟨z, by rw [ha1, hb]; ring, fun _ ↦ ?_⟩
      simpa [sub_eq_zero] using hz
    · refine ⟨b / (1 - a), ?_, fun h ↦ absurd h ha1⟩
      field_simp [sub_ne_zero.mpr (Ne.symm ha1)]
      ring
  set l : K[X] := X - C z
  set l' : K[X] := X + C z
  have hl : l.natDegree = 1 := natDegree_X_sub_C z
  have hl'l : l'.comp l = X := by simp [l, l']
  set R := (l.comp f).comp l'
  have hRf : l.comp f = R.comp l := by rw [comp_assoc, hl'l, comp_X]
  have hRg : l.comp g = (C a * X).comp l := by
    have hz' : C b = C z - C a * C z := by
      simp only [← C_mul, ← C_sub]
      congr 1
      linear_combination hz
    rw [hge]
    simp only [l, sub_comp, mul_comp, C_comp, X_comp]
    linear_combination hz'
  have hconj : IsConjugate f g R (C a * X) := isConjugate_iff.mpr ⟨l, hl, hRf, hRg⟩
  have hcomm := hconj.comp_comm hfg
  rw [mul_comp, C_comp, X_comp] at hcomm
  have hRdeg : R.natDegree = f.natDegree := natDegree_eq_of_comp_eq_comp hl hRf
  have hR0 : R.coeff 0 = 0 := by
    by_cases ha1 : a = 1
    · rw [coeff_zero_eq_eval_zero]
      simp [R, l, l', eval_comp, hfz ha1]
    · have := congrArg (fun p ↦ p.coeff 0) hcomm
      simp only [coeff_comp_C_mul_X, pow_zero, one_mul, coeff_C_mul] at this
      have h2 : R.coeff 0 * (1 - a) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr (Ne.symm ha1))
  obtain ⟨P, q, hq, haq, hRP⟩ :=
    exists_eq_X_mul_comp_X_pow_of_comp_C_mul_X ha (hRdeg ▸ hf) hR0 hcomm
  refine rittCommutingNormalForm_iff.mpr (Or.inr (Or.inr ⟨P, q, 1, 0, 1, a, hq, one_pow q, haq,
    ?_⟩))
  simpa [← hRP] using hconj

/-! ### Composing normal forms -/

/-- `τ Tⱼ ∘ σ Tᵢ = τ σʲ T_{ji}` for `σ = ±1`. -/
theorem C_mul_chebyshev_T_comp_C_mul_chebyshev_T {σ : K} (hσ : σ = 1 ∨ σ = -1) (τ : K)
    (i j : ℕ) : (C τ * Chebyshev.T K j).comp (C σ * Chebyshev.T K i) =
      C (τ * σ ^ j) * Chebyshev.T K ((j * i : ℕ) : ℤ) := by
  rw [mul_comp, C_comp, chebyshev_T_comp_C_mul_chebyshev_T hσ, ← mul_assoc, ← C_mul]
  push_cast
  rfl

/-- `ε₂ R^{∘l} ∘ ε₁ R^{∘k} = ε₂ ε₁ R^{∘(k + l)}` for `R = x P(x^q)` and `ε₁^q = 1`. -/
theorem C_mul_iterate_comp_C_mul_iterate (P : K[X]) {q : ℕ} {ε₁ : K} (h₁ : ε₁ ^ q = 1)
    (ε₂ : K) (k l : ℕ) : (C ε₂ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X).comp
        (C ε₁ * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X) =
      C (ε₂ * ε₁) * (fun h : K[X] ↦ h.comp (X * P.comp (X ^ q)))^[k + l] X := by
  rw [mul_comp, C_comp, iterate_comp_X_comp_C_mul P h₁, ← iterate_comp_X,
    ← Function.iterate_add_apply, ← mul_assoc, ← C_mul]

/-- The normal form of `(f, g₁)` gives the normal form of `(f, g₁ ∘ f)`. -/
theorem RittCommutingNormalForm.comp_right [IsAlgClosed K] [CharZero K] {f g₁ : K[X]}
    (hf : 2 ≤ f.natDegree) (hg₁ : 1 ≤ g₁.natDegree) (h : RittCommutingNormalForm f g₁)
    (hfg : f.comp (g₁.comp f) = (g₁.comp f).comp f) : RittCommutingNormalForm f (g₁.comp f) := by
  have hdeg : 1 ≤ (g₁.comp f).natDegree := by rw [natDegree_comp]; nlinarith
  rcases rittCommutingNormalForm_iff.mp h with ⟨ε, hε, hc⟩ | ⟨σ, τ, hσ, hτ, -, hc⟩ |
    ⟨P, q, k, l, ε₁, ε₂, hq, h₁, h₂, hc⟩
  · have hε0 : ε ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hε; exact zero_ne_one hε
    have := hc.comp_right
    rw [← one_mul (X ^ f.natDegree), ← C_1, C_mul_X_pow_comp_C_mul_X_pow] at this
    exact rittCommutingNormalForm_of_isConjugate_monomial hf hdeg one_ne_zero
      (by simpa using hε0) hfg this
  · have := hc.comp_right
    rw [C_mul_chebyshev_T_comp_C_mul_chebyshev_T hσ] at this
    refine rittCommutingNormalForm_of_isConjugate_chebyshev (by omega) hdeg hσ ?_ hfg this
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      rcases neg_one_pow_eq_or K g₁.natDegree with h | h <;> simp [h]
  · have := hc.comp_right
    rw [C_mul_iterate_comp_C_mul_iterate P h₁] at this
    exact rittCommutingNormalForm_iff.mpr (Or.inr (Or.inr ⟨P, q, k, k + l, ε₁, ε₂ * ε₁, hq, h₁,
      by rw [mul_pow, h₁, h₂, one_mul], this⟩))

/-- The normal form of `(g, f₁)` gives the normal form of `(f₁ ∘ g, g)`. -/
theorem RittCommutingNormalForm.comp_left [IsAlgClosed K] [CharZero K] {g f₁ : K[X]}
    (hg : 2 ≤ g.natDegree) (hf₁ : 1 ≤ f₁.natDegree) (h : RittCommutingNormalForm g f₁)
    (hfg : (f₁.comp g).comp g = g.comp (f₁.comp g)) : RittCommutingNormalForm (f₁.comp g) g := by
  have hdeg : 2 ≤ (f₁.comp g).natDegree := by rw [natDegree_comp]; nlinarith
  rcases rittCommutingNormalForm_iff.mp h with ⟨ε, hε, hc⟩ | ⟨σ, τ, hσ, hτ, -, hc⟩ |
    ⟨P, q, k, l, ε₁, ε₂, hq, h₁, h₂, hc⟩
  · have hε0 : ε ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hε; exact zero_ne_one hε
    have := hc.comp_right.swap
    rw [← one_mul (X ^ g.natDegree), ← C_1, C_mul_X_pow_comp_C_mul_X_pow] at this
    exact rittCommutingNormalForm_of_isConjugate_monomial hdeg (by omega)
      (by simpa using hε0) one_ne_zero hfg this
  · have := hc.comp_right.swap
    rw [C_mul_chebyshev_T_comp_C_mul_chebyshev_T hσ] at this
    refine rittCommutingNormalForm_of_isConjugate_chebyshev (by omega) (by omega) ?_ hσ hfg this
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      rcases neg_one_pow_eq_or K f₁.natDegree with h | h <;> simp [h]
  · have := hc.comp_right.swap
    rw [C_mul_iterate_comp_C_mul_iterate P h₁] at this
    exact rittCommutingNormalForm_iff.mpr (Or.inr (Or.inr ⟨P, q, k + l, k, ε₂ * ε₁, ε₁, hq,
      by rw [mul_pow, h₁, h₂, one_mul], h₁, this⟩))

/-! ### Transfer from a common commuting polynomial -/

/-- Conjugating `f` by a linear `l` with inverse `l'`. -/
theorem isConjugate_conj {l l' : K[X]} (hl : l.natDegree = 1) (hl'l : l'.comp l = X)
    (f g : K[X]) : IsConjugate f g ((l.comp f).comp l') ((l.comp g).comp l') :=
  isConjugate_iff.mpr ⟨l, hl, (conj_comp_self hl'l f).symm, (conj_comp_self hl'l g).symm⟩

/-- **Transfer from a monomial.** Over an algebraically closed field of characteristic zero: if
`f, g` commute with each other and with a polynomial `F` conjugate to `a xᴺ`, `N ≥ 2`, then `(f, g)`
is in Ritt's normal form `(xᵐ, ε xⁿ)`. -/
theorem rittCommutingNormalForm_of_comp_comm_monomial [IsAlgClosed K] [CharZero K] {f g F l : K[X]}
    {a : K} {N : ℕ} (hf : 2 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) (hN : 2 ≤ N) (ha : a ≠ 0)
    (hl : l.natDegree = 1) (hF : l.comp F = (C a * X ^ N).comp l) (hfF : f.comp F = F.comp f)
    (hgF : g.comp F = F.comp g) (hfg : f.comp g = g.comp f) : RittCommutingNormalForm f g := by
  obtain ⟨l', -, -, hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have hconj := isConjugate_conj hl hl'l f g
  have hmon : ∀ u : K[X], u.comp F = F.comp u → 1 ≤ u.natDegree →
      (l.comp u).comp l' = C ((l.comp u).comp l').leadingCoeff * X ^ (u.natDegree) ∧
        ((l.comp u).comp l').leadingCoeff ≠ 0 := fun u hu hu1 ↦ by
    have hc := (IsConjugate.comp_comm (isConjugate_iff.mpr
      ⟨l, hl, (conj_comp_self hl'l u).symm, hF⟩) hu)
    have hdeg := natDegree_eq_of_comp_eq_comp hl (conj_comp_self hl'l u).symm
    refine ⟨hdeg ▸ eq_C_mul_X_pow_of_comp_comm hN ha hc, ?_⟩
    rw [Ne, leadingCoeff_eq_zero]
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  obtain ⟨hf₀, hf₁⟩ := hmon f hfF (by omega)
  obtain ⟨hg₀, hg₁⟩ := hmon g hgF hg
  rw [hf₀, hg₀] at hconj
  exact rittCommutingNormalForm_of_isConjugate_monomial hf hg hf₁ hg₁ hfg hconj

/-- **Transfer from a Chebyshev polynomial.** If `f, g` commute with each other and with a
polynomial `F` conjugate to `σ T_N`, `σ = ±1`, `N ≥ 2`, then `(f, g)` is in Ritt's normal form
`(σ Tₘ, τ Tₙ)`. -/
theorem rittCommutingNormalForm_of_comp_comm_chebyshev [CharZero K] {f g F l : K[X]} {σ : K} {N : ℕ}
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) (hN : 2 ≤ N) (hσ : σ ^ 2 = 1)
    (hl : l.natDegree = 1) (hF : l.comp F = (C σ * Chebyshev.T K N).comp l)
    (hfF : f.comp F = F.comp f) (hgF : g.comp F = F.comp g) (hfg : f.comp g = g.comp f) :
    RittCommutingNormalForm f g := by
  obtain ⟨l', -, -, hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  have hconj := isConjugate_conj hl hl'l f g
  have hcheb : ∀ u : K[X], u.comp F = F.comp u → 1 ≤ u.natDegree →
      ∃ s : K, (s = 1 ∨ s = -1) ∧
        (l.comp u).comp l' = C s * Chebyshev.T K (u.natDegree : ℕ) := fun u hu hu1 ↦ by
    have hc := (IsConjugate.comp_comm (isConjugate_iff.mpr
      ⟨l, hl, (conj_comp_self hl'l u).symm, hF⟩) hu)
    have hdeg := natDegree_eq_of_comp_eq_comp hl (conj_comp_self hl'l u).symm
    rcases eq_chebyshev_T_or_of_comp_comm hN hσ (by omega) hc with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, hdeg, C_1, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, hdeg, C_neg, C_1, neg_one_mul]⟩
  obtain ⟨s, hs, hf₀⟩ := hcheb f hfF hf
  obtain ⟨t, ht, hg₀⟩ := hcheb g hgF hg
  rw [hf₀, hg₀] at hconj
  exact rittCommutingNormalForm_of_isConjugate_chebyshev hf hg hs ht hfg hconj

end Polynomial

end POLY
