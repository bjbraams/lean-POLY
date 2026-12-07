/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildLift

import POLY.Composition.Descent

/-!
# Ritt's second theorem: lifting the first normal form from the reduced equation

In the situation of `POLY.Polynomial.RittReduction`, suppose that the reduced equation
`Ĝ ∘ V = W ∘ B` is in the first normal form: `Ĝ = l₁ ∘ xʳ P(x)^{n'} ∘ μ`, `μ ∘ V = x^{n'} ∘ l₂`
and `W = l₁ ∘ x^{n'} ∘ ν` with `n' = n / q` (Schinzel, p. 46, (60)). If `l₁(0) = 0` or `n' = 1`,
then `H - c` has a single root. Otherwise, with `l₁ = c₁ x + d`, the `q` values `ζ^{-jm} d` all
have fibres under `Ĝ` with at most `1 + deg P` points, and the ramification inequality forces
`q = n' = 2`, `r = 1`, `m = 1 + 2 deg P` (Schinzel, p. 47). Then `Ĝ` is odd, and with
`f = G ∘ A = κ (Ĝ ∘ V)² + c` the two values `c` and `c + κ d²` satisfy
`(f - c)(f - c - κ d²) = const · (x - η₁)(x - η₂) Q²` with `η₁ ≠ η₂`: `f` is a Dickson polynomial
(Schinzel, pp. 47–48, by Lemma 4 there), and `(G, A, H, B)` is in the second normal form.

## Main results

* `POLY.Polynomial.RittReduction.mul_le_of_sub_C_eq`: the ramification count over the values
  `ζ^{-jm} d`.
* `POLY.Polynomial.RittReduction.of_first`: the lift of the first normal form.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, proof of Lemma 20, pp. 46–48.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- The roots of `xʳ Pᴺ` lie in `{0}` (if `r > 0`) and among the roots of `P`. -/
theorem card_roots_X_pow_mul_pow_le [DecidableEq L] (P : L[X]) (r N : ℕ) :
    (X ^ r * P ^ N).roots.toFinset.card ≤ min r 1 + P.natDegree := by
  rcases eq_or_ne (X ^ r * P ^ N) 0 with h0 | h0
  · rw [h0, roots_zero, Multiset.toFinset_zero, Finset.card_empty]
    exact Nat.zero_le _
  have hP : P ^ N ≠ 0 := right_ne_zero_of_mul h0
  rw [roots_mul h0, roots_X_pow, roots_pow, Multiset.toFinset_add]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [Multiset.toFinset_nsmul _ _ hr.ne', Multiset.toFinset_singleton, Finset.card_singleton]
      omega
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Multiset.toFinset_nsmul _ _ hN.ne']
      exact (Multiset.toFinset_card_le _).trans (card_roots' P)

namespace RittReduction

variable {m n q : ℕ} {G A H B Ĝ V W : L[X]} {c κ α y₀ : L}

/-- **Rotated fibres.** If `Ĝ - w = k F ∘ μ` with `μ` linear and `ξ^q = 1`, then
`Ĝ - ξ^{-m} w = ξ^{-m} k F ∘ μ(ξ x)`, so this fibre has at most as many points as `F` has
roots. -/
theorem card_roots_sub_C_le [DecidableEq L] (h : RittReduction m n q G A H B Ĝ V W c κ α y₀)
    {F μ : L[X]} (hμ : μ.natDegree = 1) {k w ξ : L} (hξ : ξ ^ q = 1)
    (hĜ : Ĝ - C w = C k * F.comp μ) :
    (Ĝ - C ((ξ ^ m)⁻¹ * w)).roots.toFinset.card ≤ F.roots.toFinset.card := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow h.prime.ne_zero] at hξ
    exact zero_ne_one hξ
  have hω0 : ξ ^ m ≠ 0 := pow_ne_zero _ hξ0
  have e : Ĝ - C ((ξ ^ m)⁻¹ * w) = C ((ξ ^ m)⁻¹ * k) * F.comp (μ.comp (C ξ * X)) := by
    have e1 := congrArg (fun p ↦ p.comp (C ξ * X)) hĜ
    simp only [sub_comp, C_comp, mul_comp, h.comp_C_mul_X hξ, comp_assoc] at e1
    have e2 : Ĝ - C ((ξ ^ m)⁻¹ * w) = C (ξ ^ m)⁻¹ * (C (ξ ^ m) * Ĝ - C w) := by
      rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hω0, C_1, one_mul, ← C_mul]
    rw [e2, e1, C_mul, mul_assoc]
  rw [e]
  exact card_roots_C_mul_comp_le F (by rw [natDegree_comp, hμ, natDegree_C_mul_X _ hξ0]) _

/-- **The ramification count over a rotated value** (Schinzel, p. 47). If `Ĝ - d = k F ∘ μ` with
`d ≠ 0` and `μ` linear, then for every `K ≤ q`, `K m ≤ K · #roots(F) + deg Ĝ'`: the values
`ζ^{-jm} d` for `j < K` are distinct, and each fibre has at most `#roots(F)` points. -/
theorem mul_le_of_sub_C_eq [IsAlgClosed L] [DecidableEq L]
    (h : RittReduction m n q G A H B Ĝ V W c κ α y₀)
    {F μ : L[X]} (hμ : μ.natDegree = 1) {k d : L} (hd : d ≠ 0)
    (hĜ : Ĝ - C d = C k * F.comp μ) {K : ℕ} (hK : K ≤ q) :
    K * m ≤ K * F.roots.toFinset.card + (derivative Ĝ).natDegree := by
  obtain ⟨ζ, hζ⟩ := h.exists_isPrimitiveRoot
  have hω := hζ.pow_of_coprime m h.coprime_q
  set S := (Finset.range K).image fun j ↦ (((ζ ^ j) ^ m)⁻¹ * d)
  have hS : S.card = K := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have e' := mul_right_cancel₀ hd e
    rw [inv_inj, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul] at e'
    exact hω.pow_inj (by omega) (by omega) e'
  have hR := card_mul_natDegree_le h.derivative_Ĝ S
  have hsum : ∑ w ∈ S, (Ĝ - C w).roots.toFinset.card ≤ S.card * F.roots.toFinset.card := by
    refine Finset.sum_le_card_nsmul _ _ _ fun w hw ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact h.card_roots_sub_C_le hμ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
      hĜ
  rw [hS, h.natDegree_Ĝ] at hR
  rw [hS] at hsum
  omega

/-- If `deg P' = deg P - 1 ≥ 0`, then `deg P ≠ 0` in `L`. -/
theorem natCast_ne_zero_of_natDegree_derivative {P : L[X]} (hP : 0 < P.natDegree)
    (h : (derivative P).natDegree = P.natDegree - 1) : (P.natDegree : L) ≠ 0 := by
  intro h0
  have hd : derivative P ≠ 0 := fun h' ↦ by
    have h1 := natCast_natDegree_eq_zero_of_derivative_eq_zero h'
    rw [h', natDegree_zero] at h
    rw [show P.natDegree = 1 by omega, Nat.cast_one] at h1
    exact one_ne_zero h1
  have hc := coeff_natDegree (p := derivative P)
  rw [h, coeff_derivative, Nat.sub_add_cancel hP, ← Nat.cast_add_one, Nat.sub_add_cancel hP, h0,
    mul_zero, eq_comm, leadingCoeff_eq_zero] at hc
  exact hd hc

/-- **The degrees in the exceptional case** (Schinzel, p. 47). If `Ĝ = l₁ ∘ xʳ P^{n'} ∘ μ` with
`n' = n / q ≥ 2`, `l₁(0) ≠ 0` and `m ≥ 2`, then `q = n' = 2`, `r = 1` and `m ≠ 0` in `L`. -/
theorem eq_two_of_first [IsAlgClosed L] (h : RittReduction m n q G A H B Ĝ V W c κ α y₀)
    {l₁ μ P : L[X]} {r : ℕ} (hl₁ : l₁.natDegree = 1) (hμ : μ.natDegree = 1)
    (hr : r + n / q * P.natDegree = m) (hĜ : Ĝ = l₁.comp ((X ^ r * P ^ (n / q)).comp μ))
    (hd : l₁.coeff 0 ≠ 0) (hn2 : 2 ≤ n / q) (hm2 : 2 ≤ m) :
    q = 2 ∧ n / q = 2 ∧ r = 1 ∧ (m : L) ≠ 0 := by
  classical
  obtain ⟨hc₁, hl₁e⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₁
  set c₁ := l₁.coeff 1
  set d := l₁.coeff 0
  have hĜd : Ĝ - C d = C c₁ * (X ^ r * P ^ (n / q)).comp μ := by
    rw [hĜ, hl₁e, add_comp, mul_comp, C_comp, X_comp, C_comp, add_sub_cancel_right]
  have hN₀ := card_roots_X_pow_mul_pow_le P r (n / q)
  have h2 := h.mul_le_of_sub_C_eq hμ hd hĜd (K := 2) h.prime.two_le
  have hD := natDegree_derivative_lt (p := Ĝ) (by rw [h.natDegree_Ĝ]; omega)
  rw [h.natDegree_Ĝ] at hD
  have ht : 2 * P.natDegree ≤ n / q * P.natDegree := Nat.mul_le_mul_right _ hn2
  have hmin : min r 1 ≤ 1 := min_le_right _ _
  have hmin0 : r = 0 → min r 1 = 0 := fun h0 ↦ by rw [h0]; rfl
  have hr1 : r = 1 := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · have := hmin0 h0; omega
    · omega
  subst hr1
  have hp : 0 < P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
    · rw [h0, mul_zero] at hr; omega
    · exact h0
  have hn' : n / q = 2 := by
    have : n / q * P.natDegree = 2 * P.natDegree := by
      have : min 1 1 = 1 := rfl
      omega
    exact Nat.eq_of_mul_eq_mul_right hp this
  have hDm : (derivative Ĝ).natDegree = Ĝ.natDegree - 1 := by
    rw [h.natDegree_Ĝ]
    have : min 1 1 = 1 := rfl
    omega
  refine ⟨?_, hn', rfl, h.natDegree_Ĝ ▸ natCast_ne_zero_of_natDegree_derivative
    (by rw [h.natDegree_Ĝ]; omega) hDm⟩
  by_contra hq2
  have hq3 : 3 ≤ q := by have := h.prime.two_le; omega
  have h3 := h.mul_le_of_sub_C_eq hμ hd hĜd (K := 3) hq3
  have : min 1 1 = 1 := rfl
  rw [hn'] at hr
  omega

/-- **The Pell equation in the exceptional case** (Schinzel, pp. 47–48). Let `q = 2`,
`n / 2 = 2`, `m ≥ 2` with `m ≠ 0` in `L`, `Ĝ = l₁ ∘ x P(x)² ∘ μ` with `l₁ = c₁ x + d`, `d ≠ 0`,
and `μ ∘ V = l₂²`. Since `Ĝ` is odd and `μ = e x + g` with `g ≠ 0`, `Ĝ ∘ V ∓ d` are
`c₁ l₂² P(l₂²)²` and `-c₁ (2g - l₂²) P(2g - l₂²)²`; with `f = G ∘ A = κ (Ĝ ∘ V)² + c` and
`u = f - c - κd²/2` this gives `u² - (κd²/2)² = (κ c₁ e₂)² (x - η₁)(x - η₂) Q²` with `η₁ ≠ η₂`,
so `f` is a Dickson polynomial and `(G, A, H, B)` is in the second normal form. -/
theorem of_first_two [IsAlgClosed L] (h : RittReduction m n 2 G A H B Ĝ V W c κ α y₀)
    {l₁ μ l₂ P : L[X]} (hl₁ : l₁.natDegree = 1) (hμ : μ.natDegree = 1) (hl₂ : l₂.natDegree = 1)
    (hn' : n / 2 = 2) (hmL : (m : L) ≠ 0) (hm2 : 2 ≤ m) (hd : l₁.coeff 0 ≠ 0)
    (hĜ : Ĝ = l₁.comp ((X * P ^ 2).comp μ)) (hV : μ.comp V = (X ^ 2).comp l₂) :
    IsRittSolution m n G A H B := by
  have h2 : (2 : L) ≠ 0 := by exact_mod_cast h.natCast_ne_zero
  have hn4 : n = 4 := by have := h.n_eq; omega
  obtain ⟨hc₁, hl₁e⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₁
  obtain ⟨he, hμe⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hμ
  obtain ⟨he₂, hl₂e⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₂
  set c₁ := l₁.coeff 1
  set d := l₁.coeff 0
  set e := μ.coeff 1
  set g := μ.coeff 0
  set e₂ := l₂.coeff 1
  set g₂ := l₂.coeff 0
  -- `Ĝ` is odd
  have hodd : Odd m := by
    have := h.not_dvd
    rw [Nat.odd_iff]
    omega
  have hsym : Ĝ.comp (C (-1) * X) = -Ĝ := by
    rw [h.comp_C_mul_X (by norm_num), hodd.neg_one_pow, C_neg, C_1, neg_one_mul]
  have hĜd : Ĝ - C d = C c₁ * (μ * (P.comp μ) ^ 2) := by
    rw [hĜ, hl₁e, add_comp, mul_comp, C_comp, X_comp, C_comp, add_sub_cancel_right, mul_comp,
      X_comp, pow_comp]
  -- `g ≠ 0`
  have hg : g ≠ 0 := by
    intro hg0
    have e0 := congrArg (eval 0) hsym
    simp only [eval_comp, eval_mul, eval_C, eval_X, mul_zero, eval_neg] at e0
    have hĜ0 : Ĝ.eval 0 = 0 := by
      have : 2 * Ĝ.eval 0 = 0 := by linear_combination e0
      exact (mul_eq_zero.1 this).resolve_left h2
    have e1 := congrArg (eval 0) hĜd
    rw [hμe] at e1
    simp only [eval_sub, eval_C, eval_mul, eval_add, eval_X, eval_pow, eval_comp, mul_zero,
      zero_add, hĜ0, hg0, zero_mul, mul_zero] at e1
    exact hd (by linear_combination -e1)
  -- the two fibres of `Ĝ ∘ V`
  set U := Ĝ.comp V
  have hμV : μ.comp V = l₂ ^ 2 := by rw [hV, X_pow_comp]
  have hU1 : U - C d = C c₁ * (l₂ ^ 2 * (P.comp (l₂ ^ 2)) ^ 2) := by
    have e1 := congrArg (fun p ↦ p.comp V) hĜd
    simp only [sub_comp, C_comp, mul_comp, pow_comp, comp_assoc, hμV] at e1
    exact e1
  have hM : μ.comp (C (-1 : L) * V) = C (2 * g) - l₂ ^ 2 := by
    rw [← hμV, hμe]
    simp only [add_comp, mul_comp, C_comp, X_comp, map_mul, map_ofNat, C_neg, C_1]
    ring
  have hU2 : U + C d = -(C c₁ * ((C (2 * g) - l₂ ^ 2) * (P.comp (C (2 * g) - l₂ ^ 2)) ^ 2)) := by
    have e1 : Ĝ + C d = -((Ĝ - C d).comp (C (-1) * X)) := by
      rw [sub_comp, hsym, C_comp]
      ring
    have e2 := congrArg (fun p ↦ p.comp V) e1
    simp only [add_comp, C_comp, neg_comp, comp_assoc, hĜd, mul_comp, pow_comp, X_comp,
      hM] at e2
    exact e2
  have hf : G.comp A = C κ * U ^ 2 + C c := by
    rw [h.comp_eq, h.H_eq, comp_assoc, ← h.Ĝ_comp_eq, add_comp, mul_comp, C_comp, X_pow_comp,
      C_comp]
  -- the factorization of `l₂² - 2g`
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (2 * g) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm] at hs
    exact hg ((mul_eq_zero.1 hs).resolve_left h2)
  set η₁ := (s - g₂) / e₂
  set η₂ := (-s - g₂) / e₂
  have k₁ : C e₂ * C η₁ = C s - C g₂ := by rw [← C_mul, mul_div_cancel₀ _ he₂, C_sub]
  have k₂ : C e₂ * C η₂ = -C s - C g₂ := by rw [← C_mul, mul_div_cancel₀ _ he₂, C_sub, C_neg]
  have hη : η₁ ≠ η₂ := by
    intro h0
    have : s - g₂ = -s - g₂ := by
      rw [← mul_div_cancel₀ (s - g₂) he₂, ← mul_div_cancel₀ (-s - g₂) he₂]
      exact congrArg (e₂ * ·) h0
    exact hs0 ((mul_eq_zero.1 (by linear_combination this : 2 * s = 0)).resolve_left h2)
  have hfac : l₂ ^ 2 - C (2 * g) = C (e₂ ^ 2) * ((X - C η₁) * (X - C η₂)) := by
    rw [hl₂e, ← hs, C_pow, C_pow]
    linear_combination (C e₂ * X + C g₂ + C s) * k₁ + (C e₂ * X - C e₂ * C η₁) * k₂
  -- the Pell equation
  set d₀ := κ * d ^ 2 / 2
  have h2d₀ : 2 * C d₀ = C κ * C d ^ 2 := by
    rw [← C_pow, ← C_mul, show (2 : L[X]) = C 2 by rfl, ← C_mul, mul_div_cancel₀ _ h2]
  set u := G.comp A - C (c + d₀)
  set Q := U * l₂ * P.comp (l₂ ^ 2) * P.comp (C (2 * g) - l₂ ^ 2)
  have key : u ^ 2 - C (d₀ ^ 2) = C ((κ * c₁ * e₂) ^ 2) * ((X - C η₁) * (X - C η₂)) * Q ^ 2 := by
    have hu : u = C κ * U ^ 2 - C d₀ := by
      simp only [u]
      rw [hf, C_add]
      ring
    rw [hu, show C ((κ * c₁ * e₂) ^ 2) = C κ ^ 2 * C c₁ ^ 2 * C (e₂ ^ 2) by
      simp only [map_pow, map_mul]; ring, C_pow]
    linear_combination (C κ ^ 2 * U ^ 2 * (U + C d)) * hU1 +
      (C κ ^ 2 * U ^ 2 * (C c₁ * (l₂ ^ 2 * (P.comp (l₂ ^ 2)) ^ 2))) * hU2 +
      (C κ ^ 2 * U ^ 2 * C c₁ ^ 2 * l₂ ^ 2 * (P.comp (l₂ ^ 2)) ^ 2 *
        (P.comp (C (2 * g) - l₂ ^ 2)) ^ 2) * hfac - (C κ * U ^ 2) * h2d₀
  -- degrees
  have hud : u.natDegree = m * n := by
    simp only [u]
    rw [natDegree_sub_C, natDegree_comp, h.natDegree_G, h.natDegree_A]
  have hu0 : u.natDegree ≠ 0 := by rw [hud, hn4]; omega
  have hQ : Q.natDegree ≤ u.natDegree - 1 := by
    have hk := congrArg natDegree key
    rw [natDegree_sub_C, natDegree_pow] at hk
    have hκ' : (κ * c₁ * e₂) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (mul_ne_zero h.κ_ne_zero hc₁) he₂)
    have hPi : ((X - C η₁) * (X - C η₂)).natDegree = 2 := by
      rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_sub_C]
    have hQ0 : Q ≠ 0 := by
      rintro hQ0
      rw [hQ0, zero_pow two_ne_zero, mul_zero, natDegree_zero] at hk
      omega
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.2 hκ') (mul_ne_zero (X_sub_C_ne_zero _)
      (X_sub_C_ne_zero _))) (pow_ne_zero _ hQ0), natDegree_C_mul hκ', hPi, natDegree_pow] at hk
    omega
  have hd₀ : d₀ ≠ 0 := div_ne_zero (mul_ne_zero h.κ_ne_zero (pow_ne_zero _ hd)) h2
  obtain ⟨α', a', b', hα', hue⟩ := exists_dickson_of_sq_sub_C_eq h2 hu0 hd₀ hη hQ key
  rw [hud] at hue
  have hf' : G.comp A = C α' * (dickson 1 a' (m * n)).comp (X + C b') + C (c + d₀) := by
    rw [← hue, sub_add_cancel]
  have hnL : (n : L) ≠ 0 := by
    rw [hn4, show ((4 : ℕ) : L) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  exact isRittSolution_of_comp_eq_dickson (by omega) (by omega) h.natDegree_G h.natDegree_B
    h.natDegree_A h.natDegree_H h.comp_eq hmL hnL hα' hf'

/-- **The first normal form of the reduced equation lifts** (Schinzel, pp. 46–48). If
`Ĝ = l₁ ∘ xʳ P^{n'} ∘ μ`, `μ ∘ V = x^{n'} ∘ l₂` and `W = l₁ ∘ x^{n'} ∘ ν` with `n' = n / q` and
`r + n' deg P = m`, then `(G, A, H, B)` or `(H, B, G, A)` is in Ritt normal form. -/
theorem of_first [IsAlgClosed L] (h : RittReduction m n q G A H B Ĝ V W c κ α y₀)
    {l₁ μ l₂ ν P : L[X]} {r : ℕ} (hl₁ : l₁.natDegree = 1) (hμ : μ.natDegree = 1)
    (hl₂ : l₂.natDegree = 1) (hν : ν.natDegree = 1) (hr : r + n / q * P.natDegree = m)
    (hĜ : Ĝ = l₁.comp ((X ^ r * P ^ (n / q)).comp μ)) (hV : μ.comp V = (X ^ (n / q)).comp l₂)
    (hW : W = l₁.comp ((X ^ (n / q)).comp ν)) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
  classical
  obtain ⟨hc₁, hl₁e⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₁
  set c₁ := l₁.coeff 1
  set d := l₁.coeff 0
  -- `l₁(0) = 0`: `W` is a power
  by_cases hd : d = 0
  · refine h.of_W_eq hν hc₁ ?_
    rw [hW, hl₁e, hd, C_0, add_zero, mul_comp, C_comp, X_comp, X_pow_comp]
  -- `n' = 1`: `W` is linear
  by_cases hn1 : n / q = 1
  · refine h.of_W_eq (ν := W) (by rw [h.natDegree_W, hn1]) one_ne_zero ?_
    rw [hn1, pow_one, C_1, one_mul]
  -- `m = 1`: `G` is linear
  by_cases hm1 : m = 1
  · exact h.of_card_roots_G (card_roots_sub_C_eq_one (by rw [h.natDegree_G, hm1]) c)
  have hn2 : 2 ≤ n / q := by have := h.pos_div; omega
  have hm2 : 2 ≤ m := by have := h.pos_m; omega
  obtain ⟨hq2, hn', rfl, hmL⟩ := h.eq_two_of_first hl₁ hμ hr hĜ hd hn2 hm2
  subst hq2
  rw [hn', pow_one] at hĜ
  rw [hn'] at hV
  exact Or.inl (h.of_first_two hl₁ hμ hl₂ hn' hmL hm2 hd hĜ hV)

end RittReduction

end Polynomial

end POLY
