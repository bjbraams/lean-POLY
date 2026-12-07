/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import POLY.Positivity.Basic

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Weights of the terms of a sum of squares of polynomials

Over an ordered commutative ring, the highest terms of the polynomials `gᵢ` cannot cancel in
`∑ gᵢ²`. We measure terms by an integer weight `w` on the variables (the weight of `x^m` is
`∑ mᵢ wᵢ`): if every monomial of `f = ∑ gᵢ²` has weight at most `B`, then every monomial `m` of
every `gᵢ` has `2 w(m) ≤ B` (`POLY.MvPolynomial.weight_le_of_sum_sq`). Taking several weights
confines the monomials of the `gᵢ` to half the Newton polytope of `f`. If moreover every way of
writing a monomial `m` as the sum of two such monomials is diagonal, the coefficient of `m` in
`∑ gᵢ²` is nonnegative, so `f` is not a sum of squares when its coefficient at `m` is negative
(`POLY.MvPolynomial.not_isSumSq_of_coeff_neg`). This is the argument of Marshall,
Proposition 1.2.2, p. 5, for the Motzkin polynomial.

## Main results

* `POLY.MvPolynomial.eq_zero_of_sum_sq_eq_zero`: `∑ gᵢ² = 0` forces every `gᵢ = 0`.
* `POLY.MvPolynomial.weight_le_of_sum_sq`: the weight bound for the terms of a sum of squares.
* `POLY.MvPolynomial.not_isSumSq_of_coeff_neg`: the coefficient criterion.

## References

* M. Marshall, *Positive Polynomials and Sums of Squares*, Corollary 1.1.3, p. 4, and
  Proposition 1.2.2, p. 5.
-/

public section

open MvPolynomial Finsupp

namespace POLY.MvPolynomial

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A finite sum of squares of polynomials over an ordered commutative ring vanishes only if
every term vanishes. -/
theorem eq_zero_of_sum_sq_eq_zero {ι : Type*} {s : Finset ι} {t : ι → MvPolynomial σ R}
    (h : ∑ i ∈ s, t i ^ 2 = 0) {i : ι} (hi : i ∈ s) : t i = 0 := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  refine MvPolynomial.funext fun a => ?_
  have ha := congrArg (eval a) h
  simp only [map_sum, map_pow, map_zero] at ha
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (eval a (t j))).1 ha i hi
  simpa using this

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- If every monomial of `g` has weight at most `E` and `m` has weight `2E`, the coefficient of `m`
in `g²` equals that in `t²`, for `t` the weighted homogeneous component of `g` of weight `E`. -/
theorem coeff_sq_weightedHomogeneousComponent {w : σ → ℤ} {E : ℤ} {g : MvPolynomial σ R}
    (hg : ∀ m, g.coeff m ≠ 0 → weight w m ≤ E) {m : σ →₀ ℕ} (hm : weight w m = 2 * E) :
    (weightedHomogeneousComponent w E g ^ 2).coeff m = (g ^ 2).coeff m := by
  classical
  rw [sq, sq, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  simp only [coeff_weightedHomogeneousComponent]
  by_cases h1 : g.coeff x.1 = 0
  · simp [h1]
  by_cases h2 : g.coeff x.2 = 0
  · simp [h2]
  have e1 := hg _ h1
  have e2 := hg _ h2
  have : weight w x.1 + weight w x.2 = 2 * E := by rw [← map_add, hx, hm]
  simp [show weight w x.1 = E by omega, show weight w x.2 = E by omega]


/-- **Weights of the terms of a sum of squares.** Let `f = ∑ gᵢ²` over an ordered commutative
ring and let `w` be an integer weight on the variables. If every monomial of `f` has weight at
most `B`, then every monomial `m` of every `gᵢ` satisfies `2 w(m) ≤ B`: the top weighted
components of the `gᵢ` cannot cancel in `f`. -/
theorem weight_le_of_sum_sq {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ R) (w : σ → ℤ)
    (B : ℤ) (hf : ∀ m, (∑ i ∈ s, g i ^ 2).coeff m ≠ 0 → weight w m ≤ B) :
    ∀ i ∈ s, ∀ m, (g i).coeff m ≠ 0 → 2 * weight w m ≤ B := by
  classical
  by_contra! hcon
  obtain ⟨i₀, hi₀, m₀, hm₀, hB⟩ := hcon
  -- the maximal weight `E` of a monomial of some `gᵢ`
  let S := s.biUnion fun i => ((g i).support.image (weight w))
  have hS : weight w m₀ ∈ S := Finset.mem_biUnion.2 ⟨i₀, hi₀, Finset.mem_image.2
    ⟨m₀, (MvPolynomial.mem_support_iff).2 hm₀, rfl⟩⟩
  set E := S.max' ⟨_, hS⟩
  have hE : ∀ i ∈ s, ∀ m, (g i).coeff m ≠ 0 → weight w m ≤ E := fun i hi m hm =>
    S.le_max' _ (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2
      ⟨m, (MvPolynomial.mem_support_iff).2 hm, rfl⟩⟩)
  obtain ⟨i₁, hi₁, hE₁⟩ := Finset.mem_biUnion.1 (S.max'_mem ⟨_, hS⟩)
  obtain ⟨m₁, hm₁, hwm₁⟩ := Finset.mem_image.1 hE₁
  have hBE : B < 2 * E := lt_of_lt_of_le hB (by linarith [S.le_max' _ hS])
  set t := fun i => weightedHomogeneousComponent w E (g i)
  have ht : ∑ i ∈ s, t i ^ 2 = 0 := by
    ext m
    have h0 : (0 : MvPolynomial σ R).coeff m = 0 := by simp
    rw [coeff_sum, h0]
    by_cases hm : weight w m = 2 * E
    · rw [Finset.sum_congr rfl fun i hi => coeff_sq_weightedHomogeneousComponent (hE i hi) hm,
        ← coeff_sum]
      by_contra h
      have := hf m h
      omega
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hhom : IsWeightedHomogeneous w (t i ^ 2) (2 * E) := by
        have := (weightedHomogeneousComponent_isWeightedHomogeneous (R := R) (w := w) E (g i)).pow 2
        simpa [two_mul, nsmul_eq_mul, mul_comm] using this
      exact hhom.coeff_eq_zero m (by omega)
  have := eq_zero_of_sum_sq_eq_zero ht hi₁
  have hc : (t i₁).coeff m₁ = (g i₁).coeff m₁ := by
    simp [t, coeff_weightedHomogeneousComponent, hwm₁, E]
  rw [this] at hc
  exact (MvPolynomial.mem_support_iff.1 hm₁) (by simpa using hc.symm)


/-- The weight with all variables of weight `c` is `c` times the degree. -/
theorem weight_const_eq (c : ℤ) (m : σ →₀ ℕ) :
    weight (fun _ : σ => c) m = c * (weight (1 : σ → ℕ) m : ℕ) := by
  simp [weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, mul_comm]

/-- All monomials of `f` have `w`-weight at most `B`. -/
def WeightLE (w : σ → ℤ) (B : ℤ) (f : MvPolynomial σ R) : Prop :=
  ∀ m, f.coeff m ≠ 0 → weight w m ≤ B

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem weightLE_iff {w : σ → ℤ} {B : ℤ} {f : MvPolynomial σ R} :
    WeightLE w B f ↔ ∀ m, f.coeff m ≠ 0 → weight w m ≤ B :=
  Iff.rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The weight bound passes to sums. -/
theorem WeightLE.add {w : σ → ℤ} {B : ℤ} {f g : MvPolynomial σ R} (hf : WeightLE w B f)
    (hg : WeightLE w B g) : WeightLE w B (f + g) := fun m hm => by
  rw [show (f + g).coeff m = f.coeff m + g.coeff m by simp] at hm
  by_cases h : f.coeff m = 0
  · exact hg m (by simpa [h] using hm)
  · exact hf m h

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The weight bound passes to differences. -/
theorem WeightLE.sub {w : σ → ℤ} {B : ℤ} {f g : MvPolynomial σ R} (hf : WeightLE w B f)
    (hg : WeightLE w B g) : WeightLE w B (f - g) := fun m hm => by
  rw [show (f - g).coeff m = f.coeff m - g.coeff m by simp] at hm
  by_cases h : f.coeff m = 0
  · exact hg m (by simpa [h] using hm)
  · exact hf m h

/-- In `g²`, if every pair of monomials of `g` with sum `m` is diagonal, the coefficient of `m`
is nonnegative. -/
theorem coeff_sq_nonneg {g : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : ∀ p q, g.coeff p ≠ 0 → g.coeff q ≠ 0 → p + q = m → p = q) : 0 ≤ (g ^ 2).coeff m := by
  classical
  rw [sq, coeff_mul]
  refine Finset.sum_nonneg fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : g.coeff x.1 = 0
  · simp [h1]
  by_cases h2 : g.coeff x.2 = 0
  · simp [h2]
  rw [h x.1 x.2 h1 h2 hx]
  exact mul_self_nonneg _

/-- A polynomial with a negative coefficient at `m` is not a sum of squares if, for every
decomposition `f = ∑ gᵢ²`, all pairs of monomials of a `gᵢ` with sum `m` are diagonal. -/
theorem not_isSumSq_of_coeff_neg {f : MvPolynomial σ R} {m : σ →₀ ℕ} (hm : f.coeff m < 0)
    (h : ∀ (k : ℕ) (g : Fin k → MvPolynomial σ R), f = ∑ i, g i ^ 2 → ∀ i p q,
      (g i).coeff p ≠ 0 → (g i).coeff q ≠ 0 → p + q = m → p = q) : ¬ IsSumSq f := by
  intro hf
  obtain ⟨k, g, rfl⟩ := IsSumSq.exists_fin hf
  rw [coeff_sum] at hm
  exact hm.not_ge (Finset.sum_nonneg fun i _ => coeff_sq_nonneg (h k g rfl i))

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A monomial satisfies the weight bound of its exponent. -/
theorem weightLE_monomial {w : σ → ℤ} {B : ℤ} {n : σ →₀ ℕ} (c : R) (h : weight w n ≤ B) :
    WeightLE w B (monomial n c) := fun m hm => by
  classical
  rw [coeff_monomial] at hm
  split_ifs at hm with hnm
  · exact hnm ▸ h
  · exact absurd rfl hm

/-- The weight is additive in the weight function. -/
theorem weight_add_fun (w₁ w₂ : σ → ℤ) (p : σ →₀ ℕ) :
    weight (w₁ + w₂) p = weight w₁ p + weight w₂ p := by
  simp [weight_apply, mul_add, Finsupp.sum_add]

/-- The weight of a monomial in two variables. -/
theorem weight_fin_two (w : Fin 2 → ℤ) (p : Fin 2 →₀ ℕ) :
    weight w p = p 0 * w 0 + p 1 * w 1 := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]


omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A polynomial whose renaming along an injective map is a sum of squares is a sum of
squares. -/
theorem IsSumSq.of_rename {τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ R} (h : IsSumSq (rename f p)) : IsSumSq p := by
  simpa [killCompl_rename_app] using IsSumSq.map (killCompl hf : _ →ₐ[R] _).toRingHom h

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A polynomial all of whose monomials have degree at most `d` has total degree at most `d`. -/
theorem totalDegree_le_of_weightLE {d : ℕ} {f : MvPolynomial σ R}
    (h : WeightLE (fun _ => 1) d f) : f.totalDegree ≤ d := by
  refine Finset.sup_le fun m hm => ?_
  have := weightLE_iff.1 h m (MvPolynomial.mem_support_iff.1 hm)
  rw [weight_const_eq, one_mul, Nat.cast_le, weight_apply] at this
  simpa using this

section Explicit

variable [DecidableEq σ]

/-- The weight supported on three variables. -/
theorem weight_three (x y z : σ) (a b c : ℤ) (p : σ →₀ ℕ) :
    weight (Pi.single x a + Pi.single y b + Pi.single z c) p = p x * a + p y * b + p z * c := by
  simp [weight_add_fun, weight_single_index]

/-- The weight supported on four variables. -/
theorem weight_four (w x y z : σ) (a b c e : ℤ) (p : σ →₀ ℕ) :
    weight (Pi.single w a + Pi.single x b + Pi.single y c + Pi.single z e) p =
      p w * a + p x * b + p y * c + p z * e := by
  simp [weight_add_fun, weight_single_index]

end Explicit

end POLY.MvPolynomial
