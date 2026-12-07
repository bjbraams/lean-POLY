/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.RealRoots.Isolation

import POLY.RealRoots.Descartes

/-!
# Vincent's theorem

Let `f` be a squarefree polynomial over an archimedean ordered field and let `pₘ/qₘ` be the
convergents of a simple continued fraction `[a₀; a₁, a₂, …]`. Vincent's theorem (synopsis
item 7.9) states that for all large `m` the Möbius transform
`(qₘy + qₘ₋₁)ⁿ f((pₘy + pₘ₋₁)/(qₘy + qₘ₋₁))` has at most one sign variation, and that the open
interval between `pₘ₋₁/qₘ₋₁` and `pₘ/qₘ` contains at most one root of `f`. The
continued-fraction method of real root isolation rests on it. Both statements fail over
non-archimedean real closed fields, where two roots can be infinitely close. Running-time bounds
for the continued-fraction method (in particular the Uspensky–Akritas bound on the number of
steps) are not formalized.

## Main definitions

* `POLY.convergentNum`, `POLY.convergentDen`: numerators and denominators of the convergents
  of a simple continued fraction.

## Main results

* `POLY.convergentNum_mul_convergentDen_sub`: `pₘqₘ₋₁ - pₘ₋₁qₘ = (-1)ᵐ⁺¹`.
* `POLY.one_le_convergentDen_and_le`: `qₘ ≥ 1` and `qₘ ≥ m` when `aₘ ≥ 1` for `m ≥ 1`.
* `POLY.Polynomial.vincent`, `POLY.Polynomial.vincent_countP_le_one`: Vincent's theorem over an
  archimedean ordered field.

## Proofs

The transform by consecutive convergents is a rescaled `(1 + y)ⁿ f((c + dy)/(1 + y))` with
`c = pₘ₋₁/qₘ₋₁`, `d = pₘ/qₘ` and `|d - c| = 1/(qₘ qₘ₋₁)`, which tends to `0`; the bound
`POLY.Polynomial.intervalSignVariations_le_one_of_separated` for short intervals then applies,
as in the proof of termination of the bisection method. Both statements are proved over `ℝ` and
transferred to an archimedean ordered field `K` along its order embedding into `ℝ`
(`POLY.Polynomial.exists_strictMono_ringHom_real`), which keeps the sign variations.

## References

* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 5.6 (Vincent), pp. 202–204.
* J. M. McNamee, *Numerical Methods for Roots of Polynomials, Part I*, Theorem 3.3.3, p. 56.
-/

public section

open Polynomial

namespace POLY

section ContinuedFraction

/-- The numerators of the convergents of the simple continued fraction `[a₀; a₁, a₂, …]`, shifted
by one: `convergentNum a (m + 1) = pₘ`, with `convergentNum a 0 = p₋₁ = 1`, `p₀ = a₀` and
`pₘ₊₁ = aₘ₊₁ pₘ + pₘ₋₁`. -/
def convergentNum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 0
  | m + 2 => a (m + 1) * convergentNum a (m + 1) + convergentNum a m

/-- The denominators of the convergents of the simple continued fraction `[a₀; a₁, a₂, …]`,
shifted by one: `convergentDen a (m + 1) = qₘ`, with `convergentDen a 0 = q₋₁ = 0`, `q₀ = 1` and
`qₘ₊₁ = aₘ₊₁ qₘ + qₘ₋₁`. -/
def convergentDen (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => a (m + 1) * convergentDen a (m + 1) + convergentDen a m

@[simp] theorem convergentNum_zero (a : ℕ → ℕ) : convergentNum a 0 = 1 := (rfl)

@[simp] theorem convergentNum_one (a : ℕ → ℕ) : convergentNum a 1 = a 0 := (rfl)

theorem convergentNum_add_two (a : ℕ → ℕ) (m : ℕ) :
    convergentNum a (m + 2) = a (m + 1) * convergentNum a (m + 1) + convergentNum a m :=
  (rfl)

@[simp] theorem convergentDen_zero (a : ℕ → ℕ) : convergentDen a 0 = 0 := (rfl)

@[simp] theorem convergentDen_one (a : ℕ → ℕ) : convergentDen a 1 = 1 := (rfl)

theorem convergentDen_add_two (a : ℕ → ℕ) (m : ℕ) :
    convergentDen a (m + 2) = a (m + 1) * convergentDen a (m + 1) + convergentDen a m :=
  (rfl)

/-- The determinant formula `pₘ qₘ₋₁ - pₘ₋₁ qₘ = (-1)ᵐ⁺¹`. -/
theorem convergentNum_mul_convergentDen_sub (a : ℕ → ℕ) (m : ℕ) :
    (convergentNum a (m + 1) : ℤ) * convergentDen a m -
        convergentNum a m * convergentDen a (m + 1) = (-1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [convergentNum_add_two, convergentDen_add_two, pow_succ, ← ih]
    push_cast
    ring

/-- If `aₘ ≥ 1` for `m ≥ 1`, then `qₘ ≥ 1` and `qₘ ≥ m`. -/
theorem one_le_convergentDen_and_le (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) (m : ℕ) :
    1 ≤ convergentDen a (m + 1) ∧ m ≤ convergentDen a (m + 1) := by
  suffices h : ∀ m, (1 ≤ convergentDen a (m + 1) ∧ m ≤ convergentDen a (m + 1)) ∧
      (1 ≤ convergentDen a (m + 2) ∧ m + 1 ≤ convergentDen a (m + 2)) from (h m).1
  intro m
  induction m with
  | zero =>
    have h2 : convergentDen a 2 = a 1 := by simp [convergentDen_add_two]
    have := ha 0
    simp only [zero_add, convergentDen_one, h2] at this ⊢
    omega
  | succ m ih =>
    obtain ⟨⟨h1, -⟩, h3, h4⟩ := ih
    refine ⟨⟨h3, h4⟩, ?_⟩
    have e : convergentDen a (m + 1 + 2) =
        a (m + 2) * convergentDen a (m + 2) + convergentDen a (m + 1) :=
      convergentDen_add_two a (m + 1)
    have h5 : convergentDen a (m + 2) ≤ a (m + 2) * convergentDen a (m + 2) :=
      Nat.le_mul_of_pos_left _ (ha (m + 1))
    rw [e]
    omega

end ContinuedFraction

namespace Polynomial

/-- For all large `m` the interval between consecutive convergents `pₘ₋₁/qₘ₋₁` and `pₘ/qₘ` is
nondegenerate and shorter than half the distance between any two distinct roots of `f` in
`ℝ[i]`. -/
private theorem vincent_aux (f : ℝ[X]) (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M, 0 < (convergentDen a m : ℝ) ∧ 0 < (convergentDen a (m + 1) : ℝ) ∧
      (convergentNum a m : ℝ) / convergentDen a m ≠
        (convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1) ∧
      ∀ z ∈ (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots,
        ∀ w ∈ (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots, z ≠ w →
          4 * ((convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1) -
            (convergentNum a m : ℝ) / convergentDen a m) ^ 2 <
            (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  obtain ⟨ε, hε, hsep⟩ :=
    exists_pos_forall_ne_le (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 / ε)
  refine ⟨M₀ + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hq' := one_le_convergentDen_and_le a ha m
  have hq := one_le_convergentDen_and_le a ha (m + 1)
  have hQ'1 : (1 : ℝ) ≤ convergentDen a (m + 1) := by exact_mod_cast hq'.1
  have hQ1 : (M₀ : ℝ) + 1 ≤ convergentDen a (m + 1 + 1) := by
    exact_mod_cast (show M₀ + 1 ≤ _ by omega)
  have hD : ((convergentNum a (m + 1 + 1) : ℝ) * convergentDen a (m + 1) -
      convergentNum a (m + 1) * convergentDen a (m + 1 + 1)) ^ 2 = 1 := by
    have h := convergentNum_mul_convergentDen_sub a (m + 1)
    have h2 : ((convergentNum a (m + 1 + 1) : ℤ) * convergentDen a (m + 1) -
        convergentNum a (m + 1) * convergentDen a (m + 1 + 1)) ^ 2 = 1 := by
      rw [h, ← pow_mul, (Even.mul_left even_two _).neg_one_pow]
    have h3 := congrArg (Int.cast : ℤ → ℝ) h2
    push_cast at h3
    exact h3
  set Q : ℝ := ((convergentDen a (m + 1 + 1) : ℕ) : ℝ)
  set Q' : ℝ := ((convergentDen a (m + 1) : ℕ) : ℝ)
  set P : ℝ := ((convergentNum a (m + 1 + 1) : ℕ) : ℝ)
  set P' : ℝ := ((convergentNum a (m + 1) : ℕ) : ℝ)
  have hQ : 0 < Q := by linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
  have hQ' : 0 < Q' := by linarith
  have hdc : (P / Q - P' / Q') ^ 2 = 1 / (Q * Q') ^ 2 := by
    rw [div_sub_div _ _ hQ.ne' hQ'.ne', div_pow, show P * Q' - Q * P' = P * Q' - P' * Q by ring,
      hD]
  have hQQ : Q ≤ (Q * Q') ^ 2 := by
    have h1 : Q ≤ Q * Q' := by nlinarith
    have h2 : 1 ≤ Q * Q' := by nlinarith
    nlinarith
  have hlt : 4 * (P / Q - P' / Q') ^ 2 < ε := by
    rw [hdc]
    have h1 : 4 / ε < Q := by linarith
    rw [div_lt_iff₀ hε] at h1
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hQ', hQ, fun h => ?_, fun z hz w hw hzw => hlt.trans_le (hsep z hz w hw hzw)⟩
  rw [h, sub_self, zero_pow two_ne_zero] at hdc
  exact (one_div_pos.2 (by positivity)).ne hdc

/-- Vincent's theorem over `ℝ`. -/
private theorem vincent_real {f : ℝ[X]} (hf : Squarefree f) (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M,
      (mobiusTransform f (convergentNum a (m + 1)) (convergentNum a m)
        (convergentDen a (m + 1)) (convergentDen a m)).signVariations ≤ 1 := by
  obtain ⟨M, hM⟩ := vincent_aux f a ha
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨hQ', hQ, hcd, hsep⟩ := hM m hm
  rw [mobiusTransform_eq_C_mul_comp f _ _ hQ.ne' hQ'.ne',
    signVariations_C_mul_comp_C_mul_X _ (pow_ne_zero _ hQ'.ne') (div_pos hQ hQ'),
    ← intervalSignVariations_def]
  exact intervalSignVariations_le_one_of_separated hf hcd hsep

/-- Vincent's theorem, root count, over `ℝ`. -/
private theorem vincent_countP_le_one_real {f : ℝ[X]} (hf : Squarefree f) (a : ℕ → ℕ)
    (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M, f.roots.countP (fun x =>
      min ((convergentNum a m : ℝ) / convergentDen a m)
          ((convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1)) < x ∧
        x < max ((convergentNum a m : ℝ) / convergentDen a m)
          ((convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1))) ≤ 1 := by
  obtain ⟨M, hM⟩ := vincent_aux f a ha
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨-, -, hcd, hsep⟩ := hM m hm
  set c : ℝ := (convergentNum a m : ℝ) / convergentDen a m
  set d : ℝ := (convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1)
  have hlt : min c d < max c d := min_lt_max.2 hcd
  have hsq : (max c d - min c d) ^ 2 = (d - c) ^ 2 := by
    rcases le_total c d with h | h
    · rw [max_eq_right h, min_eq_left h]
    · rw [max_eq_left h, min_eq_right h]
      ring
  obtain ⟨k, hk⟩ := exists_intervalSignVariations_eq_add_two_mul f hlt
  have := intervalSignVariations_le_one_of_separated hf hlt.ne fun z hz w hw hzw => by
    rw [hsq]
    exact hsep z hz w hw hzw
  omega

/-- **Vincent's theorem.** Let `f` be a squarefree polynomial over an archimedean ordered field
`K` (for instance `ℚ` or `ℝ`), let `a₀ ≥ 0` and `a₁, a₂, … ≥ 1` be integers, and let `pₘ/qₘ`
be the convergents of `[a₀; a₁, a₂, …]`. Then for all sufficiently large `m` the polynomial
`(qₘy + qₘ₋₁)ⁿ f((pₘy + pₘ₋₁)/(qₘy + qₘ₋₁))` has at most one sign variation (Mignotte,
Theorem 5.6, pp. 202–204; McNamee, Theorem 3.3.3, p. 56). The proof embeds `K` into `ℝ` in
order. Over a non-archimedean real closed field the statement fails: for an infinitesimal
`ε > 0`, the golden ratio `g = [1; 1, 1, …]` and `f = (x - g - ε)(x - g - 2ε)`, both roots lie
strictly between any two consecutive convergents. -/
theorem vincent {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    {f : K[X]} (hf : Squarefree f) (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M,
      (mobiusTransform f (convergentNum a (m + 1)) (convergentNum a m)
        (convergentDen a (m + 1)) (convergentDen a m)).signVariations ≤ 1 := by
  obtain ⟨φ, hφ⟩ := exists_strictMono_ringHom_real K
  have hfφ : Squarefree (f.map φ) := (PerfectField.separable_iff_squarefree.2 hf).map.squarefree
  obtain ⟨M, hM⟩ := vincent_real hfφ a ha
  refine ⟨M, fun m hm => ?_⟩
  rw [← signVariations_map hφ, mobiusTransform_map φ hφ.injective]
  simpa using hM m hm

/-- **Vincent's theorem, root count.** Under the hypotheses of `vincent`, for all sufficiently
large `m` the open interval between `pₘ₋₁/qₘ₋₁` and `pₘ/qₘ` contains at most one root of `f`,
counted with multiplicity (Mignotte, Theorem 5.6, pp. 202–204). The field `K` is archimedean,
as in `vincent`. -/
theorem vincent_countP_le_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {f : K[X]} (hf : Squarefree f) (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ a (m + 1)) :
    ∃ M, ∀ m ≥ M, f.roots.countP (fun x =>
      min ((convergentNum a m : K) / convergentDen a m)
          ((convergentNum a (m + 1) : K) / convergentDen a (m + 1)) < x ∧
        x < max ((convergentNum a m : K) / convergentDen a m)
          ((convergentNum a (m + 1) : K) / convergentDen a (m + 1))) ≤ 1 := by
  obtain ⟨φ, hφ⟩ := exists_strictMono_ringHom_real K
  have hfφ : Squarefree (f.map φ) := (PerfectField.separable_iff_squarefree.2 hf).map.squarefree
  obtain ⟨M, hM⟩ := vincent_countP_le_one_real hfφ a ha
  refine ⟨M, fun m hm => le_trans ?_ (hM m hm)⟩
  set c : K := (convergentNum a m : K) / convergentDen a m
  set d : K := (convergentNum a (m + 1) : K) / convergentDen a (m + 1)
  have hc : φ c = (convergentNum a m : ℝ) / convergentDen a m := by simp [c]
  have hd : φ d = (convergentNum a (m + 1) : ℝ) / convergentDen a (m + 1) := by simp [d]
  rw [← hc, ← hd]
  calc f.roots.countP (fun x => min c d < x ∧ x < max c d)
      = f.roots.countP (fun x => min (φ c) (φ d) < φ x ∧ φ x < max (φ c) (φ d)) :=
        Multiset.countP_congr rfl fun x _ => by
          rw [← hφ.monotone.map_min, ← hφ.monotone.map_max, hφ.lt_iff_lt, hφ.lt_iff_lt]
    _ ≤ _ := countP_roots_le_countP_roots_map
        (fun y : ℝ => min (φ c) (φ d) < y ∧ y < max (φ c) (φ d)) hφ.injective f

end Polynomial

end POLY
