/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Analysis.Complex.ContinuousLog.Rouche
import TauCeti.Analysis.Polynomial.Irreducible

/-!
# Irreducibility criteria with a dominant coefficient

Let `f = xⁿ + a_{n-1} xⁿ⁻¹ + ⋯ + a₀ ∈ ℤ[x]` be monic with `n ≥ 1` and `a₀ ≠ 0`. This file
states three classical criteria (synopsis item 5.5) in which one coefficient dominates the others
and `f` is irreducible over `ℚ`:

* Perron: `|a_{n-1}| > 1 + |a_{n-2}| + ⋯ + |a₀|`, or `≥` together with `f(1) f(-1) ≠ 0`;
* Osada: `a₀ = ±p` with `p` prime and `p > 1 + |a_{n-1}| + ⋯ + |a₁|`;
* Brauer: `xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` with integers `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1`.

Irreducibility over `ℚ` is expressed as irreducibility of the image of `f` in `ℚ[X]`; since the
polynomials are monic, it is equivalent to irreducibility in `ℤ[X]` by Gauss's lemma. The
hypothesis `a₀ ≠ 0` cannot be dropped in Perron's criterion: `x² + 2x = x (x + 2)`.

The proofs rest on locating the complex roots: under Perron's hypothesis exactly one root has
absolute value at least `1` (Rouché's theorem, or an estimate on the unit circle), after which
TauCeti's `Polynomial.Monic.irreducible_of_card_outer_roots_eq_one` applies; Osada's criterion
bounds the roots of the factors. For Brauer's criterion, Rouché's theorem on circles of radius
`R` slightly above `1` compares `(x - 1) f = xⁿ⁺¹ - (1 + c₁)xⁿ + ∑ (cᵢ - c_{i+1}) xⁿ⁻ⁱ + cₙ` with
`-(1 + c₁)xⁿ`, and `f` has no root on the unit circle. Rouché's theorem is TauCeti's
`TauCeti.IsZeroMultiplicity.countP_dist_lt_eq_of_norm_sub_lt_add` with
`TauCeti.isZeroMultiplicity_eval_rootMultiplicity`.

## Main results

* `POLY.Polynomial.irreducible_of_perron`: Perron's criterion, strict inequality.
* `POLY.Polynomial.irreducible_of_perron_of_eval_ne_zero`: Perron's criterion, the case of
  equality when `f(1) f(-1) ≠ 0`.
* `POLY.Polynomial.irreducible_of_osada`: Osada's criterion.
* `POLY.Polynomial.irreducible_of_brauer`: Brauer's criterion.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), §2.2.2: Theorem 2.2.5 (Perron), p. 56,
  Theorem 2.2.6 (Brauer), p. 57, and Theorem 2.2.7 (Osada), p. 58.
-/

public section

open Polynomial Finset

namespace POLY

namespace Polynomial

/-- **Rouché's theorem on a circle** for complex polynomials: if `F, G ≠ 0` and
`‖F(w) - G(w)‖ < ‖F(w)‖ + ‖G(w)‖` for `‖w‖ = r`, then `F` and `G` have the same number of roots
in `‖z‖ < r`, counted with multiplicity. This is TauCeti's
`TauCeti.IsZeroMultiplicity.countP_dist_lt_eq_of_norm_sub_lt_add` for polynomials. -/
theorem countP_norm_lt_roots_eq {F G : ℂ[X]} (hF : F ≠ 0) (hG : G ≠ 0) {r : ℝ}
    (h : ∀ w : ℂ, ‖w‖ = r → ‖F.eval w - G.eval w‖ < ‖F.eval w‖ + ‖G.eval w‖) :
    G.roots.countP (fun z ↦ ‖z‖ < r) = F.roots.countP (fun z ↦ ‖z‖ < r) := by
  have hF' : TauCeti.IsZeroMultiplicity (fun w ↦ F.eval w) fun z ↦ F.roots.count z := by
    simpa only [count_roots] using TauCeti.isZeroMultiplicity_eval_rootMultiplicity hF
  have hG' : TauCeti.IsZeroMultiplicity (fun w ↦ G.eval w) fun z ↦ G.roots.count z := by
    simpa only [count_roots] using TauCeti.isZeroMultiplicity_eval_rootMultiplicity hG
  simpa only [dist_zero_right] using
    TauCeti.IsZeroMultiplicity.countP_dist_lt_eq_of_norm_sub_lt_add hF' hG' (c := 0) (r := r)
      fun w hw ↦ h w (mem_sphere_zero_iff_norm.mp hw)

/-- **Rouché's theorem on the unit circle** for complex polynomials: the case `r = 1` of
`POLY.Polynomial.countP_norm_lt_roots_eq`. -/
theorem countP_norm_lt_one_roots_eq {F G : ℂ[X]} (hF : F ≠ 0) (hG : G ≠ 0)
    (h : ∀ w : ℂ, ‖w‖ = 1 → ‖F.eval w - G.eval w‖ < ‖F.eval w‖ + ‖G.eval w‖) :
    G.roots.countP (fun z ↦ ‖z‖ < 1) = F.roots.countP (fun z ↦ ‖z‖ < 1) :=
  countP_norm_lt_roots_eq hF hG h

/-- **Perron's root count**: let `f ∈ ℤ[x]` be monic of degree `n ≥ 1` with `a = a_{n-1} ≠ 0`. If
`‖f(w) - a wⁿ⁻¹‖ < ‖f(w)‖ + ‖a wⁿ⁻¹‖` on the unit circle, then exactly one complex root of `f`,
counted with multiplicity, lies outside the open unit disc. -/
theorem card_outer_roots_eq_one {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree)
    (ha : f.coeff (f.natDegree - 1) ≠ 0)
    (h : ∀ w : ℂ, ‖w‖ = 1 →
      ‖(f.map (Int.castRingHom ℂ)).eval w - f.coeff (f.natDegree - 1) * w ^ (f.natDegree - 1)‖ <
        ‖(f.map (Int.castRingHom ℂ)).eval w‖ +
          ‖(f.coeff (f.natDegree - 1) : ℂ) * w ^ (f.natDegree - 1)‖) :
    ((f.map (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  set F := f.map (Int.castRingHom ℂ)
  have hFm : F.Monic := hf.map _
  have ha' : (f.coeff (f.natDegree - 1) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hG0 : (C (f.coeff (f.natDegree - 1) : ℂ) * X ^ (f.natDegree - 1)) ≠ 0 := by
    simp [ha]
  have hcount := countP_norm_lt_one_roots_eq hFm.ne_zero hG0 fun w hw ↦ by simpa using h w hw
  rw [roots_C_mul_X_pow ha'] at hcount
  have h0 : Multiset.countP (fun z : ℂ ↦ ‖z‖ < 1) {0} = 1 := by
    rw [← Multiset.cons_zero, Multiset.countP_cons_of_pos _ (by simp), Multiset.countP_zero]
  rw [Multiset.countP_nsmul, h0, mul_one] at hcount
  have hcard : Multiset.card F.roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hf.natDegree_map]
  have := Multiset.card_eq_countP_add_countP (fun z : ℂ ↦ ‖z‖ < 1) F.roots
  rw [← hcount, hcard, Multiset.countP_eq_card_filter] at this
  simp only [not_lt] at this
  omega

/-- The value of a monic `f ∈ ℤ[x]` of degree `n ≥ 1` at `w ∈ ℂ`, split as
`(a₀ + ⋯ + a_{n-2} wⁿ⁻²) + a_{n-1} wⁿ⁻¹ + wⁿ`. -/
theorem eval_map_eq_sum_add {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree) (w : ℂ) :
    (f.map (Int.castRingHom ℂ)).eval w =
      ∑ i ∈ range (f.natDegree - 1), (f.coeff i : ℂ) * w ^ i +
        f.coeff (f.natDegree - 1) * w ^ (f.natDegree - 1) + w ^ f.natDegree := by
  obtain ⟨m, hm⟩ : ∃ m, f.natDegree = m + 1 := ⟨f.natDegree - 1, by omega⟩
  rw [eval_eq_sum_range, hf.natDegree_map, hm, Nat.add_sub_cancel, Finset.sum_range_succ,
    Finset.sum_range_succ]
  simp only [coeff_map, eq_intCast]
  have hlead : f.coeff (m + 1) = 1 := by rw [← hm]; exact hf.coeff_natDegree
  rw [hlead, Int.cast_one, one_mul]

/-- On the unit circle, `‖a₀ + a₁ w + ⋯ + a_{k-1} w^{k-1}‖ ≤ |a₀| + ⋯ + |a_{k-1}|`. -/
theorem norm_sum_coeff_mul_pow_le (f : ℤ[X]) (k : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖∑ i ∈ range k, (f.coeff i : ℂ) * w ^ i‖ ≤ ∑ i ∈ range k, (|f.coeff i| : ℝ) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simp [hw, Complex.norm_intCast]

/-- On the unit circle, `‖f(w) - a_{n-1} wⁿ⁻¹‖ ≤ 1 + |a_{n-2}| + ⋯ + |a₀|` for a monic `f ∈ ℤ[x]` of
degree `n ≥ 1`. -/
theorem norm_eval_sub_le {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree) {w : ℂ}
    (hw : ‖w‖ = 1) :
    ‖(f.map (Int.castRingHom ℂ)).eval w - f.coeff (f.natDegree - 1) * w ^ (f.natDegree - 1)‖ ≤
      1 + ∑ i ∈ range (f.natDegree - 1), (|f.coeff i| : ℝ) := by
  rw [eval_map_eq_sum_add hf hn, add_sub_right_comm, add_sub_cancel_right, add_comm (1 : ℝ)]
  exact (norm_add_le _ _).trans (add_le_add (norm_sum_coeff_mul_pow_le f _ hw) (by simp [hw]))

/-- In the case of equality of Perron's criterion, `f` has no root on the unit circle: at such a
root the triangle inequality for `a_{n-1} wⁿ⁻¹ = -(wⁿ + a_{n-2} wⁿ⁻² + ⋯ + a₀)` is an equality,
which forces `w` to be real, so `w = ±1`. -/
theorem eval_ne_zero_of_perron {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree)
    (h : 1 + ∑ i ∈ range (f.natDegree - 1), (|f.coeff i| : ℝ) ≤ |(f.coeff (f.natDegree - 1) : ℝ)|)
    (h1 : f.eval 1 * f.eval (-1) ≠ 0) {w : ℂ} (hw : ‖w‖ = 1) :
    (f.map (Int.castRingHom ℂ)).eval w ≠ 0 := by
  intro hF0
  have hF := hF0
  rw [eval_map_eq_sum_add hf hn] at hF
  set R := ∑ i ∈ range (f.natDegree - 1), (f.coeff i : ℂ) * w ^ i
  set a := (f.coeff (f.natDegree - 1) : ℂ)
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hwn : w ^ f.natDegree ≠ 0 := pow_ne_zero _ hw0
  -- With `y = R / wⁿ`, `‖1 + y‖ = |a| ≥ 1 + ‖y‖`, so `y` is real and nonnegative.
  set y := R / w ^ f.natDegree
  have h1y : (1 + y) * w ^ f.natDegree = -(a * w ^ (f.natDegree - 1)) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hwn]
    linear_combination hF
  have hy : ‖y‖ ≤ ∑ i ∈ range (f.natDegree - 1), (|f.coeff i| : ℝ) := by
    rw [norm_div, norm_pow, hw, one_pow, div_one]
    exact norm_sum_coeff_mul_pow_le f _ hw
  have h2 : ‖1 + y‖ = |(f.coeff (f.natDegree - 1) : ℝ)| := by
    have := congrArg norm h1y
    rwa [norm_mul, norm_neg, norm_mul, norm_pow, norm_pow, hw, one_pow, one_pow, mul_one, mul_one,
      Complex.norm_intCast] at this
  have hnorm : ‖1 + y‖ = ‖(1 : ℂ)‖ + ‖y‖ := by
    have := norm_add_le (1 : ℂ) y
    rw [norm_one] at this ⊢
    linarith
  have hy' : 0 ≤ y.re ∧ y.im = 0 := by
    rcases Complex.norm_add_eq_iff.mp hnorm with h | h | h
    · exact absurd h one_ne_zero
    · rw [h]
      simp
    · rwa [Complex.arg_one, eq_comm, Complex.arg_eq_zero_iff] at h
  -- Hence `(1 + y) w = -a` is real with `1 + y > 0`, so `w` is real.
  have hwa : (1 + y) * w * w ^ (f.natDegree - 1) = -a * w ^ (f.natDegree - 1) := by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, h1y]
    ring
  replace hwa := mul_right_cancel₀ (pow_ne_zero _ hw0) hwa
  have hwim : w.im = 0 := by
    have := congrArg Complex.im hwa
    simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      hy'.2, zero_mul, add_zero, Complex.neg_im, a, Complex.intCast_im, neg_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (by linarith [hy'.1])
  have hre : |w.re| = 1 := by
    rw [← hw, ← Complex.re_add_im w, hwim]
    simp
  obtain ⟨k, hk, hwk⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ w = k := by
    rcases (abs_eq zero_le_one).mp hre with h' | h'
    · exact ⟨1, Or.inl rfl, Complex.ext (by simp [h']) (by simp [hwim])⟩
    · exact ⟨-1, Or.inr rfl, Complex.ext (by simp [h']) (by simp [hwim])⟩
  rw [hwk, eval_intCast_map, eq_intCast, Int.cast_eq_zero] at hF0
  rcases hk with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg] at hF0 <;> simp [hF0] at h1

/-- **Gauss's lemma** for monic integer polynomials: irreducibility in `ℤ[x]` gives irreducibility
over `ℚ`. -/
theorem Monic.irreducible_map_rat {f : ℤ[X]} (hf : f.Monic) (h : Irreducible f) :
    Irreducible (f.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp h

/-- **Perron's criterion**: let `f ∈ ℤ[x]` be monic of degree `n ≥ 1` with nonzero constant
term. If `|a_{n-1}| > 1 + |a_{n-2}| + ⋯ + |a₀|`, then `f` is irreducible over `ℚ`.
Prasolov, Theorem 2.2.5, p. 56. -/
theorem irreducible_of_perron {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree)
    (h0 : f.coeff 0 ≠ 0)
    (h : 1 + ∑ i ∈ range (f.natDegree - 1), |f.coeff i| < |f.coeff (f.natDegree - 1)|) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hpos : (0 : ℤ) < |f.coeff (f.natDegree - 1)| := lt_of_le_of_lt (by positivity) h
  have ha : f.coeff (f.natDegree - 1) ≠ 0 := abs_pos.mp hpos
  refine Monic.irreducible_map_rat hf (hf.irreducible_of_card_outer_roots_eq_one h0
    (card_outer_roots_eq_one hf hn ha fun w hw ↦ ?_))
  have hR : (1 + ∑ i ∈ range (f.natDegree - 1), (|f.coeff i| : ℝ)) <
      |(f.coeff (f.natDegree - 1) : ℝ)| := by exact_mod_cast h
  refine (norm_eval_sub_le hf hn hw).trans_lt (hR.trans_le ?_)
  simp [hw, Complex.norm_intCast]

/-- **Perron's criterion, case of equality**: let `f ∈ ℤ[x]` be monic of degree `n ≥ 1` with
nonzero constant term. If `|a_{n-1}| ≥ 1 + |a_{n-2}| + ⋯ + |a₀|` and `f(1) f(-1) ≠ 0`, then `f`
is irreducible over `ℚ`. Without the condition on `f(±1)` this fails: `x² + 2x + 1 = (x + 1)²`.
Prasolov, Theorem 2.2.5, p. 56. -/
theorem irreducible_of_perron_of_eval_ne_zero {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree)
    (h0 : f.coeff 0 ≠ 0)
    (h : 1 + ∑ i ∈ range (f.natDegree - 1), |f.coeff i| ≤ |f.coeff (f.natDegree - 1)|)
    (h1 : f.eval 1 * f.eval (-1) ≠ 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hpos : (0 : ℤ) < |f.coeff (f.natDegree - 1)| := lt_of_lt_of_le (by positivity) h
  have ha : f.coeff (f.natDegree - 1) ≠ 0 := abs_pos.mp hpos
  have hR : (1 + ∑ i ∈ range (f.natDegree - 1), (|f.coeff i| : ℝ)) ≤
      |(f.coeff (f.natDegree - 1) : ℝ)| := by exact_mod_cast h
  refine Monic.irreducible_map_rat hf (hf.irreducible_of_card_outer_roots_eq_one h0
    (card_outer_roots_eq_one hf hn ha fun w hw ↦ ?_))
  have hF := norm_pos_iff.mpr (eval_ne_zero_of_perron hf hn hR h1 hw)
  refine (norm_eval_sub_le hf hn hw).trans_lt (lt_of_le_of_lt hR ?_)
  simp only [norm_mul, norm_pow, hw, one_pow, mul_one, Complex.norm_intCast]
  linarith

/-- A monic `g ∈ ℤ[x]` of positive degree whose complex roots all lie outside the closed unit
disc has `|g(0)| > 1`, since `|g(0)|` is the product of the absolute values of the roots. -/
theorem one_lt_abs_coeff_zero {g : ℤ[X]} (hg : g.Monic) (hdeg : 0 < g.natDegree)
    (hroots : ∀ z ∈ (g.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖) : 1 < |g.coeff 0| := by
  set G := g.map (Int.castRingHom ℂ)
  have hG : G.Monic := hg.map _
  have hne : G.roots ≠ 0 := by
    intro h0
    have := IsAlgClosed.card_roots_eq_natDegree (p := G)
    rw [h0, hg.natDegree_map] at this
    simp only [Multiset.card_zero] at this
    omega
  have hprod : 1 < (G.roots.map fun z ↦ ‖z‖).prod := by
    simpa using Multiset.prod_map_lt_prod_map hne (fun _ ↦ (1 : ℝ)) (fun z ↦ ‖z‖)
      (fun _ _ ↦ zero_lt_one) hroots
  have hconstant := (IsAlgClosed.splits G).coeff_zero_eq_prod_roots_of_monic hG
  have hnorm : ‖(g.coeff 0 : ℂ)‖ = (G.roots.map fun z ↦ ‖z‖).prod := by
    simpa [G, norm_mul, norm_pow, Multiset.norm_prod] using congrArg norm hconstant
  rw [Complex.norm_intCast] at hnorm
  exact_mod_cast hnorm ▸ hprod

/-- The value of `f ∈ ℤ[x]` of degree `n ≥ 1` at `z ∈ ℂ`, split as
`a₀ + (a₁ z + ⋯ + a_{n-1} zⁿ⁻¹) + aₙ zⁿ`. -/
theorem eval_map_eq_add_sum_add (f : ℤ[X]) (hn : 0 < f.natDegree) (z : ℂ) :
    (f.map (Int.castRingHom ℂ)).eval z = f.coeff 0 + ∑ i ∈ Ioo 0 f.natDegree,
      (f.coeff i : ℂ) * z ^ i + f.coeff f.natDegree * z ^ f.natDegree := by
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _),
    Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hn]
  simp only [coeff_map, eq_intCast, pow_zero, mul_one]
  congr 3

/-- Under Osada's hypothesis every complex root `z` of `f` satisfies `‖z‖ > 1`: otherwise
`p = |a₀| ≤ 1 + |a₁| + ⋯ + |a_{n-1}| < p`. -/
theorem one_lt_norm_of_osada {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree) {p : ℕ}
    (h0 : f.coeff 0 = p ∨ f.coeff 0 = -p)
    (h : 1 + ∑ i ∈ Ioo 0 f.natDegree, |f.coeff i| < p) :
    ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖ := by
  intro z hz
  by_contra! hz1
  have hF := (mem_roots (hf.map _).ne_zero).mp hz
  rw [IsRoot.def, eval_map_eq_add_sum_add f hn, hf.coeff_natDegree, Int.cast_one, one_mul,
    add_assoc, add_eq_zero_iff_eq_neg] at hF
  have hp : (p : ℝ) = ‖(f.coeff 0 : ℂ)‖ := by
    rcases h0 with h0 | h0 <;> simp [h0]
  have hz' : ‖z‖ ^ f.natDegree ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
  have hsum : ‖∑ i ∈ Ioo 0 f.natDegree, (f.coeff i : ℂ) * z ^ i‖ ≤
      ∑ i ∈ Ioo 0 f.natDegree, (|f.coeff i| : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1)
  have hR : (1 + ∑ i ∈ Ioo 0 f.natDegree, (|f.coeff i| : ℝ)) < p := by exact_mod_cast h
  have := norm_add_le (∑ i ∈ Ioo 0 f.natDegree, (f.coeff i : ℂ) * z ^ i) (z ^ f.natDegree)
  rw [hp, hF, norm_neg] at hR
  rw [norm_pow] at this
  linarith

/-- **Osada's criterion**: let `f ∈ ℤ[x]` be monic of degree `n ≥ 1` whose constant term is
`±p` for a prime `p`. If `p > 1 + |a_{n-1}| + ⋯ + |a₁|`, then `f` is irreducible over `ℚ`.
Prasolov, Theorem 2.2.7, p. 58. -/
theorem irreducible_of_osada {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree) {p : ℕ}
    (hp : p.Prime) (h0 : f.coeff 0 = p ∨ f.coeff 0 = -p)
    (h : 1 + ∑ i ∈ Ioo 0 f.natDegree, |f.coeff i| < p) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hroots := one_lt_norm_of_osada hf hn h0 h
  refine Monic.irreducible_map_rat hf ((hf.irreducible_iff_natDegree).mpr ⟨fun h1 ↦ ?_, ?_⟩)
  · rw [h1, natDegree_one] at hn
    exact lt_irrefl 0 hn
  intro g k hg hk hgk
  by_contra! hdeg
  have hsub (q : ℤ[X]) (hq : q ∣ f) : ∀ z ∈ (q.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖ :=
    fun z hz ↦ hroots z (Multiset.subset_of_le (roots.le_of_dvd (hf.map _).ne_zero
      (Polynomial.map_dvd _ hq)) hz)
  have hg0 := one_lt_abs_coeff_zero hg (Nat.pos_of_ne_zero hdeg.1)
    (hsub g (Dvd.intro k hgk))
  have hk0 := one_lt_abs_coeff_zero hk (Nat.pos_of_ne_zero hdeg.2)
    (hsub k (Dvd.intro_left g hgk))
  rw [Int.abs_eq_natAbs] at hg0 hk0
  have hprod : (g.coeff 0).natAbs * (k.coeff 0).natAbs = p := by
    rw [← Int.natAbs_mul, ← mul_coeff_zero, hgk]
    rcases h0 with h0 | h0 <;> simp [h0]
  rcases (Nat.dvd_prime hp).mp (Dvd.intro _ hprod) with h1 | h1
  · omega
  · rw [h1] at hprod
    have : 1 < (k.coeff 0).natAbs := by exact_mod_cast hk0
    nlinarith [hp.two_le]

/-- The value of `xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` at `w ∈ ℂ`. -/
theorem eval_brauer (n : ℕ) (c : ℕ → ℤ) (w : ℂ) :
    ((X ^ n - ∑ i ∈ Icc 1 n, C (c i) * X ^ (n - i) : ℤ[X]).map (Int.castRingHom ℂ)).eval w =
      w ^ n - ∑ i ∈ Icc 1 n, (c i : ℂ) * w ^ (n - i) := by
  simp [Polynomial.map_sub, Polynomial.map_sum, eval_finsetSum]

/-- **Brauer's identity**: for `n = m + 1`,
`(w - 1)(wⁿ - c₁wⁿ⁻¹ - ⋯ - cₙ) = wⁿ⁺¹ - (1 + c₁)wⁿ + ∑_{i=1}^{n-1} (cᵢ - c_{i+1}) wⁿ⁻ⁱ + cₙ`,
with the sums indexed by `j = i - 1`. -/
theorem sub_one_mul_brauer_range (c : ℕ → ℤ) (w : ℂ) (m : ℕ) :
    (w - 1) * (w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j)) =
      w ^ (m + 2) - (1 + c 1) * w ^ (m + 1) +
        (∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) + c (m + 1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have hS : ∑ j ∈ range (m + 2), (c (j + 1) : ℂ) * w ^ (m + 1 - j) =
        w * ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) + c (m + 2) := by
      rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Nat.sub_add_comm (by omega), pow_succ]
      ring
    have hT : ∑ j ∈ range (m + 1), ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m + 1 - j) =
        w * ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) +
          ((c (m + 1) - c (m + 2) : ℤ) : ℂ) * w := by
      rw [Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel_left, pow_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Nat.sub_add_comm (by omega), pow_succ]
      ring
    rw [hS, hT]
    rw [Int.cast_sub (c (m + 1)) (c (m + 2))]
    linear_combination w * ih

/-- For `c₁ ≥ ⋯ ≥ c_{m+1}` and `‖w‖ ≥ 1`,
`‖∑_{i=1}^{m} (cᵢ - c_{i+1}) w^{m+1-i}‖ ≤ (c₁ - c_{m+1}) ‖w‖ᵐ`. -/
theorem norm_brauerTail_le {m : ℕ} {c : ℕ → ℤ} (hc : AntitoneOn c (Set.Icc 1 (m + 1)))
    {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j)‖ ≤
      ((c 1 - c (m + 1) : ℤ) : ℝ) * ‖w‖ ^ m := by
  have hnn (j : ℕ) (hj : j < m) : (0 : ℝ) ≤ ((c (j + 1) - c (j + 2) : ℤ) : ℝ) := by
    have := hc (a := j + 1) (b := j + 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    exact_mod_cast sub_nonneg.mpr this
  have htel : ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℝ) = ((c 1 - c (m + 1) : ℤ) : ℝ) := by
    push_cast
    exact Finset.sum_range_sub' (fun j ↦ (c (j + 1) : ℝ)) m
  rw [← htel, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  rw [norm_mul, norm_pow, Complex.norm_intCast, abs_of_nonneg (hnn j hj)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) (hnn j hj)

/-- Under Brauer's hypothesis with `n = m + 1 ≥ 2`, `xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` has no root on the
unit circle: at such a root `w`, Brauer's identity gives `Re w ≥ 1`, so `w = 1`, while the value
at `1` is `1 - c₁ - ⋯ - cₙ < 0`. -/
theorem brauer_ne_zero_of_norm_eq_one {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hcn : 1 ≤ c (m + 1)) {w : ℂ} (hw : ‖w‖ = 1) :
    w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) ≠ 0 := by
  intro h0
  have hid := sub_one_mul_brauer_range c w m
  rw [h0, mul_zero] at hid
  set T := ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) + c (m + 1)
  have hT : ‖T‖ ≤ c 1 := by
    have h1 := norm_brauerTail_le hc hw.ge
    rw [hw, one_pow, mul_one] at h1
    have h2 := norm_add_le (∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j))
      (c (m + 1) : ℂ)
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (zero_le_one.trans hcn))] at h2
    rw [Int.cast_sub] at h1
    linarith
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hwm : w ^ (m + 1) ≠ 0 := pow_ne_zero _ hw0
  -- `T / w^{m+1} = 1 + c₁ - w`
  have hsplit : T / w ^ (m + 1) = 1 + c 1 - w := by
    rw [div_eq_iff hwm]
    linear_combination -hid
  have hre := congrArg Complex.re hsplit
  have hTre : (T / w ^ (m + 1)).re ≤ c 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_pow, hw, one_pow, div_one]
    exact hT
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.intCast_re] at hre
  have hwre : 1 ≤ w.re := by linarith
  have hw1 : w = 1 := by
    have hn := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at hn
    have hre1 : w.re ≤ 1 := hw ▸ Complex.re_le_norm w
    have hre' : w.re = 1 := le_antisymm hre1 hwre
    refine Complex.ext hre' ?_
    rw [hre'] at hn
    simp only [Complex.one_im]
    nlinarith [sq_nonneg w.im]
  subst hw1
  simp only [one_pow, mul_one] at h0
  have hsum : (m + 1 : ℤ) ≤ ∑ j ∈ range (m + 1), c (j + 1) := by
    have := Finset.card_nsmul_le_sum (range (m + 1)) (fun j ↦ c (j + 1)) 1 fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact hcn.trans (hc ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega))
    simpa using this
  have : (1 : ℂ) = ((∑ j ∈ range (m + 1), c (j + 1) : ℤ) : ℂ) := by
    push_cast
    linear_combination h0
  have h' : (1 : ℤ) = ∑ j ∈ range (m + 1), c (j + 1) := by exact_mod_cast this
  omega

/-- A sum over `1 ≤ i ≤ m` as a sum over `j < m` with `i = j + 1`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ i ∈ Icc 1 m, g i = ∑ j ∈ range m, g (j + 1) := by
  have h : Icc 1 m = Ico 1 (m + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]

/-- The value of `x^{m+1} - c₁x^m - ⋯ - c_{m+1}` at `w`, with the sum indexed by `j = i - 1`. -/
theorem eval_brauer_range (m : ℕ) (c : ℕ → ℤ) (w : ℂ) :
    ((X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
      (Int.castRingHom ℂ)).eval w =
      w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) := by
  rw [eval_brauer, sum_Icc_one_eq_sum_range]
  simp only [Nat.add_sub_add_right]

/-- The estimate behind Brauer's criterion on the circle of radius `R ∈ (1, 3/2]`: for
`a ≥ b ≥ 1` and `m ≥ 1`, `R^{m+2} + (a - b) Rᵐ + b < (1 + a) R^{m+1}`. -/
theorem brauer_ineq {m : ℕ} (hm : 1 ≤ m) {a b R : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) (hR : 1 < R)
    (hR' : R ≤ 3 / 2) :
    R ^ (m + 2) + (a - b) * R ^ m + b < (1 + a) * R ^ (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hQ : 1 ≤ R ^ k := one_le_pow₀ hR.le
  have hpos : 0 < (R - 1) * (a * R + b - R ^ 2) := by
    refine mul_pos (by linarith) ?_
    nlinarith
  have : (1 + a) * R ^ (k + 1 + 1) - (R ^ (k + 1 + 2) + (a - b) * R ^ (k + 1) + b) =
      R ^ k * ((R - 1) * (a * R + b - R ^ 2)) + b * (R ^ k - 1) := by ring
  nlinarith [mul_pos (by linarith : (0 : ℝ) < R ^ k) hpos]

/-- The terms `c₁xᵐ + ⋯ + c_{m+1}` have degree at most `m`. -/
theorem natDegree_brauerSum_le (m : ℕ) (c : ℕ → ℤ) :
    (∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [Finset.mem_Icc] at hi
  omega

/-- The Brauer polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` is monic. -/
theorem monic_brauer (m : ℕ) (c : ℕ → ℤ) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).Monic :=
  monic_X_pow_sub ((degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
    (natDegree_brauerSum_le m c))).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))

/-- The Brauer polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` has degree `m + 1`. -/
theorem natDegree_brauer (m : ℕ) (c : ℕ → ℤ) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).natDegree = m + 1 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact (natDegree_brauerSum_le m c).trans_lt (Nat.lt_succ_self m)

/-- The constant term of `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` is `-c_{m+1}`. -/
theorem coeff_zero_brauer (m : ℕ) (c : ℕ → ℤ) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).coeff 0 =
      -c (m + 1) := by
  rw [coeff_sub, coeff_X_pow, finsetSum_coeff, Finset.sum_eq_single (m + 1)]
  · simp
  · intro i hi hne
    rw [Finset.mem_Icc] at hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h

/-- **Brauer's root count on a circle**: for `m ≥ 1`, `c₁ ≥ ⋯ ≥ c_{m+1} ≥ 1` and
`1 < R ≤ 3/2`, the polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` has exactly `m` roots in `‖z‖ < R`.
By Rouché, `(x - 1)` times it has as many roots there as `-(1 + c₁) x^{m+1}`. -/
theorem countP_brauer_roots {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hcn : 1 ≤ c (m + 1)) {R : ℝ} (hR : 1 < R)
    (hR' : R ≤ 3 / 2) :
    ((X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
      (Int.castRingHom ℂ)).roots.countP (fun z ↦ ‖z‖ < R) = m := by
  set P := (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
    (Int.castRingHom ℂ)
  have hP : P ≠ 0 := ((monic_brauer m c).map _).ne_zero
  have hc1 : c (m + 1) ≤ c 1 := hc ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
  have ha : (1 + c 1 : ℂ) ≠ 0 := by
    have : (0 : ℤ) < 1 + c 1 := by omega
    exact_mod_cast this.ne'
  have hF : (X - C 1) * P ≠ 0 := mul_ne_zero (X_sub_C_ne_zero 1) hP
  have hG : C (-(1 + c 1 : ℂ)) * X ^ (m + 1) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, C_eq_zero, neg_eq_zero]) (pow_ne_zero _ X_ne_zero)
  have hcount := countP_norm_lt_roots_eq hF hG (r := R) fun w hw ↦ by
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_brauer_range, sub_one_mul_brauer_range, eval_mul,
      eval_C, eval_pow, eval_X]
    have hG' : ‖-(1 + c 1 : ℂ) * w ^ (m + 1)‖ = (1 + c 1 : ℝ) * R ^ (m + 1) := by
      rw [norm_mul, norm_neg, norm_pow, hw]
      congr 1
      have : (0 : ℝ) ≤ ((1 + c 1 : ℤ) : ℝ) := by
        have : (0 : ℤ) ≤ 1 + c 1 := by omega
        exact_mod_cast this
      have e : (1 + c 1 : ℂ) = ((1 + c 1 : ℤ) : ℂ) := by push_cast; rfl
      rw [e, Complex.norm_intCast, abs_of_nonneg this]
      push_cast
      rfl
    have hbound := norm_brauerTail_le hc (w := w) (by rw [hw]; exact hR.le)
    rw [hw, Int.cast_sub] at hbound
    have hineq := brauer_ineq hm (a := c 1) (b := c (m + 1)) (R := R) (by exact_mod_cast hcn)
      (by exact_mod_cast hc1) hR hR'
    have hcnorm : ‖(c (m + 1) : ℂ)‖ = c (m + 1) := by
      rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (zero_le_one.trans hcn))]
    set S := ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j)
    have hFG : w ^ (m + 2) - (1 + c 1 : ℂ) * w ^ (m + 1) + (S + c (m + 1)) -
        -(1 + c 1 : ℂ) * w ^ (m + 1) = w ^ (m + 2) + S + c (m + 1) := by ring
    rw [hFG]
    calc _ ≤ ‖w ^ (m + 2)‖ + ‖S‖ + ‖(c (m + 1) : ℂ)‖ := norm_add₃_le
      _ ≤ R ^ (m + 2) + (c 1 - c (m + 1)) * R ^ m + c (m + 1) := by
        rw [norm_pow, hw, hcnorm]
        linarith
      _ < ‖-(1 + c 1 : ℂ) * w ^ (m + 1)‖ := hG' ▸ hineq
      _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)
  rw [roots_C_mul_X_pow (neg_ne_zero.mpr ha), roots_mul hF, roots_X_sub_C,
    Multiset.countP_add, Multiset.countP_nsmul] at hcount
  have h0 : Multiset.countP (fun z : ℂ ↦ ‖z‖ < R) {0} = 1 := by
    rw [← Multiset.cons_zero, Multiset.countP_cons_of_pos _ (by rw [norm_zero]; linarith),
      Multiset.countP_zero]
  have h1 : Multiset.countP (fun z : ℂ ↦ ‖z‖ < R) {1} = 1 := by
    rw [← Multiset.cons_zero, Multiset.countP_cons_of_pos _ (by simpa using hR),
      Multiset.countP_zero]
  rw [h0, h1] at hcount
  omega

/-- For finitely many complex numbers there is `R ∈ (1, 3/2]` with no `z` in `1 < ‖z‖ < R`. -/
theorem exists_radius (M : Multiset ℂ) :
    ∃ R : ℝ, 1 < R ∧ R ≤ 3 / 2 ∧ ∀ z ∈ M, 1 < ‖z‖ → R ≤ ‖z‖ := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨3 / 2, by norm_num, le_rfl, fun z hz ↦ absurd hz (Multiset.notMem_zero z)⟩
  | cons a M ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih
    by_cases ha : 1 < ‖a‖
    · refine ⟨min R ‖a‖, lt_min h1 ha, (min_le_left _ _).trans h2, fun z hz hz1 ↦ ?_⟩
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 z hz hz1)
    · refine ⟨R, h1, h2, fun z hz hz1 ↦ ?_⟩
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact absurd hz1 ha
      · exact h3 z hz hz1

/-- Under Brauer's hypothesis with `n = m + 1 ≥ 2`, exactly one complex root of
`xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ`, counted with multiplicity, lies outside the open unit disc. -/
theorem card_outer_roots_brauer {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hcn : 1 ≤ c (m + 1)) :
    (((X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
      (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  set P := (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
    (Int.castRingHom ℂ)
  have hP : P ≠ 0 := ((monic_brauer m c).map _).ne_zero
  have hcircle (z : ℂ) (hz : z ∈ P.roots) : ‖z‖ ≠ 1 := fun h ↦ by
    have := (mem_roots hP).mp hz
    rw [IsRoot.def, eval_brauer_range] at this
    exact brauer_ne_zero_of_norm_eq_one hm hc hcn h this
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_radius P.roots
  have hcount := countP_brauer_roots hm hc hcn hR1 hR2
  have heq : P.roots.countP (fun z ↦ ‖z‖ < R) = P.roots.countP (fun z ↦ ‖z‖ < 1) := by
    refine Multiset.countP_congr rfl fun z hz ↦ ?_
    simp only [eq_iff_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ h.trans hR1⟩
    by_contra! h'
    have := hR3 z hz (lt_of_le_of_ne h' (hcircle z hz).symm)
    linarith
  have hcard : Multiset.card P.roots = m + 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, (monic_brauer m c).natDegree_map,
      natDegree_brauer]
  have := Multiset.card_eq_countP_add_countP (fun z : ℂ ↦ ‖z‖ < 1) P.roots
  rw [← heq, hcount, hcard, Multiset.countP_eq_card_filter] at this
  simp only [not_lt] at this
  omega

/-- **Brauer's criterion**: if `n ≥ 1` and `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1` are integers, then
`xⁿ - c₁xⁿ⁻¹ - c₂xⁿ⁻² - ⋯ - cₙ` is irreducible over `ℚ`. The source assumes `n ≥ 2`; for
`n = 1` the polynomial has degree one. Prasolov, Theorem 2.2.6, p. 57. -/
theorem irreducible_of_brauer {n : ℕ} (hn : 0 < n) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 n)) (hcn : 1 ≤ c n) :
    Irreducible ((X ^ n - ∑ i ∈ Icc 1 n, C (c i) * X ^ (n - i) : ℤ[X]).map
      (Int.castRingHom ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Monic.irreducible_map_rat (monic_brauer m c) ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : (X ^ (0 + 1) - ∑ i ∈ Icc 1 (0 + 1), C (c i) * X ^ (0 + 1 - i) : ℤ[X]) =
        X - C (c 1) := by simp
    rw [h]
    exact irreducible_X_sub_C _
  · refine (monic_brauer m c).irreducible_of_card_outer_roots_eq_one ?_
      (card_outer_roots_brauer hm hc hcn)
    rw [coeff_zero_brauer]
    omega

end Polynomial

end POLY
