/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import POLY.Positivity.Homogenize
import POLY.Positivity.OneVariable
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Psd polynomials in one variable as values of the norm form `η² + q ξ²`

Let `R` be a real closed field and `q ∈ R[x]` a positive definite quadratic. Every psd
polynomial `F ∈ R[x]` can be written `F = η² + q ξ²` with `η, ξ ∈ R[x]` (Pfister–Scheiderer,
Proposition 1.1(a)). After an affine change of variable `q` is a positive multiple of `1 + x²`.
For a psd quadratic `F` there is `μ ≥ 0` with `F - μ(1 + x²)` the square of a linear
polynomial; the general case follows from the factorization of psd polynomials into
nonnegative constants, squares of linear factors and positive definite quadratics, and the
multiplication formula `(a² + q b²)(c² + q d²) = (ac + q bd)² + q (ad - bc)²`.

From this we derive the univariate core of Pfister's proof that a psd ternary quartic with a
nontrivial real zero is a sum of three squares (Pfister–Scheiderer, 2.2–2.3): if
`p₂, p₄ ≥ 0` and `p₃² ≤ 4 p₂ p₄` pointwise, with `deg p₂ ≤ 2`, then there are polynomials with
`l₁² + l₂² = p₂`, `2 (h₁ l₁ + h₂ l₂) = p₃` and `ξ² + h₁² + h₂² = p₄`.

The induction principle follows the factorization in `POLY.Positivity.OneVariable` and uses
that irreducible polynomials over a real closed field have degree at most two (TauCeti's
`Polynomial.natDegree_le_two_of_irreducible`).

## Main results

* `POLY.Polynomial.induction_of_nonneg`: an induction principle for psd polynomials.
* `POLY.Polynomial.exists_eq_sq_add_mul_sq`: `F = η² + q ξ²` for psd `F` and positive definite
  quadratic `q`.
* `POLY.Polynomial.exists_quartic_decomposition`: the univariate core of Pfister's argument.
* `POLY.Polynomial.natDegree_le_of_sum_sq_eq`: a degree bound for the terms of a sum of squares.

## References

* A. Pfister, C. Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*,
  J. Algebra 371 (2012), 1–25, Proposition 1.1, Corollary 1.2 and Sections 2.2–2.3
  (arXiv:1009.3144, pp. 5–7).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over an ordered field, if a sum of squares of polynomials has degree at most `2 n`, then
every term has degree at most `n`: the leading coefficients cannot cancel. -/
theorem natDegree_le_of_sum_sq_eq {ι : Type*} {s : Finset ι} {g : ι → R[X]} {p : R[X]} {n : ℕ}
    (hp : ∑ i ∈ s, g i ^ 2 = p) (hn : p.natDegree ≤ 2 * n) {i : ι} (hi : i ∈ s) :
    (g i).natDegree ≤ n := by
  classical
  by_contra! hlt
  set m := s.sup fun j => (g j).natDegree with hm
  have hle (k : ι) (hk : k ∈ s) : (g k).natDegree ≤ m :=
    Finset.le_sup (f := fun j => (g j).natDegree) hk
  have hmi := hle i hi
  obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup s ⟨i, hi⟩ fun j => (g j).natDegree
  rw [← hm] at hjm
  have hcoeff : p.coeff (2 * m) = ∑ k ∈ s, (g k).coeff m ^ 2 := by
    rw [← hp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact coeff_pow_of_natDegree_le (hle k hk)
  rw [coeff_eq_zero_of_natDegree_lt (by omega), eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)] at hcoeff
  have hg0 : g j ≠ 0 := fun h => by rw [h, natDegree_zero] at hjm; omega
  refine leadingCoeff_ne_zero.2 hg0 ?_
  rw [leadingCoeff, ← hjm]
  exact pow_eq_zero_iff two_ne_zero |>.1 (hcoeff j hj)

variable [IsRealClosed R]

/-- **Induction principle for psd polynomials.** Over a real closed field, a property of
polynomials that holds for nonnegative constants, squares `(x - a)²` and monic quadratics
without roots, and is closed under multiplication, holds for every psd polynomial. -/
theorem induction_of_nonneg {P : R[X] → Prop} (hC : ∀ c, 0 ≤ c → P (C c))
    (hmul : ∀ p q, P p → P q → P (p * q)) (hsq : ∀ a : R, P ((X - C a) ^ 2))
    (hquad : ∀ p : R[X], p.Monic → p.natDegree = 2 → (∀ x, ¬ p.IsRoot x) → P p)
    {f : R[X]} (hf : ∀ a, 0 ≤ f.eval a) : P f := by
  by_cases hf0 : f = 0
  · simpa [hf0] using hC 0 le_rfl
  have hlc := leadingCoeff_pos_of_nonneg hf0 hf
  have hev := even_rootMultiplicity_of_nonneg hf0 hf
  clear hf hf0
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  have hf0 : f ≠ 0 := fun h => by simp [h] at hlc
  by_cases hroot : ∃ a, f.IsRoot a
  · obtain ⟨a, ha⟩ := hroot
    set k := f.rootMultiplicity a
    set q := f /ₘ (X - C a) ^ k
    have hfq : (X - C a) ^ k * q = f := pow_mul_divByMonic_rootMultiplicity_eq f a
    have hk : 0 < k := (rootMultiplicity_pos hf0).2 ha
    obtain ⟨j, hj⟩ : Even k := hev a
    have hq0 : q ≠ 0 := fun h => hf0 (by rw [← hfq, h, mul_zero])
    have hmon : ((X - C a) ^ k).Monic := (monic_X_sub_C a).pow k
    have hdeg : f.natDegree = k + q.natDegree := by
      rw [← hfq, natDegree_mul hmon.ne_zero hq0, natDegree_pow, natDegree_X_sub_C, mul_one]
    have hlcq : q.leadingCoeff = f.leadingCoeff := by
      rw [← hfq, leadingCoeff_mul, hmon.leadingCoeff, one_mul]
    have hevq : ∀ b, Even (q.rootMultiplicity b) := fun b => by
      have := hev b
      rw [← hfq, rootMultiplicity_mul (by rw [hfq]; exact hf0)] at this
      refine (Nat.even_add.1 this).1 ?_
      by_cases hb : b = a
      · rw [hb, rootMultiplicity_X_sub_C_pow]; exact ⟨j, hj⟩
      · rw [rootMultiplicity_eq_zero (by simp [sub_ne_zero.2 hb])]; exact ⟨0, rfl⟩
    have hpow (i : ℕ) : P ((X - C a) ^ (i + i)) := by
      induction i with
      | zero => simpa using hC 1 zero_le_one
      | succ i ih' =>
        rw [show i + 1 + (i + 1) = i + i + 2 by omega, pow_add]
        exact hmul _ _ ih' (hsq a)
    rw [← hfq, hj]
    exact hmul _ _ (hpow j) (ih q.natDegree (by omega) (hlcq ▸ hlc) hevq rfl)
  push Not at hroot
  by_cases hd0 : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd0, leadingCoeff_C] at hlc
    rw [eq_C_of_natDegree_eq_zero hd0]
    exact hC _ hlc.le
  have hnu : ¬ IsUnit f := fun hu => hd0 (natDegree_eq_zero_of_isUnit hu)
  obtain ⟨p, hp, q, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hf0
  have hp2 : p.natDegree = 2 := by
    have h1 := p.natDegree_le_two_of_irreducible hp
    have h0 : p.natDegree ≠ 0 := fun h =>
      hp.not_isUnit (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hp.ne_zero, h]; rfl))
    have h1' : p.natDegree ≠ 1 := fun h => by
      obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
        (by rw [degree_eq_natDegree hp.ne_zero, h]; rfl)
      exact hroot x (by simp [IsRoot.def, hx.eq_zero])
    omega
  set u := p.leadingCoeff
  have hu : u ≠ 0 := leadingCoeff_ne_zero.2 hp.ne_zero
  have hpm : (p * C u⁻¹).Monic := monic_mul_leadingCoeff_inv hp.ne_zero
  have hpq : p * q = (p * C u⁻¹) * (q * C u) := by
    rw [mul_mul_mul_comm, ← C_mul, inv_mul_cancel₀ hu, C_1, mul_one]
  rw [hpq] at hroot hlc hn ⊢
  have hq' : q * C u ≠ 0 := mul_ne_zero hq0 (C_ne_zero.2 hu)
  refine hmul _ _ (hquad _ hpm (by rw [natDegree_mul_C (inv_ne_zero hu), hp2])
    fun x hx => hroot x ?_) (ih (q * C u).natDegree ?_ ?_ (fun a => ?_) rfl)
  · simp [IsRoot.def, hx.eq_zero]
  · rw [← hn, natDegree_mul hpm.ne_zero hq', natDegree_mul_C (inv_ne_zero hu), hp2]; omega
  · rwa [leadingCoeff_mul, hpm.leadingCoeff, one_mul] at hlc
  · rw [rootMultiplicity_eq_zero fun h => hroot a (by simp [IsRoot.def, h.eq_zero])]
    exact ⟨0, rfl⟩

/-- A nonnegative element of a real closed field has a nonnegative square root. -/
private theorem exists_sq_eq_of_nonneg {a : R} (ha : 0 ≤ a) : ∃ r : R, 0 ≤ r ∧ r ^ 2 = a := by
  obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_nonneg ha two_ne_zero
  exact ⟨|r|, abs_nonneg r, by rw [sq_abs, hr]⟩

/-- **The quadratic case.** A psd quadratic `a x² + b x + c` (with `a, c ≥ 0` and
`b² ≤ 4ac`) is `η² + (1 + x²) ξ²` with `η` linear and `ξ` constant: for
`μ = ((a + c) - √((a - c)² + b²)) / 2 ≥ 0` the quadratic minus `μ (1 + x²)` has vanishing
discriminant (Pfister–Scheiderer, proof of Proposition 1.1(a)). -/
theorem exists_quadratic_eq_sq_add_one_add_X_sq_mul_sq {a b c : R} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : b ^ 2 ≤ 4 * a * c) :
    ∃ η ξ : R[X], C a * X ^ 2 + C b * X + C c = η ^ 2 + (1 + X ^ 2) * ξ ^ 2 := by
  obtain ⟨w, hw0, hw⟩ := exists_sq_eq_of_nonneg (by positivity : 0 ≤ (a - c) ^ 2 + b ^ 2)
  have hu : 0 ≤ (a - c + w) / 2 := by nlinarith [sq_nonneg b]
  have hv : 0 ≤ (c - a + w) / 2 := by nlinarith [sq_nonneg b]
  have hμ : 0 ≤ (a + c - w) / 2 := by nlinarith
  obtain ⟨m, -, hm⟩ := exists_sq_eq_of_nonneg hu
  obtain ⟨n₀, -, hn₀⟩ := exists_sq_eq_of_nonneg hv
  obtain ⟨s, -, hs⟩ := exists_sq_eq_of_nonneg hμ
  have huv : 4 * ((a - c + w) / 2) * ((c - a + w) / 2) = b ^ 2 := by linear_combination hw
  obtain ⟨n, hn1, hn2⟩ : ∃ n : R, 2 * m * n = b ∧ n ^ 2 = (c - a + w) / 2 := by
    by_cases hm0 : m = 0
    · refine ⟨n₀, ?_, hn₀⟩
      rw [hm0, zero_pow two_ne_zero] at hm
      rw [← hm, mul_zero, zero_mul] at huv
      rw [hm0, mul_zero, zero_mul]
      exact (pow_eq_zero_iff two_ne_zero).1 huv.symm |>.symm
    · refine ⟨b / (2 * m), by field_simp, ?_⟩
      have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
      field_simp
      rw [← huv, ← hm]
      ring
  refine ⟨C m * X + C n, C s, ?_⟩
  have e1 : a = m ^ 2 + s ^ 2 := by rw [hm, hs]; ring
  have e3 : c = n ^ 2 + s ^ 2 := by rw [hn2, hs]; ring
  rw [e1, e3, ← hn1]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- **Psd polynomials as `η² + (1 + x²) ξ²`.** Over a real closed field every psd polynomial is
`η² + (1 + x²) ξ²` (Pfister–Scheiderer, Proposition 1.1(a)). -/
theorem exists_eq_sq_add_one_add_X_sq_mul_sq {F : R[X]} (hF : ∀ a, 0 ≤ F.eval a) :
    ∃ η ξ : R[X], F = η ^ 2 + (1 + X ^ 2) * ξ ^ 2 := by
  refine induction_of_nonneg (P := fun F => ∃ η ξ : R[X], F = η ^ 2 + (1 + X ^ 2) * ξ ^ 2)
    (fun c hc => ?_) (fun p q hp hq => ?_) (fun a => ⟨X - C a, 0, by ring⟩)
    (fun p hm hd hroot => ?_) hF
  · obtain ⟨r, -, hr⟩ := exists_sq_eq_of_nonneg hc
    exact ⟨C r, 0, by rw [← hr, map_pow]; ring⟩
  · obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a * c + (1 + X ^ 2) * b * d, a * d - b * c, by ring⟩
  · have hp := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hd.le)
    have h2 : p.coeff 2 = 1 := by rw [← hd]; exact hm
    have hdisc : p.coeff 1 ^ 2 ≤ 4 * p.coeff 2 * p.coeff 0 := by
      by_contra! hlt
      obtain ⟨t, -, ht⟩ := exists_sq_eq_of_nonneg
        (by rw [h2] at hlt; linarith : 0 ≤ p.coeff 1 ^ 2 - 4 * p.coeff 0)
      refine hroot ((-p.coeff 1 + t) / 2) ?_
      have hx := congrArg (eval ((-p.coeff 1 + t) / 2)) hp
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, h2] at hx
      rw [IsRoot.def, hx]
      linear_combination (1 / 4 : R) * ht
    have hc : 0 ≤ p.coeff 0 := by nlinarith [sq_nonneg (p.coeff 1)]
    rw [hp]
    exact exists_quadratic_eq_sq_add_one_add_X_sq_mul_sq (by rw [h2]; exact zero_le_one) hc hdisc

/-- **Psd polynomials as `η² + q ξ²`.** Over a real closed field, for a positive definite
quadratic `q = α x² + β x + γ` (`α > 0`, `β² < 4αγ`), every psd polynomial is `η² + q ξ²`
(Pfister–Scheiderer, Proposition 1.1(a)). The affine substitution `x = r + s u` turns `q` into
`α s² (1 + u²)`. -/
theorem exists_eq_sq_add_mul_sq {q F : R[X]} {α β γ : R}
    (hq : q = C α * X ^ 2 + C β * X + C γ) (hα : 0 < α) (hΔ : β ^ 2 < 4 * α * γ)
    (hF : ∀ a, 0 ≤ F.eval a) : ∃ η ξ : R[X], F = η ^ 2 + q * ξ ^ 2 := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨d, hd0, hd⟩ := exists_sq_eq_of_nonneg (by linarith : 0 ≤ 4 * α * γ - β ^ 2)
  have hdpos : 0 < d := by
    rcases hd0.eq_or_lt with h | h
    · rw [← h] at hd; linarith
    · exact h
  set r := -β / (2 * α)
  set s := d / (2 * α)
  have hs : s ≠ 0 := by positivity
  set σ : R[X] := C r + C s * X
  set σ' : R[X] := C s⁻¹ * (X - C r)
  obtain ⟨κ, -, hκ⟩ := exists_sq_eq_of_nonneg (by positivity : 0 ≤ α * s ^ 2)
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    have : α * s ^ 2 ≠ 0 := by positivity
    exact this (by rw [← hκ]; ring)
  obtain ⟨η, ξ, h⟩ := exists_eq_sq_add_one_add_X_sq_mul_sq (F := F.comp σ)
    (fun a => by rw [eval_comp]; exact hF _)
  refine ⟨η.comp σ', C κ⁻¹ * ξ.comp σ', Polynomial.funext fun x => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, σ'.eval x = y := ⟨_, rfl⟩
  have hxy : σ.eval y = x := by
    simp only [σ, σ', ← hy, eval_add, eval_mul, eval_C, eval_X, eval_sub]
    field_simp
    ring
  have h1 : F.eval x = η.eval y ^ 2 + (1 + y ^ 2) * ξ.eval y ^ 2 := by
    have := congrArg (eval y) h
    simp only [eval_comp, hxy, eval_add, eval_pow, eval_mul, eval_one, eval_X] at this
    exact this
  have h2 : q.eval x = κ ^ 2 * (1 + y ^ 2) := by
    rw [← hxy, hq, hκ]
    simp only [σ, r, s, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    field_simp
    linear_combination -hd
  simp only [eval_add, eval_pow, eval_mul, eval_comp, eval_C, hy]
  rw [h1, h2]
  field_simp

omit [IsRealClosed R] in
/-- A polynomial of degree at most one divides every polynomial vanishing at its roots. -/
private theorem dvd_of_natDegree_le_one {l p : R[X]} (hl : l.natDegree ≤ 1) (hl0 : l ≠ 0)
    (h : ∀ t, l.eval t = 0 → p.eval t = 0) : l ∣ p := by
  have hl' := eq_X_add_C_of_natDegree_le_one hl
  set a := l.coeff 1
  set b := l.coeff 0
  by_cases ha : a = 0
  · rw [ha, C_0, zero_mul, zero_add] at hl'
    have hb : b ≠ 0 := fun hb => hl0 (by rw [hl', hb, C_0])
    rw [hl']
    exact (isUnit_C.2 (Ne.isUnit hb)).dvd
  · have hr : p.IsRoot (-b / a) := h _ (by
      rw [hl']; simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp; ring)
    obtain ⟨k, hk⟩ := dvd_iff_isRoot.2 hr
    refine ⟨C a⁻¹ * k, ?_⟩
    rw [hk, hl']
    have : Infinite R := Infinite.of_injective _ Nat.cast_injective
    refine Polynomial.funext fun x => ?_
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    field_simp
    ring

/-- The case of `exists_quartic_decomposition` in which `p₂ = l²` is a square: then `l ∣ p₃`,
say `p₃ = 2 l g`, and `p₄ - g²` is psd, hence a sum of two squares (Pfister–Scheiderer, 2.2). -/
private theorem exists_quartic_decomposition_of_sq {p₂ p₃ p₄ l : R[X]} (hl : p₂ = l ^ 2)
    (hdeg : p₂.natDegree ≤ 2) (h₄ : ∀ t, 0 ≤ p₄.eval t)
    (hD : ∀ t, p₃.eval t ^ 2 ≤ 4 * p₂.eval t * p₄.eval t) :
    ∃ l₁ l₂ h₁ h₂ ξ : R[X], l₁ ^ 2 + l₂ ^ 2 = p₂ ∧ 2 * (h₁ * l₁ + h₂ * l₂) = p₃ ∧
      ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 = p₄ := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  have hD' (t : R) : p₃.eval t ^ 2 ≤ 4 * l.eval t ^ 2 * p₄.eval t := by
    simpa [hl] using hD t
  -- `p₃ = 2 l g` and `p₄ - g²` is psd
  obtain ⟨g, hg, hpsd⟩ : ∃ g : R[X], p₃ = 2 * l * g ∧ ∀ t, 0 ≤ (p₄ - g ^ 2).eval t := by
    by_cases hl0 : l = 0
    · refine ⟨0, Polynomial.funext fun t => ?_, fun t => by simpa using h₄ t⟩
      have := hD' t
      rw [hl0, eval_zero] at this
      simpa using pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    have hl1 : l.natDegree ≤ 1 := by
      rw [hl, natDegree_pow] at hdeg; omega
    obtain ⟨k, hk⟩ := dvd_of_natDegree_le_one (p := p₃) hl1 hl0 fun t ht => by
      have := hD' t
      rw [ht] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    have h2 : (2 : R[X]) * C (1 / 2) = 1 := by rw [← map_ofNat C 2, ← C_mul]; norm_num
    refine ⟨C (1 / 2) * k, by rw [hk]; linear_combination (-(l * k)) * h2, fun t => ?_⟩
    have key (x : R) (hx : l.eval x ≠ 0) : 0 ≤ (p₄ - (C (1 / 2) * k) ^ 2).eval x := by
      have := hD' x
      rw [hk, eval_mul] at this
      simp only [eval_sub, eval_pow, eval_mul, eval_C]
      have hpos : 0 < l.eval x ^ 2 := by positivity
      nlinarith
    by_cases ht : l.eval t = 0
    · refine Polynomial.eval_nonneg_of_forall_gt fun x hx => key x fun hx0 => hl0 ?_
      have hl' := eq_X_add_C_of_natDegree_le_one hl1
      have e1 := ht
      have e2 := hx0
      rw [hl'] at e1 e2
      simp only [eval_add, eval_mul, eval_C, eval_X] at e1 e2
      have ha : l.coeff 1 = 0 := by
        have : l.coeff 1 * (x - t) = 0 := by linear_combination e2 - e1
        exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hx.ne')
      rw [hl', ha]
      rw [ha] at e1
      simp only [zero_mul, zero_add] at e1
      rw [e1]; simp
    · exact key t ht
  obtain ⟨u, v, huv⟩ := ((tfae_nonneg (p₄ - g ^ 2)).out 1 3).1 hpsd
  exact ⟨l, 0, g, u, v, by rw [hl]; ring, by rw [hg]; ring, by linear_combination -huv⟩

/-- The case of `exists_quartic_decomposition` in which `p₂ = a x² + b x + c` is positive
definite (`a > 0`, `b² < 4ac`). Write `4 p₂ p₄ - p₃² = η² + p₂ ξ²` and `p₂ = l₁² + l₂²` with
`l₂` a nonzero constant. The prime `p₂` divides `(η l₂ - p₃ l₁)(η l₂ + p₃ l₁)`; after changing
the sign of `η`, it divides `η l₂ - p₃ l₁ = p₂ A`, and then `η l₁ + p₃ l₂ = p₂ B`; take
`h₁ = -A/2`, `h₂ = B/2` (Pfister–Scheiderer, 2.3). -/
private theorem exists_quartic_decomposition_of_pos {p₂ p₃ p₄ : R[X]} {a b c : R}
    (hq : p₂ = C a * X ^ 2 + C b * X + C c) (ha : 0 < a) (hlt : b ^ 2 < 4 * a * c)
    (hD : ∀ t, p₃.eval t ^ 2 ≤ 4 * p₂.eval t * p₄.eval t) :
    ∃ l₁ l₂ h₁ h₂ ξ : R[X], l₁ ^ 2 + l₂ ^ 2 = p₂ ∧ 2 * (h₁ * l₁ + h₂ * l₂) = p₃ ∧
      ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 = p₄ := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  have hev (x : R) : p₂.eval x = a * x ^ 2 + b * x + c := by
    rw [hq]; simp
  have hpos (x : R) : 0 < p₂.eval x := by
    rw [hev]; nlinarith [sq_nonneg (2 * a * x + b)]
  obtain ⟨η, ξ, hη⟩ := exists_eq_sq_add_mul_sq hq ha hlt (F := C 4 * p₂ * p₄ - p₃ ^ 2)
    fun t => by
      simp only [eval_sub, eval_mul, eval_C, eval_pow]
      linarith [hD t]
  obtain ⟨m, -, hm⟩ := exists_sq_eq_of_nonneg ha.le
  have hm0 : m ≠ 0 := by rintro rfl; rw [← hm] at ha; simp at ha
  obtain ⟨k, -, hk⟩ := exists_sq_eq_of_nonneg (by
    have : 0 < 4 * a * c - b ^ 2 := by linarith
    positivity : 0 ≤ (4 * a * c - b ^ 2) / (4 * a))
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : 0 < (4 * a * c - b ^ 2) / (4 * a) := div_pos (by linarith) (by positivity)
    rw [← hk] at this; simp at this
  set l₁ : R[X] := C m * X + C (b / (2 * m))
  set l₂ : R[X] := C k
  have hl : l₁ ^ 2 + l₂ ^ 2 = p₂ := Polynomial.funext fun x => by
    simp only [l₁, l₂, hev, eval_add, eval_pow, eval_mul, eval_C, eval_X]
    rw [hk, ← hm]
    field_simp
    ring
  have hprime : Prime p₂ := by
    refine (irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => (hpos x).ne' hx).prime
    rw [hq, natDegree_quadratic ha.ne']
    decide
  have hdvd : p₂ ∣ (η * l₂ - p₃ * l₁) * (η * l₂ + p₃ * l₁) :=
    ⟨l₂ ^ 2 * (C 4 * p₄ - ξ ^ 2) - p₃ ^ 2, by linear_combination (-l₂ ^ 2) * hη - p₃ ^ 2 * hl⟩
  obtain ⟨η₀, hη₀, hdiv⟩ : ∃ η₀ : R[X], η₀ ^ 2 = η ^ 2 ∧ p₂ ∣ η₀ * l₂ - p₃ * l₁ := by
    rcases hprime.dvd_or_dvd hdvd with h | h
    · exact ⟨η, rfl, h⟩
    · refine ⟨-η, by ring, ?_⟩
      rw [show -η * l₂ - p₃ * l₁ = -(η * l₂ + p₃ * l₁) by ring]
      exact dvd_neg.2 h
  obtain ⟨A, hA⟩ := hdiv
  refine ⟨l₁, l₂, C (-1 / 2) * A, C (1 / 2) * (C k⁻¹ * (l₁ * A + p₃)), C (1 / 2) * ξ, hl,
    Polynomial.funext fun x => ?_, Polynomial.funext fun x => ?_⟩
  · simp only [l₂, eval_mul, eval_add, eval_C, eval_ofNat]
    field_simp
    ring
  · have eA := congrArg (eval x) hA
    have el := congrArg (eval x) hl
    have eη := congrArg (eval x) hη
    have eη₀ := congrArg (eval x) hη₀
    simp only [l₂, eval_mul, eval_add, eval_sub, eval_pow, eval_C] at eA el eη eη₀ ⊢
    have hP := (hpos x).ne'
    set P := p₂.eval x
    have eB : P * (k⁻¹ * (l₁.eval x * A.eval x + p₃.eval x)) =
        l₁.eval x * η₀.eval x + p₃.eval x * k := by
      field_simp
      linear_combination (-l₁.eval x) * eA - p₃.eval x * el
    have key : P ^ 2 * ((A.eval x) ^ 2 + (k⁻¹ * (l₁.eval x * A.eval x + p₃.eval x)) ^ 2 +
        ξ.eval x ^ 2 - 4 * p₄.eval x) = 0 := by
      linear_combination (-(P * A.eval x + (η₀.eval x * k - p₃.eval x * l₁.eval x))) * eA +
        (P * (k⁻¹ * (l₁.eval x * A.eval x + p₃.eval x)) + (l₁.eval x * η₀.eval x +
          p₃.eval x * k)) * eB + (η₀.eval x ^ 2 + p₃.eval x ^ 2) * el + P * eη₀ - P * eη
    have key' := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 hP)
    linear_combination key' / 4

/-- **The univariate core of Pfister's argument.** Over a real closed field, let `p₂, p₃, p₄`
be polynomials with `deg p₂ ≤ 2`, `p₂ ≥ 0`, `p₄ ≥ 0` and `p₃² ≤ 4 p₂ p₄` pointwise. Then there
are polynomials with `l₁² + l₂² = p₂`, `2 (h₁ l₁ + h₂ l₂) = p₃` and `ξ² + h₁² + h₂² = p₄`, so
that `p₂ z² + p₃ z + p₄ = ξ² + (h₁ + l₁ z)² + (h₂ + l₂ z)²` (Pfister–Scheiderer, 2.2–2.3,
pp. 6–7). -/
theorem exists_quartic_decomposition {p₂ p₃ p₄ : R[X]} (hdeg : p₂.natDegree ≤ 2)
    (h₂ : ∀ t, 0 ≤ p₂.eval t) (h₄ : ∀ t, 0 ≤ p₄.eval t)
    (hD : ∀ t, p₃.eval t ^ 2 ≤ 4 * p₂.eval t * p₄.eval t) :
    ∃ l₁ l₂ h₁ h₂ ξ : R[X], l₁ ^ 2 + l₂ ^ 2 = p₂ ∧ 2 * (h₁ * l₁ + h₂ * l₂) = p₃ ∧
      ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 = p₄ := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  have hq := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hdeg)
  set a := p₂.coeff 2
  set b := p₂.coeff 1
  set c := p₂.coeff 0
  have hev (x : R) : p₂.eval x = a * (x * x) + b * x + c := by
    have := congrArg (eval x) hq
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at this
    rw [this]; ring
  have hdisc : b ^ 2 ≤ 4 * a * c := by
    have := discrim_le_zero fun x => (hev x) ▸ h₂ x
    rw [discrim] at this; linarith
  have hc : 0 ≤ c := by simpa [hev] using h₂ 0
  -- either `p₂` is a square, or `a > 0` and `b² < 4ac`
  by_cases hpd : 0 < a ∧ b ^ 2 < 4 * a * c
  swap
  · obtain ⟨l, hl⟩ : ∃ l, p₂ = l ^ 2 := by
      have hbac : b ^ 2 = 4 * a * c := by
        by_contra hne
        refine hpd ⟨?_, lt_of_le_of_ne hdisc hne⟩
        by_contra! ha
        have := lt_of_le_of_ne hdisc hne
        nlinarith [sq_nonneg b, mul_nonneg (neg_nonneg.2 ha) hc]
      rcases lt_trichotomy a 0 with ha | ha | ha
      · have hc0 : c = 0 := by nlinarith [sq_nonneg b]
        have := h₂ 1
        rw [hev, hc0, show b = 0 by nlinarith] at this
        linarith
      · have hb : b = 0 := by rw [ha] at hbac; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        obtain ⟨m, -, hm⟩ := exists_sq_eq_of_nonneg hc
        exact ⟨C m, Polynomial.funext fun x => by simp [hev, ha, hb, hm]⟩
      · obtain ⟨m, -, hm⟩ := exists_sq_eq_of_nonneg ha.le
        have hm0 : m ≠ 0 := by rintro rfl; rw [← hm] at ha; simp at ha
        refine ⟨C m * X + C (b / (2 * m)), Polynomial.funext fun x => ?_⟩
        simp only [hev, eval_pow, eval_add, eval_mul, eval_C, eval_X]
        rw [← hm] at hbac ⊢
        field_simp
        linear_combination -hbac
    exact exists_quartic_decomposition_of_sq hl hdeg h₄ hD
  obtain ⟨ha, hlt⟩ := hpd
  exact exists_quartic_decomposition_of_pos hq ha hlt hD

end Polynomial

end POLY
