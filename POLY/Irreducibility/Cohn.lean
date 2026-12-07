/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Data.Nat.Prime.Int

/-!
# Cohn's irreducibility criterion

Let `b ≥ 2` and let `p` be a prime with base-`b` expansion `p = ∑ aᵢ bⁱ`. Then the
**digit polynomial** `∑ aᵢ xⁱ` is irreducible in `ℤ[x]` (synopsis item 5.7). For `b = 10` this
is Cohn's theorem; the general base is due to Brillhart, Filaseta and Odlyzko. For `p < b` the
digit polynomial is the constant `p`, which is irreducible in `ℤ[x]`.

The proof follows Pólya–Szegő, Problem 127. Every complex root `α` of a nonzero `f ∈ ℤ[x]` with
coefficients in `[0, b - 1]` satisfies `Re α < b - 1/2`
(`POLY.Polynomial.re_lt_of_aeval_eq_zero`); for `b ≥ 3` this follows from the two top terms of
`f(α)`, and for `b = 2` the three top terms are needed near the boundary. Hence `α` is closer to
`b - 1` than to `b`, and a factor `g` of positive degree satisfies `0 < |g(b - 1)| < |g(b)|`. In a
factorization `f = g h` one of `g(b), h(b)` is `±1` since `f(b) = p`, and that factor is a unit.

The digit polynomial is Mathlib's `Nat.ofDigits` evaluated at the variable `X`, applied to the
little-endian digit list `Nat.digits b n`.

## Main definitions

* `POLY.Polynomial.digitPolynomial b n`: the polynomial `∑ aᵢ xⁱ ∈ ℤ[x]` whose coefficients are
  the base-`b` digits `aᵢ` of `n`.

## Main results

* `POLY.Polynomial.eval_digitPolynomial`: the digit polynomial takes the value `n` at `b`
  (proved).
* `POLY.Polynomial.re_lt_of_aeval_eq_zero`: the root location `Re α < b - 1/2`.
* `POLY.Polynomial.isUnit_of_mul_eq_of_isUnit_eval`: Pólya–Szegő's Problem 127 for
  polynomials with coefficients in `[0, b - 1]`.
* `POLY.Polynomial.irreducible_digitPolynomial`: the theorem of Cohn and
  Brillhart–Filaseta–Odlyzko.

## References

* G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, Springer (1976), Part VIII,
  Problem 128, p. 133, deduced from Problem 127 (the case `b = 10`).
* P. Borwein, *Computational Excursions in Analysis and Number Theory*, Springer (2002),
  Chapter 8, Exercise E4, p. 63 (the case `b = 2`, citing Brillhart, Filaseta and Odlyzko for
  the general base).
-/

public section

open Polynomial Finset

namespace POLY

namespace Polynomial

/-- The **digit polynomial** of `n` in base `b`: the polynomial `∑ aᵢ xⁱ ∈ ℤ[x]` whose
coefficient of `xⁱ` is the `i`-th base-`b` digit `aᵢ` of `n` (counted from the units digit),
so that `n = ∑ aᵢ bⁱ`. It is zero for `n = 0`. -/
noncomputable def digitPolynomial (b n : ℕ) : ℤ[X] :=
  Nat.ofDigits X (Nat.digits b n)

/-- The digit polynomial of `n` in base `b` is `Nat.ofDigits X (Nat.digits b n)`. -/
theorem digitPolynomial_def (b n : ℕ) :
    digitPolynomial b n = Nat.ofDigits X (Nat.digits b n) :=
  (rfl)

/-- The digit polynomial of `0` is zero. -/
@[simp]
theorem digitPolynomial_zero (b : ℕ) : digitPolynomial b 0 = 0 := by
  simp [digitPolynomial, Nat.ofDigits]

/-- Evaluating `Nat.ofDigits X L` at an integer `b` gives `Nat.ofDigits b L`. -/
theorem eval_ofDigits_X (b : ℤ) (L : List ℕ) :
    (Nat.ofDigits (X : ℤ[X]) L).eval b = Nat.ofDigits b L := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih => simp [Nat.ofDigits, ih]

/-- The digit polynomial of `n` in base `b` takes the value `n` at `b`. -/
@[simp]
theorem eval_digitPolynomial (b n : ℕ) : (digitPolynomial b n).eval (b : ℤ) = n := by
  rw [digitPolynomial, eval_ofDigits_X, ← Nat.coe_ofDigits, Nat.ofDigits_digits]

/-- If every entry of `L` is at most `M`, then every coefficient of `Nat.ofDigits X L ∈ ℤ[x]`
lies in `[0, M]`. -/
theorem coeff_ofDigits_X_mem_Icc {M : ℕ} (L : List ℕ) (hL : ∀ d ∈ L, d ≤ M) (i : ℕ) :
    (Nat.ofDigits (X : ℤ[X]) L).coeff i ∈ Set.Icc (0 : ℤ) M := by
  induction L generalizing i with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    have hd : d ≤ M := hL d (by simp)
    have ih' := ih (fun e he ↦ hL e (by simp [he]))
    rw [Nat.ofDigits]
    rcases i with _ | i
    · simp
      omega
    · simpa [coeff_natCast_ite] using ih' i

/-- If the integers `cᵢ` satisfy `|cᵢ| ≤ H` and `‖z‖ ≥ 1`, then
`‖∑_{i<k} cᵢ zⁱ‖ (‖z‖ - 1) ≤ H (‖z‖ᵏ - 1)`. -/
theorem norm_sum_range_mul_le {c : ℕ → ℤ} {H : ℝ} (hc : ∀ i, |(c i : ℝ)| ≤ H) {z : ℂ}
    (hz : 1 ≤ ‖z‖) (k : ℕ) :
    ‖∑ i ∈ range k, (c i : ℂ) * z ^ i‖ * (‖z‖ - 1) ≤ H * (‖z‖ ^ k - 1) := by
  have h1 : ‖∑ i ∈ range k, (c i : ℂ) * z ^ i‖ ≤ ∑ i ∈ range k, H * ‖z‖ ^ i := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (hc i) (by positivity)
  calc _ ≤ (∑ i ∈ range k, H * ‖z‖ ^ i) * (‖z‖ - 1) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = H * (‖z‖ ^ k - 1) := by rw [← mul_sum, mul_assoc, geom_sum_mul]


/-- For integers `a ≥ 0`, `c ≥ 1` and `Re z ≥ 0`, one has `Re z ≤ ‖a + c z‖`. -/
theorem re_le_norm_add_mul {a c : ℤ} (ha : 0 ≤ a) (hc : 1 ≤ c) {z : ℂ} (hz : 0 ≤ z.re) :
    z.re ≤ ‖(a : ℂ) + c * z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, zero_mul,
    sub_zero]
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have : (0 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith

/-- For integers `a, c ≥ 0`, `e ≥ 1` and `z` with `Re z ≥ 0` and `(Im z)² ≤ (Re z)²`, one has
`‖z‖² ≤ ‖a + c z + e z²‖`. -/
theorem sq_norm_le_norm_add_mul_add_mul {a c e : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 1 ≤ e)
    {z : ℂ} (hz : 0 ≤ z.re) (hzi : z.im ^ 2 ≤ z.re ^ 2) :
    ‖z‖ ^ 2 ≤ ‖(a : ℂ) + c * z + e * z ^ 2‖ := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  have hpos : 0 < ‖z‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have key : ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ ((a + c * z + e * z ^ 2) * (starRingEnd ℂ z) ^ 2).re := by
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hn]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, pow_two, Complex.conj_re, Complex.conj_im]
    have : (1 : ℝ) ≤ e := by exact_mod_cast he
    have : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have : (0 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith [mul_nonneg (mul_nonneg ‹(0 : ℝ) ≤ c› hz)
        (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)),
      mul_nonneg ‹(0 : ℝ) ≤ a› (sub_nonneg.2 hzi)]
  refine key.trans ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, norm_pow, Complex.norm_conj]

/-- The estimate with the two top terms: if `∑_{i ≤ k+1} cᵢ zⁱ = 0` with `|cᵢ| ≤ H`, `c_k ≥ 0`,
`c_{k+1} ≥ 1`, `Re z ≥ 0` and `‖z‖ ≥ 1`, then `‖z‖ᵏ Re z (‖z‖ - 1) ≤ H (‖z‖ᵏ - 1)`. -/
theorem pow_mul_re_mul_le_of_sum_eq_zero {c : ℕ → ℤ} {H : ℝ} (hc : ∀ i, |(c i : ℝ)| ≤ H)
    {k : ℕ} (hk : 0 ≤ c k) (hk' : 1 ≤ c (k + 1)) {z : ℂ} (hz : 0 ≤ z.re) (hz1 : 1 ≤ ‖z‖)
    (h : ∑ i ∈ range (k + 2), (c i : ℂ) * z ^ i = 0) :
    ‖z‖ ^ k * z.re * (‖z‖ - 1) ≤ H * (‖z‖ ^ k - 1) := by
  rw [sum_range_succ, sum_range_succ] at h
  have hT : ∑ i ∈ range k, (c i : ℂ) * z ^ i = -(z ^ k * ((c k : ℂ) + c (k + 1) * z)) := by
    linear_combination h
  have h1 := norm_sum_range_mul_le hc hz1 k
  rw [hT, norm_neg, norm_mul, norm_pow] at h1
  refine le_trans ?_ h1
  gcongr
  exact re_le_norm_add_mul hk hk' hz

/-- The estimate with the three top terms: if `∑_{i ≤ k+2} cᵢ zⁱ = 0` with `|cᵢ| ≤ 1`,
`c_k, c_{k+1} ≥ 0`, `c_{k+2} ≥ 1`, `Re z ≥ 0`, `(Im z)² ≤ (Re z)²` and `‖z‖ ≥ 1`, then
`‖z‖ᵏ ‖z‖² (‖z‖ - 1) ≤ ‖z‖ᵏ - 1`. -/
theorem pow_mul_sq_mul_le_of_sum_eq_zero {c : ℕ → ℤ} (hc : ∀ i, |(c i : ℝ)| ≤ 1) {k : ℕ}
    (hk : 0 ≤ c k) (hk' : 0 ≤ c (k + 1)) (hk'' : 1 ≤ c (k + 2)) {z : ℂ} (hz : 0 ≤ z.re)
    (hzi : z.im ^ 2 ≤ z.re ^ 2) (hz1 : 1 ≤ ‖z‖)
    (h : ∑ i ∈ range (k + 3), (c i : ℂ) * z ^ i = 0) :
    ‖z‖ ^ k * ‖z‖ ^ 2 * (‖z‖ - 1) ≤ ‖z‖ ^ k - 1 := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ] at h
  have hT : ∑ i ∈ range k, (c i : ℂ) * z ^ i =
      -(z ^ k * ((c k : ℂ) + c (k + 1) * z + c (k + 2) * z ^ 2)) := by
    linear_combination h
  have h1 := norm_sum_range_mul_le hc hz1 k
  rw [hT, norm_neg, norm_mul, norm_pow, one_mul] at h1
  refine le_trans ?_ h1
  gcongr
  exact sq_norm_le_norm_add_mul_add_mul hk hk' hk'' hz hzi

/-- **Root location for digit-type polynomials**: let `b ≥ 2` and let `f ∈ ℤ[x]` be nonzero with
all coefficients in `[0, b - 1]`. Then every complex root `z` of `f` satisfies
`Re z < b - 1/2`. For `b ≥ 3` this follows from the two top terms of `f(z)`; for `b = 2` and
`‖z‖ < 2` the three top terms are needed. -/
theorem re_lt_of_aeval_eq_zero {f : ℤ[X]} {b : ℕ} (hb : 2 ≤ b) (hf : f ≠ 0)
    (hc : ∀ i, f.coeff i ∈ Set.Icc (0 : ℤ) (b - 1)) {z : ℂ} (hz : aeval z f = 0) :
    z.re < b - 1 / 2 := by
  by_contra! hx
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hxr : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hH (i : ℕ) : |(f.coeff i : ℝ)| ≤ (b : ℝ) - 1 := by
    have h := hc i
    have : (0 : ℝ) ≤ f.coeff i := by exact_mod_cast h.1
    rw [abs_of_nonneg this]
    exact_mod_cast h.2
  have hlead : 1 ≤ f.coeff f.natDegree := by
    have h2 : f.coeff f.natDegree ≠ 0 := by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hf
    have h1 := (hc f.natDegree).1
    omega
  rw [aeval_eq_sum_range] at hz
  simp only [zsmul_eq_mul] at hz
  obtain ⟨k, hk⟩ : ∃ k, f.natDegree = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    rw [h0, sum_range_one, pow_zero, mul_one, Int.cast_eq_zero, ← h0, coeff_natDegree,
      leadingCoeff_eq_zero] at hz
    exact hf hz
  rw [hk] at hz hlead
  have hr1 : 1 ≤ ‖z‖ := by linarith
  have main1 := pow_mul_re_mul_le_of_sum_eq_zero hH (hc k).1 hlead (by linarith) hr1 hz
  have hR : 1 ≤ ‖z‖ ^ k := one_le_pow₀ hr1
  rcases (by omega : 3 ≤ b ∨ b = 2) with hb3 | rfl
  · have hb3' : (3 : ℝ) ≤ b := by exact_mod_cast hb3
    have h2 : (b : ℝ) - 1 < z.re * (‖z‖ - 1) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < ‖z‖ ^ k)]
  norm_num at hx main1 hH
  rcases k with _ | k
  · norm_num at main1
    nlinarith
  rcases le_or_gt 2 ‖z‖ with hr2 | hr2
  · have h2 : (1 : ℝ) < z.re * (‖z‖ - 1) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < ‖z‖ ^ (k + 1))]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h4 := pow_mul_sq_mul_le_of_sum_eq_zero hH (hc k).1 (hc (k + 1)).1 hlead (by linarith)
    (by nlinarith) hr1 hz
  have hRk : 1 ≤ ‖z‖ ^ k := one_le_pow₀ hr1
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ ‖z‖ ^ 2 * (‖z‖ - 1))
    (by linarith : (0 : ℝ) ≤ ‖z‖ ^ k)]

/-- If `g ∈ ℂ[x]` has positive degree, `g(a) ≠ 0`, and every root `α` of `g` is closer to `a`
than to `c`, then `‖g(a)‖ < ‖g(c)‖`. -/
theorem norm_eval_lt_of_forall_norm_lt {g : ℂ[X]} (hg : 0 < g.natDegree) {a c : ℂ}
    (ha : g.eval a ≠ 0) (h : ∀ α ∈ g.roots, ‖a - α‖ < ‖c - α‖) :
    ‖g.eval a‖ < ‖g.eval c‖ := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hroots : Multiset.card g.roots = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have he (x : ℂ) : ‖g.eval x‖ = ‖g.leadingCoeff‖ * (g.roots.map fun α ↦ ‖x - α‖).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hroots]
    rw [eval_mul, eval_C, eval_multiset_prod, norm_mul, Multiset.norm_prod, Multiset.map_map,
      Multiset.map_map]
    simp [Function.comp_def]
  rw [he, he]
  refine mul_lt_mul_of_pos_left (Multiset.prod_map_lt_prod_map ?_ _ _ (fun α hα ↦ ?_) h)
    (by simpa using hg0)
  · rw [← Multiset.card_pos, hroots]; exact hg
  · rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    exact ha (mem_roots hg0 |>.1 hα)


/-- A complex number `α` with `Re α < s - 1/2` is closer to `s - 1` than to `s`. -/
theorem norm_sub_one_sub_lt {s : ℝ} {α : ℂ} (h : α.re < s - 1 / 2) :
    ‖((s - 1 : ℝ) : ℂ) - α‖ < ‖(s : ℂ) - α‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  nlinarith

/-- A nonzero integer polynomial with nonnegative coefficients is positive at every integer
`m ≥ 1`. -/
theorem eval_pos_of_coeff_nonneg {f : ℤ[X]} (hf : f ≠ 0) (hc : ∀ i, 0 ≤ f.coeff i) {m : ℤ}
    (hm : 1 ≤ m) : 0 < f.eval m := by
  rw [eval_eq_sum_range]
  have hlead : 0 < f.coeff f.natDegree := by
    rw [coeff_natDegree]
    exact lt_of_le_of_ne (coeff_natDegree (p := f) ▸ hc _) (leadingCoeff_ne_zero.2 hf).symm
  refine lt_of_lt_of_le (by positivity) (single_le_sum (f := fun i ↦ f.coeff i * m ^ i)
    (fun i _ ↦ mul_nonneg (hc i) (by positivity)) (self_mem_range_succ f.natDegree))

/-- **Pólya–Szegő, Part VIII, Problem 127, for digit-type polynomials**: let `b ≥ 2` and let
`f = g h` in `ℤ[x]`, where `f ≠ 0` has all coefficients in `[0, b - 1]`. If `g(b) = ±1`, then `g`
is a unit. Otherwise `g` has positive degree, its roots satisfy `Re α < b - 1/2`, and so
`0 < |g(b - 1)| < |g(b)| = 1`, which is impossible for an integer. -/
theorem isUnit_of_mul_eq_of_isUnit_eval {f g h : ℤ[X]} {b : ℕ} (hb : 2 ≤ b) (hf : f ≠ 0)
    (hc : ∀ i, f.coeff i ∈ Set.Icc (0 : ℤ) (b - 1)) (hgh : f = g * h)
    (hg : IsUnit (g.eval (b : ℤ))) : IsUnit g := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
  · rw [eq_C_of_natDegree_eq_zero h0] at hg ⊢
    rw [eval_C] at hg
    exact isUnit_C.2 hg
  set G := g.map (Int.castRingHom ℂ) with hG
  have hGdeg : G.natDegree = g.natDegree := natDegree_map_eq_of_injective
    (RingHom.injective_int (Int.castRingHom ℂ)) g
  have hb1 : (1 : ℤ) ≤ (b : ℤ) - 1 := by omega
  have hfpos := eval_pos_of_coeff_nonneg hf (fun i ↦ (hc i).1) hb1
  have hgne : g.eval ((b : ℤ) - 1) ≠ 0 := by
    intro h0
    rw [hgh, eval_mul, h0, zero_mul] at hfpos
    exact lt_irrefl _ hfpos
  have hcast (x : ℤ) : G.eval (x : ℂ) = ((g.eval x : ℤ) : ℂ) := by
    rw [hG, eval_intCast_map, eq_intCast, Int.cast_id]
  have key := norm_eval_lt_of_forall_norm_lt (g := G) (hGdeg ▸ h0)
    (a := (((b : ℤ) - 1 : ℤ) : ℂ)) (c := ((b : ℤ) : ℂ)) (by rw [hcast]; exact_mod_cast hgne)
    (fun α hα ↦ by
      have hroot : aeval α f = 0 := by
        rw [hgh, map_mul, aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, ← hG, (mem_roots (by
          rintro h0'; rw [h0', natDegree_zero] at hGdeg; omega)).1 hα, zero_mul]
      have := norm_sub_one_sub_lt (s := b) (re_lt_of_aeval_eq_zero hb hf hc hroot)
      push_cast at this ⊢
      exact this)
  rw [hcast, hcast, Complex.norm_intCast, Complex.norm_intCast] at key
  rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_lt] at key
  rw [Int.isUnit_iff_abs_eq] at hg
  have := Int.one_le_abs hgne
  omega
/-- **Cohn's criterion** (Brillhart–Filaseta–Odlyzko for a general base): if `b ≥ 2` and `p` is
a prime, then the polynomial `∑ aᵢ xⁱ` formed from the base-`b` digits of `p = ∑ aᵢ bⁱ` is
irreducible in `ℤ[x]`. (For `p < b` it is the constant `p`.) Pólya–Szegő, Part VIII,
Problem 128, p. 133 (`b = 10`); Borwein, Chapter 8, Exercise E4, p. 63. -/
theorem irreducible_digitPolynomial {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) :
    Irreducible (digitPolynomial b p) := by
  have hc (i : ℕ) : (digitPolynomial b p).coeff i ∈ Set.Icc (0 : ℤ) (b - 1) := by
    have := coeff_ofDigits_X_mem_Icc (M := b - 1) (Nat.digits b p)
      (fun d hd ↦ Nat.le_sub_one_of_lt (Nat.digits_lt_base hb hd)) i
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hf0 : digitPolynomial b p ≠ 0 := fun h ↦ by
    have := eval_digitPolynomial b p
    rw [h, eval_zero] at this
    exact hp.ne_zero (by exact_mod_cast this.symm)
  refine ⟨fun hu ↦ hpZ.not_isUnit ?_, fun g h hgh ↦ ?_⟩
  · simpa using hu.map (evalRingHom (b : ℤ))
  have he := congrArg (eval (b : ℤ)) hgh
  rw [eval_digitPolynomial, eval_mul] at he
  rcases hpZ.irreducible.isUnit_or_isUnit he with hg | hh
  · exact Or.inl (isUnit_of_mul_eq_of_isUnit_eval hb hf0 hc hgh hg)
  · exact Or.inr (isUnit_of_mul_eq_of_isUnit_eval hb hf0 hc (hgh.trans (mul_comm g h)) hh)

end Polynomial

end POLY
