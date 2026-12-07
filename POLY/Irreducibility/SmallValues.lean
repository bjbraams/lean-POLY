/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring.RingNF
import POLY.Irreducibility.Coleman

/-!
# Irreducibility of polynomials with small values

This file states three irreducibility theorems for integer polynomials that take small values
at many integers (synopsis item 5.6):

* (Pólya) if `f ∈ ℤ[x]` has degree `n ≥ 1` and `0 < |f(b)| < m! / 2ᵐ` at `n` distinct integers
  `b`, where `m = ⌈n/2⌉`, then `f` is irreducible over `ℚ`;
* (Schur) for a nonempty finite set `{a₁, …, aₙ}` of integers, `∏ (x - aᵢ) - 1` is irreducible
  over `ℚ`, and `∏ (x - aᵢ) + 1` is irreducible over `ℚ` except when the set is `{c, c + 2}` or
  four consecutive integers, in which cases it is the square of an integer polynomial;
* (Schur) the truncated exponential series `∑_{k ≤ n} xᵏ / k!` is irreducible over `ℚ` for
  `n ≥ 1`.

In Pólya's theorem the conclusion is irreducibility over `ℚ`, not in `ℤ[x]`:
`2 ((x - 1) ⋯ (x - 10) + 1)` satisfies the hypotheses. The value `⌈n/2⌉` is written
`(n + 1) / 2` in natural-number division.

Pólya's theorem rests on the bound `POLY.Polynomial.factorial_div_two_pow_le`: a nonzero
`g ∈ ℤ[x]` of degree `d` takes at some of `d + 1` given integers a value of absolute value at least
`d! / 2^d`, by the expression of its leading coefficient through Lagrange interpolation
(Mathlib's `Lagrange.leadingCoeff_eq_sum`). In Schur's theorems the two factors `g, h` of a
factorization take values `±1` on the set, which forces `g = -h` (sign `-1`) or `g = h`
(sign `+1`); in the second case the values of `g ± 1` lead to the exceptional sets. Schur's
theorem on the truncated exponential series is `POLY.Polynomial.irreducible_expTrunc`, proved by
Coleman's `p`-adic Newton polygon argument in `POLY.Irreducibility.Coleman`.

## Main definitions

* `POLY.Polynomial.IsSchurExceptional`: the two exceptional shapes `{c, c + 2}` and
  `{c, c + 1, c + 2, c + 3}` of Schur's theorem.

## Main results

* `POLY.Polynomial.irreducible_of_card_abs_eval_lt`: Pólya's theorem.
* `POLY.Polynomial.irreducible_prod_X_sub_C_sub_one`: Schur's theorem for the sign `-1`.
* `POLY.Polynomial.irreducible_prod_X_sub_C_add_one_iff`: Schur's theorem for the sign `+1`.
* `POLY.Polynomial.IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq`: in the exceptional
  cases `∏ (x - aᵢ) + 1` is a square (proved).
* `POLY.Polynomial.irreducible_sum_X_pow_div_factorial`: Schur's theorem on the truncated
  exponential series.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.2.8, p. 58 (Pólya), the Example on
  p. 59, and Example 2.1.6, p. 51 (the truncated exponential series).
* G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, Springer (1976), Part VIII,
  Problem 118, p. 132 (solution p. 325), and Problems 121 and 122, p. 133 (solutions p. 326).
* M. Mignotte, D. Ştefănescu, *Polynomials: An Algorithmic Approach*, Springer (1999),
  Propositions 1.8.6, p. 62, and 1.8.7, p. 63.
-/

public section

open Polynomial Finset

namespace POLY

namespace Polynomial

/-- A finite set of positive integers has product at least the factorial of its size. -/
theorem factorial_card_le_prod {S : Finset ℤ} (hS : ∀ x ∈ S, 1 ≤ x) :
    ((S.card).factorial : ℤ) ≤ ∏ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have ha : a ∉ S := fun h ↦ lt_irrefl a (hlt a h)
    have hS' : ∀ x ∈ S, 1 ≤ x := fun x hx ↦ hS x (mem_insert_of_mem hx)
    have hsub : S ⊆ Ico 1 a := fun x hx ↦ mem_Ico.mpr ⟨hS' x hx, hlt x hx⟩
    have hcard : (S.card : ℤ) ≤ a - 1 := by
      have := card_le_card hsub
      have ha1 := hS a (mem_insert_self a S)
      rw [Int.card_Ico] at this
      omega
    rw [card_insert_of_notMem ha, prod_insert ha, Nat.factorial_succ, Nat.cast_mul]
    have h0 : (0 : ℤ) ≤ ((S.card).factorial : ℤ) := by positivity
    push_cast
    nlinarith [ih hS']

/-- `|∏_{j ∈ T} (i - j)| ≥ r! s!` for `i ∉ T`, with `r` and `s` the numbers of elements of `T`
below and above `i`. -/
theorem factorial_mul_factorial_le_abs_prod {i : ℤ} {T : Finset ℤ} (hi : i ∉ T) :
    (((T.filter (· < i)).card).factorial * ((T.filter (i < ·)).card).factorial : ℤ) ≤
      |∏ j ∈ T, (i - j)| := by
  rw [Finset.abs_prod, ← prod_filter_mul_prod_filter_not T (· < i)]
  have hnot : T.filter (fun j ↦ ¬ j < i) = T.filter (i < ·) := by
    refine Finset.filter_congr fun j hj ↦ ?_
    have : j ≠ i := fun h ↦ hi (h ▸ hj)
    omega
  rw [hnot]
  have hinj (U : Finset ℤ) : Set.InjOn (fun j ↦ |i - j|) (U.filter (· < i)) := by
    intro j hj j' hj' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hj hj'
    simp only at h
    rw [abs_of_pos (by omega), abs_of_pos (by omega)] at h
    omega
  have hinj' (U : Finset ℤ) : Set.InjOn (fun j ↦ |i - j|) (U.filter (i < ·)) := by
    intro j hj j' hj' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hj hj'
    simp only at h
    rw [abs_of_neg (by omega), abs_of_neg (by omega)] at h
    omega
  have h1 := factorial_card_le_prod (S := (T.filter (· < i)).image fun j ↦ |i - j|)
    (by
      simp only [mem_image, mem_filter]
      rintro _ ⟨j, ⟨-, hj⟩, rfl⟩
      rw [abs_of_pos (by omega)]
      omega)
  have h2 := factorial_card_le_prod (S := (T.filter (i < ·)).image fun j ↦ |i - j|)
    (by
      simp only [mem_image, mem_filter]
      rintro _ ⟨j, ⟨-, hj⟩, rfl⟩
      rw [abs_of_neg (by omega)]
      omega)
  rw [card_image_of_injOn (hinj T), prod_image (hinj T)] at h1
  rw [card_image_of_injOn (hinj' T), prod_image (hinj' T)] at h2
  exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

/-- Reindexing a sum over a finite set `t` of integers by the ranks `#{j ∈ t | j < i}`, which
run through `0, …, |t| - 1`. -/
theorem sum_card_filter_lt {M : Type*} [AddCommMonoid M] (t : Finset ℤ) (F : ℕ → M) :
    ∑ i ∈ t, F (t.filter (· < i)).card = ∑ r ∈ range t.card, F r := by
  have hinj : Set.InjOn (fun i ↦ (t.filter (· < i)).card) t := by
    intro i hi j hj h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (t.filter (· < i)).card < (t.filter (· < j)).card := by
        refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans hlt⟩
        · have := hsub (mem_filter.mpr ⟨hi, hlt⟩)
          simp at this
      exact absurd h this.ne
    · have : (t.filter (· < j)).card < (t.filter (· < i)).card := by
        refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans hlt⟩
        · have := hsub (mem_filter.mpr ⟨hj, hlt⟩)
          simp at this
      exact absurd h this.ne'
  have himage : t.image (fun i ↦ (t.filter (· < i)).card) = range t.card := by
    refine eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      refine mem_range.mpr (card_lt_card ⟨filter_subset _ _, fun hsub ↦ ?_⟩)
      have := hsub hi
      simp at this
    · rw [card_range, card_image_of_injOn hinj]
  rw [← himage, sum_image hinj]

/-- `∑_{r=0}^{d} 1 / (r! (d - r)!) = 2^d / d!`. -/
theorem sum_inv_factorial_mul_factorial (d : ℕ) :
    ∑ r ∈ range (d + 1), (1 : ℚ) / ((r.factorial : ℚ) * ((d - r).factorial : ℚ)) =
      2 ^ d / d.factorial := by
  have h (r : ℕ) (hr : r ∈ range (d + 1)) :
      (1 : ℚ) / ((r.factorial : ℚ) * ((d - r).factorial : ℚ)) = (d.choose r : ℚ) / d.factorial := by
    rw [mem_range] at hr
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
      ← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp hr)]
    push_cast
    ring
  rw [sum_congr rfl h, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  rfl

/-- For `i ∈ t` with `|t| = d + 1`, `|∏_{j ∈ t, j ≠ i} (i - j)| ≥ r! (d - r)!` with `r` the rank
of `i` in `t`. -/
theorem factorial_mul_factorial_le_abs_prod_erase {t : Finset ℤ} {d : ℕ} (ht : t.card = d + 1)
    {i : ℤ} (hi : i ∈ t) :
    (((t.filter (· < i)).card).factorial * (d - (t.filter (· < i)).card).factorial : ℚ) ≤
      |∏ j ∈ t.erase i, ((i : ℚ) - j)| := by
  have h1 : (t.erase i).filter (· < i) = t.filter (· < i) := by
    rw [filter_erase, erase_eq_of_notMem (by simp)]
  have h2 : ((t.erase i).filter (i < ·)).card = d - (t.filter (· < i)).card := by
    have := card_filter_add_card_filter_not (s := t.erase i) (· < i)
    rw [card_erase_of_mem hi, ht, h1] at this
    have h3 : (t.erase i).filter (fun j ↦ ¬ j < i) = (t.erase i).filter (i < ·) := by
      refine filter_congr fun j hj ↦ ?_
      have := ne_of_mem_erase hj
      omega
    rw [h3] at this
    omega
  have := factorial_mul_factorial_le_abs_prod (i := i) (T := t.erase i) (notMem_erase i t)
  rw [h1, h2] at this
  have hcast : |∏ j ∈ t.erase i, ((i : ℚ) - j)| = ((|∏ j ∈ t.erase i, (i - j)| : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast this

/-- **Pólya's lower bound**: a nonzero `g ∈ ℤ[x]` of degree `d` with `|g(b)| ≤ M` at `d + 1`
distinct integers `b` has `M ≥ d! / 2^d`. -/
theorem factorial_div_two_pow_le {g : ℤ[X]} (hg : g ≠ 0) {t : Finset ℤ}
    (ht : t.card = g.natDegree + 1) {M : ℚ} (hM : ∀ b ∈ t, |((g.eval b : ℤ) : ℚ)| ≤ M) :
    (g.natDegree.factorial : ℚ) / 2 ^ g.natDegree ≤ M := by
  set d := g.natDegree
  set G := g.map (Int.castRingHom ℚ)
  have hGd : G.natDegree = d := natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hg
  have hlc := Lagrange.leadingCoeff_eq_sum (v := fun i : ℤ ↦ (i : ℚ)) (s := t)
    Int.cast_injective.injOn (P := G) (by
      rw [ht, degree_eq_natDegree hG0, hGd]
      norm_cast)
  have heval (i : ℤ) : G.eval (i : ℚ) = ((g.eval i : ℤ) : ℚ) := by
    rw [eval_intCast_map, eq_intCast, Int.cast_id]
  have hlc1 : 1 ≤ |G.leadingCoeff| := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hg)
  have hM0 : 0 ≤ M := by
    obtain ⟨b, hb⟩ : t.Nonempty := card_pos.mp (by omega)
    exact (abs_nonneg _).trans (hM b hb)
  have hbound : |G.leadingCoeff| ≤ M * (2 ^ d / d.factorial) := by
    rw [hlc, ← sum_inv_factorial_mul_factorial, ← ht, ← sum_card_filter_lt t, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hP := factorial_mul_factorial_le_abs_prod_erase ht hi
    rw [abs_div, heval, mul_one_div]
    have hpos : (0 : ℚ) < ((t.filter (· < i)).card.factorial : ℚ) *
        ((d - (t.filter (· < i)).card).factorial : ℚ) := by positivity
    exact div_le_div₀ hM0 (hM i hi) hpos hP
  have hpos : (0 : ℚ) < 2 ^ d / d.factorial := by positivity
  rw [div_le_iff₀ (by positivity)]
  have := hlc1.trans hbound
  rw [mul_div_assoc'] at this
  rwa [le_div_iff₀ (by positivity), one_mul] at this

/-- `m! / 2^m` is nondecreasing for `m ≥ 1`. -/
theorem factorial_div_two_pow_mono {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (m.factorial : ℚ) / 2 ^ m ≤ d.factorial / 2 ^ d := by
  induction d, hmd using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine ih.trans ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk1 : (2 : ℚ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
    have h0 : (0 : ℚ) ≤ k.factorial * 2 ^ k := by positivity
    nlinarith

/-- A primitive `g ∈ ℤ[x]` that is not a unit has positive degree. -/
theorem IsPrimitive.natDegree_pos_of_not_isUnit {g : ℤ[X]} (hg : g.IsPrimitive)
    (hu : ¬ IsUnit g) : 0 < g.natDegree := by
  by_contra! h0
  have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0)
  refine hu ?_
  rw [hC]
  exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp hg _ (hC ▸ dvd_refl _))

/-- The core of Pólya's theorem: a factor `g` of degree `d ≥ m = ⌈n/2⌉` of `f` cannot have
`|g(b)| < m! / 2ᵐ` at `d + 1` integers. -/
theorem polya_aux {g : ℤ[X]} (hg : g ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ g.natDegree)
    {s : Finset ℤ} (hs : g.natDegree + 1 ≤ s.card)
    (hsm : ∀ b ∈ s, ((|g.eval b| : ℤ) : ℚ) < m.factorial / 2 ^ m) : False := by
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hs
  obtain ⟨b₀, hb₀, hmax⟩ := t.exists_max_image (fun b ↦ |g.eval b|) (card_pos.mp (by omega))
  have := factorial_div_two_pow_le hg htc (M := ((|g.eval b₀| : ℤ) : ℚ)) fun b hb ↦ by
    rw [← Int.cast_abs]
    exact_mod_cast hmax b hb
  have := hsm b₀ (hts hb₀)
  have := factorial_div_two_pow_mono hm hmd
  linarith

/-- **Pólya's theorem**: let `f ∈ ℤ[x]` have degree `n ≥ 1` and put `m = ⌈n/2⌉`. If `f` takes
values with `0 < |f(b)| < m! / 2ᵐ` at `n` distinct integers `b`, then `f` is irreducible over
`ℚ`. Prasolov, Theorem 2.2.8, p. 58; Pólya–Szegő, Part VIII, Problem 118, p. 132. -/
theorem irreducible_of_card_abs_eval_lt {f : ℤ[X]} (hn : 0 < f.natDegree) {s : Finset ℤ}
    (hs : s.card = f.natDegree) (hs0 : ∀ b ∈ s, f.eval b ≠ 0)
    (hsm : ∀ b ∈ s, ((|f.eval b| : ℤ) : ℚ) <
      ((f.natDegree + 1) / 2).factorial / 2 ^ ((f.natDegree + 1) / 2)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  set m := (f.natDegree + 1) / 2
  have hf0 : f ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hn; exact lt_irrefl 0 hn
  set f' := f.primPart
  have hc : f.content ≠ 0 := content_eq_zero_iff.not.mpr hf0
  have hdeg : f'.natDegree = f.natDegree := natDegree_primPart f
  have hprim : f'.IsPrimitive := isPrimitive_primPart f
  -- Replace `f` by its primitive part.
  have hmap : f.map (Int.castRingHom ℚ) = C (f.content : ℚ) * f'.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, eq_intCast]
  rw [hmap, irreducible_isUnit_mul (isUnit_C.mpr (Ne.isUnit (by exact_mod_cast hc))),
    ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have heval (b : ℤ) : f.eval b = f.content * f'.eval b := by
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [eval_mul, eval_C]
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · rw [natDegree_eq_zero_of_isUnit hu] at hdeg
    omega
  by_contra! hu
  have hg := IsPrimitive.natDegree_pos_of_not_isUnit
    (isPrimitive_of_dvd hprim (Dvd.intro h hgh.symm)) hu.1
  have hh := IsPrimitive.natDegree_pos_of_not_isUnit
    (isPrimitive_of_dvd hprim (Dvd.intro_left g hgh.symm)) hu.2
  have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hg; exact lt_irrefl 0 hg
  have hh0 : h ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hh; exact lt_irrefl 0 hh
  have hsum : g.natDegree + h.natDegree = f.natDegree := by
    rw [← hdeg, hgh, natDegree_mul hg0 hh0]
  -- At `b ∈ s` both factors are bounded by `|f(b)|`.
  have hbound (b : ℤ) (hb : b ∈ s) : |g.eval b| ≤ |f.eval b| ∧ |h.eval b| ≤ |f.eval b| := by
    have hf' : f.eval b = f.content * (g.eval b * h.eval b) := by rw [heval, hgh, eval_mul]
    have hne := hs0 b hb
    rw [hf'] at hne ⊢
    have hgb : g.eval b ≠ 0 := fun h0 ↦ hne (by rw [h0]; ring)
    have hhb : h.eval b ≠ 0 := fun h0 ↦ hne (by rw [h0]; ring)
    rw [abs_mul, abs_mul]
    have h1 := Int.one_le_abs hc
    have h2 := Int.one_le_abs hgb
    have h3 := Int.one_le_abs hhb
    have h4 : |g.eval b| * |h.eval b| ≤ |f.content| * (|g.eval b| * |h.eval b|) :=
      le_mul_of_one_le_left (by positivity) h1
    exact ⟨(le_mul_of_one_le_right (abs_nonneg _) h3).trans h4,
      (le_mul_of_one_le_left (abs_nonneg _) h2).trans h4⟩
  have hm1 : 1 ≤ m := by omega
  rcases le_total h.natDegree g.natDegree with hle | hle
  · exact polya_aux hg0 hm1 (by omega) (s := s) (by omega) fun b hb ↦
      lt_of_le_of_lt (by exact_mod_cast (hbound b hb).1) (hsm b hb)
  · exact polya_aux hh0 hm1 (by omega) (s := s) (by omega) fun b hb ↦
      lt_of_le_of_lt (by exact_mod_cast (hbound b hb).2) (hsm b hb)

/-- **Schur's theorem, sign `-1`**: for a nonempty finite set `s` of integers, the polynomial
`∏_{a ∈ s} (x - a) - 1` is irreducible over `ℚ`. Pólya–Szegő, Part VIII, Problem 121, p. 133;
Mignotte–Ştefănescu, Proposition 1.8.6, p. 62. -/
theorem irreducible_prod_X_sub_C_sub_one {s : Finset ℤ} (hs : s.Nonempty) :
    Irreducible ((∏ a ∈ s, (X - C a) - 1 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  have hP : (∏ a ∈ s, (X - C a) : ℤ[X]).Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hPdeg : (∏ a ∈ s, (X - C a) : ℤ[X]).natDegree = s.card := by
    rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : 0 < s.card := hs.card_pos
  have hf : (∏ a ∈ s, (X - C a) - 1 : ℤ[X]).Monic :=
    hP.sub_of_left (by rw [degree_one, degree_eq_natDegree hP.ne_zero, hPdeg]; exact_mod_cast hcard)
  have hfdeg : (∏ a ∈ s, (X - C a) - 1 : ℤ[X]).natDegree = s.card := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, hPdeg]; exact hcard), hPdeg]
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive,
    hf.irreducible_iff_natDegree]
  refine ⟨fun h ↦ by rw [h, natDegree_one] at hfdeg; omega, fun g h hg hh hgh ↦ ?_⟩
  by_contra! hdeg
  -- At each `a ∈ s`, `g(a) h(a) = -1`, so `g(a) = -h(a)`; hence `g = -h`, impossible for
  -- monic `g` and `h`.
  have heval (a : ℤ) (ha : a ∈ s) : g.eval a = (-h).eval a := by
    have := congrArg (eval a) hgh
    rw [eval_mul, eval_sub, eval_prod, Finset.prod_eq_zero ha (by simp), eval_one, zero_sub] at this
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]
  have hdeg' : g.natDegree + h.natDegree = s.card := by
    rw [← hfdeg, ← hgh, hg.natDegree_mul hh]
  have hgh' := eq_of_natDegree_lt_card_of_eval_eq' g (-h) s heval
    (by rw [natDegree_neg]; omega)
  have := hg.leadingCoeff
  rw [hgh', leadingCoeff_neg, hh.leadingCoeff] at this
  omega

/-- The exceptional sets of Schur's theorem for the sign `+1`: a finite set of integers is
exceptional if it is `{c, c + 2}` or the four consecutive integers `{c, c + 1, c + 2, c + 3}`
for some integer `c`. -/
def IsSchurExceptional (s : Finset ℤ) : Prop :=
  (∃ c, s = {c, c + 2}) ∨ ∃ c, s = Icc c (c + 3)

/-- A set is exceptional for Schur's theorem iff it is `{c, c + 2}` or `[c, c + 3]`. -/
theorem isSchurExceptional_iff {s : Finset ℤ} :
    IsSchurExceptional s ↔ (∃ c, s = {c, c + 2}) ∨ ∃ c, s = Icc c (c + 3) :=
  Iff.rfl

/-- In the exceptional cases of Schur's theorem `∏_{a ∈ s} (x - a) + 1` is the square of an
integer polynomial: `(x - c)(x - c - 2) + 1 = (x - c - 1)²` and
`(x - c)(x - c - 1)(x - c - 2)(x - c - 3) + 1 = ((x - c)(x - c - 3) + 1)²`.
Pólya–Szegő, Part VIII, Problem 122, p. 133. -/
theorem IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq {s : Finset ℤ}
    (hs : IsSchurExceptional s) : ∃ g : ℤ[X], ∏ a ∈ s, (X - C a) + 1 = g ^ 2 := by
  rcases hs with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨X - C (c + 1), ?_⟩
    rw [prod_pair (by omega)]
    simp only [map_add, C_ofNat, C_1]
    ring
  · refine ⟨(X - C c) * (X - C (c + 3)) + 1, ?_⟩
    have hI : Icc c (c + 3) = {c, c + 1, c + 2, c + 3} := by
      ext x
      simp only [mem_Icc, mem_insert, mem_singleton]
      omega
    rw [hI, prod_insert (by simp), prod_insert (by simp), prod_pair (by omega)]
    simp only [map_add, C_ofNat, C_1]
    ring

/-- A polynomial `g ∈ ℤ[x]` of degree `k ≥ 1` takes a given value at most `k` times on `s`. -/
theorem card_filter_eval_eq_le {g : ℤ[X]} (hk : 1 ≤ g.natDegree) (s : Finset ℤ)
    (c : ℤ) : (s.filter fun a ↦ g.eval a = c).card ≤ g.natDegree := by
  by_contra! h
  have h0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (g - C c)
    (s.filter fun a ↦ g.eval a = c)
    (fun a ha ↦ by rw [eval_sub, eval_C, (Finset.mem_filter.mp ha).2, sub_self])
    (by rwa [natDegree_sub_C])
  rw [sub_eq_zero] at h0
  rw [h0, natDegree_C] at hk
  omega

/-- A monic `g ∈ ℤ[x]` of degree `k ≥ 1` taking the value `c` at `k` points `T` is
`c + ∏_{a ∈ T} (x - a)`. -/
theorem sub_C_eq_prod_of_card_eq {g : ℤ[X]} (hg : g.Monic) (hk : 1 ≤ g.natDegree) {c : ℤ}
    {T : Finset ℤ} (hT : ∀ a ∈ T, g.eval a = c) (hcard : T.card = g.natDegree) :
    g - C c = ∏ a ∈ T, (X - C a) := by
  have hP : (g - C c).Monic := hg.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree hg.ne_zero]; exact_mod_cast hk))
  have hQ : (∏ a ∈ T, (X - C a) : ℤ[X]).Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hQdeg : (∏ a ∈ T, (X - C a) : ℤ[X]).natDegree = T.card := by
    rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  by_contra hne
  have hd : g - C c - ∏ a ∈ T, (X - C a) ≠ 0 := sub_ne_zero.mpr hne
  have hlt := degree_sub_lt_left (p := g - C c) (q := ∏ a ∈ T, (X - C a))
    (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, natDegree_sub_C,
      hQdeg, hcard])
    hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  rw [degree_eq_natDegree hP.ne_zero, natDegree_sub_C] at hlt
  have hnat : (g - C c - ∏ a ∈ T, (X - C a)).natDegree < T.card := by
    rw [hcard]
    exact (natDegree_lt_iff_degree_lt hd).mpr hlt
  refine hd (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T (fun a ha ↦ ?_) hnat)
  rw [eval_sub, eval_sub, eval_C, hT a ha, sub_self, eval_prod,
    Finset.prod_eq_zero ha (by rw [eval_sub, eval_X, eval_C, sub_self]), sub_zero]

/-- The finite sets `B` of integers with `∏_{b ∈ B} (a - b) = 2`: the differences `a - b` are
distinct divisors of `2`, so `{a - b} ∈ {{2}, {1, 2}, {-1, -2}, {1, -1, -2}}`. -/
theorem eq_of_prod_sub_eq_two {a : ℤ} {B : Finset ℤ} (h : ∏ b ∈ B, (a - b) = 2) :
    B = {a - 2} ∨ B = {a - 1, a - 2} ∨ B = {a + 1, a + 2} ∨ B = {a - 1, a + 1, a + 2} := by
  have hinj : Set.InjOn (fun b ↦ a - b) B := fun b _ b' _ hb ↦ by simpa using hb
  set D := B.image (fun b ↦ a - b)
  have hD : ∏ d ∈ D, d = 2 := by rw [Finset.prod_image hinj]; exact h
  have hsub : D ∈ ({-2, -1, 1, 2} : Finset ℤ).powerset := by
    refine Finset.mem_powerset.mpr fun d hd ↦ ?_
    have hdvd : d ∣ 2 := hD ▸ Finset.dvd_prod_of_mem _ hd
    have hd0 : d ≠ 0 := by rintro rfl; rw [Finset.prod_eq_zero hd rfl] at hD; omega
    have := Int.natAbs_le_of_dvd_ne_zero hdvd two_ne_zero
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hB : B = D.image (fun d ↦ a - d) := by
    rw [Finset.image_image]
    simp
  have key : ∀ D ∈ ({-2, -1, 1, 2} : Finset ℤ).powerset, ∏ d ∈ D, d = 2 →
      D = {2} ∨ D = {1, 2} ∨ D = {-1, -2} ∨ D = {1, -1, -2} := by decide
  rcases key D hsub hD with h' | h' | h' | h' <;> rw [hB, h'] <;> simp [Finset.image_insert]

/-- The combinatorial core of Schur's theorem for the sign `+1`: if `A` is nonempty, `|A| = |B|`
and `∏_{b ∈ B} (a - b) = 2` for every `a ∈ A`, then `A ∪ B` is `{c, c + 2}` or four consecutive
integers. -/
theorem isSchurExceptional_union {A B : Finset ℤ} (hA : A.Nonempty) (hcard : A.card = B.card)
    (h : ∀ a ∈ A, ∏ b ∈ B, (a - b) = 2) : IsSchurExceptional (A ∪ B) := by
  obtain ⟨x, hx⟩ := hA
  rcases eq_of_prod_sub_eq_two (h x hx) with hB | hB | hB | hB
  · have hA1 : A = {x} := by
      obtain ⟨z, rfl⟩ := card_eq_one.mp (by rw [hcard, hB, card_singleton])
      rw [mem_singleton.mp hx]
    refine Or.inl ⟨x - 2, ?_⟩
    rw [hA1, hB]
    ext t
    simp only [mem_union, mem_insert, mem_singleton]
    omega
  all_goals
    have h2 : 1 < A.card := by
      rw [hcard, hB]
      first
      | rw [card_pair (by omega)]; norm_num
      | rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_pair (by omega)]; norm_num
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne h2 x
    have key : (y = x - 3 ∧ B = {x - 1, x - 2}) ∨ (y = x + 3 ∧ B = {x + 1, x + 2}) := by
      rcases eq_of_prod_sub_eq_two (h y hy) with hB' | hB' | hB' | hB' <;>
        rw [hB, Finset.ext_iff] at hB' <;> simp only [mem_insert, mem_singleton] at hB' <;>
        have := hB' (x - 2) <;> have := hB' (x - 1) <;> have := hB' (x + 1) <;>
        have := hB' (x + 2) <;> have := hB' (y - 2) <;> have := hB' (y - 1) <;>
        have := hB' (y + 1) <;> have := hB' (y + 2) <;>
        first
        | (exfalso; omega)
        | exact Or.inl ⟨by omega, hB⟩
        | exact Or.inr ⟨by omega, hB⟩
    have hA2 (hB2 : B.card = 2) : A = {x, y} := by
      refine (Finset.eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
        ?_).symm
      rw [hcard, hB2, card_pair hyx.symm]
    rcases key with ⟨rfl, hB⟩ | ⟨rfl, hB⟩
    · refine Or.inr ⟨x - 3, ?_⟩
      rw [hA2 (by rw [hB, card_pair (by omega)]), hB]
      ext t
      simp only [mem_union, mem_insert, mem_singleton, mem_Icc]
      omega
    · refine Or.inr ⟨x, ?_⟩
      rw [hA2 (by rw [hB, card_pair (by omega)]), hB]
      ext t
      simp only [mem_union, mem_insert, mem_singleton, mem_Icc]
      omega

/-- If a monic `g ∈ ℤ[x]` of degree `k ≥ 1` takes only the values `±1` on a set `s` of `2k`
integers, then `s` is exceptional for Schur's theorem: `g - 1` and `g + 1` are the products of
`x - a` over the `k` points where `g = 1` and the `k` points where `g = -1`, respectively. -/
theorem isSchurExceptional_of_eval {g : ℤ[X]} (hg : g.Monic) (hk : 1 ≤ g.natDegree)
    {s : Finset ℤ} (hs : s.card = 2 * g.natDegree)
    (hv : ∀ a ∈ s, g.eval a = 1 ∨ g.eval a = -1) : IsSchurExceptional s := by
  set A := s.filter fun a ↦ g.eval a = 1
  set B := s.filter fun a ↦ g.eval a = -1
  have hAB : A ∪ B = s := by
    rw [← Finset.filter_or]
    exact Finset.filter_true_of_mem hv
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ by omega
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hAB, hs] at hsum
  have hA : A.card ≤ g.natDegree := card_filter_eval_eq_le hk s 1
  have hB : B.card ≤ g.natDegree := card_filter_eval_eq_le hk s (-1)
  have hAk : A.card = g.natDegree := by omega
  have hBk : B.card = g.natDegree := by omega
  have hgB := sub_C_eq_prod_of_card_eq hg hk (T := B) (fun a ha ↦ (Finset.mem_filter.mp ha).2) hBk
  rw [← hAB]
  refine isSchurExceptional_union (Finset.card_pos.mp (by omega)) (by omega) fun a ha ↦ ?_
  have := congrArg (eval a) hgB
  rw [eval_sub, eval_C, (Finset.mem_filter.mp ha).2, eval_prod] at this
  simp only [eval_sub, eval_X, eval_C] at this
  omega

/-- **Schur's theorem, sign `+1`**: for a nonempty finite set `s` of integers, the polynomial
`∏_{a ∈ s} (x - a) + 1` is irreducible over `ℚ` unless `s = {c, c + 2}` or `s` consists of four
consecutive integers; in those cases it is a square (see
`POLY.Polynomial.IsSchurExceptional.exists_prod_X_sub_C_add_one_eq_sq`).
Pólya–Szegő, Part VIII, Problems 121 and 122, p. 133; Mignotte–Ştefănescu, Proposition 1.8.7,
p. 63. -/
theorem irreducible_prod_X_sub_C_add_one_iff {s : Finset ℤ} (hs : s.Nonempty) :
    Irreducible ((∏ a ∈ s, (X - C a) + 1 : ℤ[X]).map (Int.castRingHom ℚ)) ↔
      ¬ IsSchurExceptional s := by
  have hP : (∏ a ∈ s, (X - C a) : ℤ[X]).Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hPdeg : (∏ a ∈ s, (X - C a) : ℤ[X]).natDegree = s.card := by
    rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : 0 < s.card := hs.card_pos
  have hf : (∏ a ∈ s, (X - C a) + 1 : ℤ[X]).Monic :=
    hP.add_of_left (by rw [degree_one, degree_eq_natDegree hP.ne_zero, hPdeg]; exact_mod_cast hcard)
  have hfdeg : (∏ a ∈ s, (X - C a) + 1 : ℤ[X]).natDegree = s.card := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, hPdeg]; exact hcard), hPdeg]
  constructor
  · intro hirr hex
    obtain ⟨g, hg⟩ := hex.exists_prod_X_sub_C_add_one_eq_sq
    rw [hg, Polynomial.map_pow, sq] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu <;> exact hirr.not_isUnit (hu.mul hu)
  intro hne
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive,
    hf.irreducible_iff_natDegree]
  refine ⟨fun h ↦ by rw [h, natDegree_one] at hfdeg; omega, fun g h hg hh hgh ↦ ?_⟩
  by_contra! hdeg
  -- At each `a ∈ s`, `g(a) h(a) = 1`, so `g(a) = h(a) = ±1`; hence `g = h` and `f = g²`.
  have heval (a : ℤ) (ha : a ∈ s) : (g.eval a = 1 ∧ h.eval a = 1) ∨
      (g.eval a = -1 ∧ h.eval a = -1) := by
    have := congrArg (eval a) hgh
    rw [eval_mul, eval_add, eval_prod, Finset.prod_eq_zero ha (by simp), eval_one, zero_add] at this
    exact Int.eq_one_or_neg_one_of_mul_eq_one' this
  have hdeg' : g.natDegree + h.natDegree = s.card := by
    rw [← hfdeg, ← hgh, hg.natDegree_mul hh]
  have hgh' : g = h := eq_of_natDegree_lt_card_of_eval_eq' g h s
    (fun a ha ↦ by rcases heval a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]) (by omega)
  subst hgh'
  exact hne (isSchurExceptional_of_eval hg (by omega) (by omega)
    fun a ha ↦ (heval a ha).imp And.left And.left)


/-- **Schur's theorem on the truncated exponential series**: for `n ≥ 1` the polynomial
`∑_{k=0}^n xᵏ / k!` is irreducible over `ℚ`. Stated in Prasolov, Example 2.1.6, p. 51; the
complete proof (Schur 1929, Coleman 1987) uses Newton polygons at the primes dividing `n`:
see `POLY.Polynomial.irreducible_expTrunc`. -/
theorem irreducible_sum_X_pow_div_factorial {n : ℕ} (hn : 0 < n) :
    Irreducible (∑ k ∈ range (n + 1), C ((k.factorial : ℚ)⁻¹) * X ^ k) :=
  irreducible_expTrunc hn

end Polynomial

end POLY
