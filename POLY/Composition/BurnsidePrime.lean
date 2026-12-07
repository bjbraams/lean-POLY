/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.ZMod.Defs
public import POLY.Composition.SchurCyclic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-!
# Burnside's theorem on transitive groups of prime degree

Let `p` be a prime and let a group `G` act on `𝔽_p` containing the translation `x ↦ x + 1`. If
the action is not doubly transitive, then every element of `G` acts as an affine map
`x ↦ a x + b` (Burnside, 1901). We follow the short polynomial proof of P. Müller, which
completes the second step of Schur's 1908 proof.

**Müller's proposition.** Let `U ⊆ 𝔽_p \ {0}` be nonempty with `2 |U| < p`, and let `π` be a
permutation of `𝔽_p` such that `i - j ∈ U` implies `π i - π j ∈ U`. Then `π` is affine.

*Proof.* For fixed `i`, the map `u ↦ π (i + u) - π i` permutes `U`, so
`∑_{u ∈ U} π (i + u) ^ w = ∑_{u ∈ U} (π i + u) ^ w` for all `w`. Let `f` interpolate `π`, of degree
`d ≤ p - 1`, and suppose `d ≥ 2`. Put `w = ⌊(p - 1) / d⌋` and `N = d w`, so `p ≤ 2 N`. The
polynomial `∑_u f (X + u) ^ w - ∑_u (f + u) ^ w` has degree at most `N < p` and vanishes on
`𝔽_p`, so it is zero. With the power sums `S(k) = ∑_{u ∈ U} u ^ k`, let `r` be the least `k ≥ 1`
with `S(k) ≠ 0`.
* If `r ≤ N`, the coefficient of `X ^ (N - r)` in `∑_u f (X + u) ^ w - |U| f ^ w` is
  `C(N, r) S(r)` times the leading coefficient of `f ^ w`, which is nonzero, while
  `∑_u (f + u) ^ w - |U| f ^ w = ∑_{k ≥ r} C(w, k) S(k) f ^ (w - k)` has degree at most
  `d (w - r) < N - r`. Contradiction.
* Otherwise `S(k) = 0` for `1 ≤ k ≤ N`, and `N ≥ |U|`. Summing the polynomial
  `∏_{u ∈ U} (X - u)` over its roots gives `|U| ∏_{u} (-u) = 0`, impossible.

## Main results

* `POLY.ZModAction.exists_sum_pow_ne_zero`: a nonempty set of fewer than `p` nonzero elements of
  `𝔽_p` has a nonvanishing power sum `S(k)` with `1 ≤ k ≤ |U|`.
* `POLY.ZModAction.exists_eq_mul_add_of_sub_mem`: Müller's proposition.
* `POLY.ZModAction.exists_eq_mul_add_of_not_isMultiplyPretransitive`: **Burnside's theorem**.

## References

* P. Müller, *Permutation groups of prime degree, a quick proof of Burnside's theorem*,
  Arch. Math. 85 (2005), 15–17 (arXiv:math/0310200).
* I. Schur, *Neuer Beweis eines Satzes von W. Burnside*, Jahresber. Deutsch. Math.-Verein. 17
  (1908), 171–176.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Appendix C, Theorem 2 and Corollary 5, p. 496.
-/

public section

open Polynomial Finset MulAction

namespace POLY

namespace ZModAction

section PowerSums

variable {K : Type*} [CommRing K]

/-- **Taylor coefficients summed over a set**: if `S(k) = ∑_{u ∈ T} u ^ k` vanishes for
`1 ≤ k ≤ s` and `deg F ≤ j + s + 1`, then the coefficient of `X ^ j` in
`∑_{u ∈ T} F (X + u) - |T| F` is `C(j + s + 1, s + 1) F_{j + s + 1} S(s + 1)`. -/
theorem coeff_sum_taylor_sub (F : K[X]) (T : Finset K) {j s : ℕ}
    (hF : F.natDegree ≤ j + (s + 1)) (hS : ∀ k, 1 ≤ k → k < s + 1 → ∑ u ∈ T, u ^ k = 0) :
    (∑ u ∈ T, taylor u F - C (T.card : K) * F).coeff j =
      ((j + (s + 1)).choose (s + 1) : K) * F.coeff (j + (s + 1)) * ∑ u ∈ T, u ^ (s + 1) := by
  have hdeg : ∀ u, (hasseDeriv j F).eval u =
      ∑ i ∈ range (s + 2), ((i + j).choose j : K) * F.coeff (i + j) * u ^ i := by
    intro u
    rw [eval_eq_sum_range' (n := s + 2) ((natDegree_hasseDeriv_le F j).trans_lt (by omega))]
    simp only [hasseDeriv_coeff]
  rw [coeff_sub, finsetSum_coeff, coeff_C_mul]
  simp only [taylor_coeff, hdeg]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_range_succ, sum_range_succ', sum_eq_zero fun i hi ↦ by
    rw [hS (i + 1) (by omega) (by simp only [mem_range] at hi; omega), mul_zero]]
  simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, sum_const, nsmul_eq_mul,
    mul_one]
  rw [add_comm (s + 1) j, Nat.choose_symm_add]
  ring

/-- **Power sums of `(f + u) ^ w`**: if `S(k) = ∑_{u ∈ T} u ^ k` vanishes for `1 ≤ k < r`, and
`deg f · (w - k) < j` for `r ≤ k ≤ w`, then the coefficient of `X ^ j` in
`∑_{u ∈ T} (f + u) ^ w - |T| f ^ w` vanishes. -/
theorem coeff_sum_add_C_pow_sub_eq_zero (f : K[X]) (T : Finset K) {w j r : ℕ}
    (hS : ∀ k, 1 ≤ k → k < r → ∑ u ∈ T, u ^ k = 0)
    (hdeg : ∀ k, r ≤ k → k ≤ w → f.natDegree * (w - k) < j) :
    (∑ u ∈ T, (f + C u) ^ w - C (T.card : K) * f ^ w).coeff j = 0 := by
  have hexp : ∑ u ∈ T, (f + C u) ^ w - C (T.card : K) * f ^ w =
      ∑ k ∈ range w, C ((∑ u ∈ T, u ^ (k + 1)) * (w.choose (k + 1) : K)) *
        f ^ (w - (k + 1)) := by
    simp only [add_comm f, add_pow, sum_comm (s := T), sum_range_succ', pow_zero, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, sum_add_distrib, sum_const,
      nsmul_eq_mul, map_natCast, add_sub_cancel_right]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [map_pow, map_natCast]
    ring
  rw [hexp, finsetSum_coeff]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [coeff_C_mul]
  rcases Nat.lt_or_ge (k + 1) r with hkr | hkr
  · rw [hS (k + 1) (by omega) hkr, zero_mul, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_pow_le.trans_lt ?_), mul_zero]
    rw [mul_comm]
    exact hdeg (k + 1) hkr (by omega)

/-- A nonempty set `T` of fewer than `p` nonzero elements of a field of characteristic `p` has a
nonvanishing power sum `∑_{u ∈ T} u ^ k` with `1 ≤ k ≤ |T|`: summing `∏_{u ∈ T} (X - u)` over
its roots gives `|T| ∏_{u ∈ T} (-u) = 0` otherwise. -/
theorem exists_sum_pow_ne_zero {F : Type*} [Field F] {p : ℕ} [CharP F p] {T : Finset F}
    (hT : T.Nonempty) (h0 : (0 : F) ∉ T) (hTp : T.card < p) :
    ∃ k, 1 ≤ k ∧ k ≤ T.card ∧ ∑ u ∈ T, u ^ k ≠ 0 := by
  by_contra! h
  set P : F[X] := ∏ u ∈ T, (X - C u)
  have hPdeg : P.natDegree = T.card := by
    rw [natDegree_prod_of_monic _ _ fun u _ ↦ monic_X_sub_C u]
    simp
  have hsum : ∑ u ∈ T, P.eval u = 0 :=
    sum_eq_zero fun u hu ↦ by rw [eval_prod]; exact prod_eq_zero hu (by simp)
  have hev : ∀ u, P.eval u = ∑ i ∈ range (T.card + 1), P.coeff i * u ^ i :=
    fun u ↦ eval_eq_sum_range' (by omega) u
  simp only [hev] at hsum
  rw [sum_comm] at hsum
  simp only [← mul_sum] at hsum
  rw [sum_range_succ', sum_eq_zero fun i hi ↦ by
    rw [h (i + 1) (by omega) (by simp only [mem_range] at hi; omega), mul_zero]] at hsum
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, zero_add] at hsum
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_prod, prod_ne_zero_iff]
    intro u hu
    rw [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    rintro rfl
    exact h0 hu
  have hcard : (T.card : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact fun hd ↦ absurd (Nat.le_of_dvd (card_pos.2 hT) hd) (by omega)
  exact mul_ne_zero hP0 hcard hsum

end PowerSums

section Muller

variable {p : ℕ} [hp : Fact p.Prime]

/-- Binomial coefficients `C(N, r)` with `r ≤ N < p` are nonzero modulo `p`. -/
theorem natCast_choose_ne_zero {N r : ℕ} (hr : r ≤ N) (hN : N < p) :
    ((N.choose r : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have : p ∣ N.factorial := h.trans ⟨r.factorial * (N - r).factorial, by
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hr]⟩
  exact absurd ((hp.out.dvd_factorial).1 this) (by omega)

omit hp in
/-- If `π` is injective and `i - j ∈ T` implies `π i - π j ∈ T`, then for each `i` the map
`u ↦ π (i + u) - π i` permutes `T`; hence `∑_{u ∈ T} π (i + u) ^ w = ∑_{u ∈ T} (π i + u) ^ w`. -/
theorem sum_pow_add_eq {T : Finset (ZMod p)} {π : ZMod p → ZMod p} (hπ : Function.Injective π)
    (hπT : ∀ i j, i - j ∈ T → π i - π j ∈ T) (i : ZMod p) (w : ℕ) :
    ∑ u ∈ T, π (i + u) ^ w = ∑ u ∈ T, (π i + u) ^ w := by
  have hinj : ∀ a b : ZMod p, π (i + a) - π i = π (i + b) - π i → a = b := fun a b h ↦ by
    simpa using hπ (sub_left_injective h)
  have himg : T.image (fun u ↦ π (i + u) - π i) = T := by
    refine eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      exact hπT _ _ (by simpa using hu)
    · rw [card_image_of_injective _ fun a b h ↦ hinj a b h]
  conv_rhs => rw [← himg]
  rw [sum_image fun a _ b _ h ↦ hinj a b h]
  simp

/-- **Müller's proposition.** Let `T` be a nonempty set of nonzero elements of `𝔽_p` with
`2 |T| < p`, and `π` an injective map of `𝔽_p` such that `i - j ∈ T` implies `π i - π j ∈ T`.
Then `π` is affine. -/
theorem exists_eq_mul_add_of_sub_mem {T : Finset (ZMod p)} (hT : T.Nonempty)
    (h0 : (0 : ZMod p) ∉ T) (hTp : 2 * T.card < p) {π : ZMod p → ZMod p}
    (hπ : Function.Injective π) (hπT : ∀ i j, i - j ∈ T → π i - π j ∈ T) :
    ∃ a b : ZMod p, ∀ x, π x = a * x + b := by
  classical
  set f : (ZMod p)[X] := Lagrange.interpolate univ id π
  have hf : ∀ x, f.eval x = π x := fun x ↦
    Lagrange.eval_interpolate_at_node π (Set.injOn_id _) (mem_univ x)
  have hf0 : f ≠ 0 := by
    intro h
    have h0' := hf 0
    have h1' := hf 1
    rw [h, eval_zero] at h0' h1'
    exact zero_ne_one (hπ (h0'.symm.trans h1'))
  have hfd : f.natDegree < p := by
    have := Lagrange.degree_interpolate_lt π (s := univ) (v := id) (Set.injOn_id _)
    rw [card_univ, ZMod.card] at this
    exact (natDegree_lt_iff_degree_lt hf0).2 this
  set d := f.natDegree with hd_def
  by_cases hd : d ≤ 1
  · refine ⟨f.coeff 1, f.coeff 0, fun x ↦ ?_⟩
    rw [← hf x, eq_X_add_C_of_natDegree_le_one hd]
    simp
  push Not at hd
  exfalso
  have hp2 := hp.out.two_le
  set w := (p - 1) / d with hw_def
  set N := d * w with hN_def
  have hw1 : 1 ≤ w := Nat.div_pos (by omega) (by omega)
  have hNp : N ≤ p - 1 := Nat.mul_div_le (p - 1) d
  have hlt : p - 1 < d * (w + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hdN : d ≤ N := Nat.le_mul_of_pos_right d hw1
  have h2N : p ≤ 2 * N := by rw [mul_add, mul_one] at hlt; omega
  set F := f ^ w with hF_def
  have hFdeg : F.natDegree = N := by rw [natDegree_pow, mul_comm]
  have hFlc : F.coeff N ≠ 0 := by
    rw [← hFdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 (pow_ne_zero _ hf0)
  have hQ : ∑ u ∈ T, taylor u F - C (T.card : ZMod p) * F =
      ∑ u ∈ T, (f + C u) ^ w - C (T.card : ZMod p) * f ^ w := by
    rw [sub_left_inj]
    refine eq_of_sub_eq_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := id) Function.injective_id (fun x ↦ ?_) ?_)
    · simp only [id, eval_sub, eval_finsetSum, taylor_eval, hF_def, eval_pow, eval_add, eval_C,
        hf, sum_pow_add_eq hπ hπT, sub_self]
    · rw [ZMod.card]
      refine lt_of_le_of_lt (natDegree_sub_le_of_le (m := N) (n := N) ?_ ?_)
        (by rw [max_self]; omega)
      · exact natDegree_sum_le_of_forall_le _ _ fun u _ ↦ by rw [natDegree_taylor, hFdeg]
      · refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ natDegree_pow_le.trans ?_
        rw [natDegree_add_C, mul_comm]
  by_cases hex : ∃ k, 1 ≤ k ∧ k ≤ N ∧ ∑ u ∈ T, u ^ k ≠ 0
  · set r := Nat.find hex with hr_def
    have hr := Nat.find_spec hex
    have hmin : ∀ k, 1 ≤ k → k < r → ∑ u ∈ T, u ^ k = 0 := fun k hk hkr ↦ by
      by_contra h
      exact Nat.find_min hex hkr ⟨hk, by omega, h⟩
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hL := coeff_sum_taylor_sub F T (j := N - r) (s := s) (by rw [hFdeg]; omega)
      (by rw [← hs]; exact hmin)
    have hR := coeff_sum_add_C_pow_sub_eq_zero f T (w := w) (j := N - r) hmin
      fun k hk hkw ↦ by
        rw [← hd_def]
        have hAB : d * (w - k) + d * k = N := by rw [← mul_add, Nat.sub_add_cancel hkw]
        have hB : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd
        omega
    rw [hQ, hR, ← hs, Nat.sub_add_cancel hr.2.1] at hL
    exact mul_ne_zero (mul_ne_zero (natCast_choose_ne_zero hr.2.1 (by omega)) hFlc) hr.2.2
      hL.symm
  · push Not at hex
    obtain ⟨k, hk1, hkT, hk⟩ := exists_sum_pow_ne_zero (p := p) hT h0 (by omega)
    exact hk (hex k hk1 (by omega))

end Muller

section Burnside

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [MulAction G (ZMod p)] {c : G}

/-- **Burnside's theorem** (1901), in Müller's form: let a group act on `𝔽_p` containing the
translation `x ↦ x + 1`. If the action is not doubly transitive, then every element acts as an
affine map `x ↦ a x + b`. -/
theorem exists_eq_mul_add_of_not_isMultiplyPretransitive (hc : ∀ x : ZMod p, c • x = x + 1)
    (h2 : ¬ IsMultiplyPretransitive G (ZMod p) 2) (g : G) :
    ∃ a b : ZMod p, ∀ x, g • x = a * x + b := by
  classical
  have hp2 := hp.out.two_le
  let U : Finset (ZMod p) :=
    univ.filter fun x ↦ ∃ h ∈ stabilizer G (0 : ZMod p), h • (1 : ZMod p) = x
  have hU : ∀ h ∈ stabilizer G (0 : ZMod p), ∀ x ∈ U, h • x ∈ U := by
    intro h hh x hx
    obtain ⟨h', hh', rfl⟩ := (mem_filter.1 hx).2
    exact mem_filter.2 ⟨mem_univ _, h * h', mul_mem hh hh', mul_smul _ _ _⟩
  have h0U : (0 : ZMod p) ∉ U := by
    intro h0
    obtain ⟨h, hh, e⟩ := (mem_filter.1 h0).2
    rw [← smul_zero_of_mem_stabilizer hh, smul_left_cancel_iff] at e
    exact one_ne_zero e
  have h1U : (1 : ZMod p) ∈ U := mem_filter.2 ⟨mem_univ _, 1, one_mem _, one_smul _ _⟩
  obtain ⟨y, hy0, hyU⟩ : ∃ y : ZMod p, y ≠ 0 ∧ y ∉ U := by
    by_contra! h
    exact h2 (isMultiplyPretransitive_two_of_forall hc (m := 1) fun x hx ↦
      (mem_filter.1 (h x hx)).2)
  let U' : Finset (ZMod p) := univ.filter fun x ↦ x ≠ 0 ∧ x ∉ U
  have hU' : ∀ h ∈ stabilizer G (0 : ZMod p), ∀ x ∈ U', h • x ∈ U' := by
    intro h hh x hx
    obtain ⟨hx0, hxU⟩ := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_univ _, fun h0 ↦ hx0 ?_, fun hU' ↦ hxU ?_⟩
    · rwa [← smul_zero_of_mem_stabilizer hh, smul_left_cancel_iff] at h0
    · simpa using hU h⁻¹ (inv_mem hh) _ hU'
  have hcard : U.card + U'.card = p - 1 := by
    have h := card_filter_add_card_filter_not (s := univ.filter fun x : ZMod p ↦ x ≠ 0) (· ∈ U)
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at h
    refine Eq.trans ?_ h
    congr 2
    · ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun hx ↦ ⟨fun h ↦ h0U (h ▸ hx), hx⟩, fun hx ↦ hx.2⟩
    · ext x
      simp [U']
  have hπ : Function.Injective (g • · : ZMod p → ZMod p) := MulAction.injective g
  have key : ∀ T : Finset (ZMod p), (∀ h ∈ stabilizer G (0 : ZMod p), ∀ x ∈ T, h • x ∈ T) →
      T.Nonempty → (0 : ZMod p) ∉ T → 2 * T.card < p →
      ∃ a b : ZMod p, ∀ x, g • x = a * x + b := fun T hT hTne hT0 hTp ↦
    exists_eq_mul_add_of_sub_mem hTne hT0 hTp hπ fun i j hij ↦
      smul_sub_smul_mem hc (T := (T : Set (ZMod p))) hT g hij
  by_cases hUp : 2 * U.card < p
  · exact key U hU ⟨1, h1U⟩ h0U hUp
  · exact key U' hU' ⟨y, mem_filter.2 ⟨mem_univ _, hy0, hyU⟩⟩ (by simp [U']) (by omega)

/-- **Burnside's theorem, fixed-point form**: if a group acting on `𝔽_p` and containing the
translation `x ↦ x + 1` is not doubly transitive, then an element fixing two points acts
trivially. -/
theorem smul_eq_self_of_not_isMultiplyPretransitive (hc : ∀ x : ZMod p, c • x = x + 1)
    (h2 : ¬ IsMultiplyPretransitive G (ZMod p) 2) {g : G} {a b : ZMod p} (hab : a ≠ b)
    (ha : g • a = a) (hb : g • b = b) (x : ZMod p) : g • x = x := by
  obtain ⟨α, β, hg⟩ := exists_eq_mul_add_of_not_isMultiplyPretransitive hc h2 g
  rw [hg] at ha hb
  have h1 : (α - 1) * (a - b) = 0 := by linear_combination ha - hb
  have hα : α = 1 := by
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at h1
    exact h1.resolve_right hab
  have hβ : β = 0 := by rw [hα, one_mul] at ha; linear_combination ha
  rw [hg, hα, hβ, one_mul, add_zero]

end Burnside

end ZModAction

end POLY
