/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.Algebra.Ring.Identities
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import POLY.Positivity.Basic
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Nonnegative polynomials in one variable

Over a real closed field `R` a polynomial `f ∈ R[x]` is nonnegative on `R` if and only if it is
zero or has positive leading coefficient and only real roots of even multiplicity, if and only
if it is a sum of two squares in `R[x]` (synopsis item 15.1). Consequently every sum of squares
in `R[x]`, and in the field of rational functions `R(x)`, is a sum of two squares.

The proof of `(ii) ⇒ (iii)` factors `f` as its leading coefficient times squares of linear
factors and monic irreducible quadratics `(x - c)² + d²`, using that irreducible polynomials
over a real closed field have degree at most two (TauCeti's
`Polynomial.natDegree_le_two_of_irreducible`), and multiplies with the two-square identity
`sq_add_sq_mul_sq_add_sq`. The proof of `(i) ⇒ (ii)` uses TauCeti's sign of a polynomial beyond
a bound (`Polynomial.exists_sign_atTop`) and its sign change at a root of odd multiplicity
(`Polynomial.odd_rootMultiplicity_iff_exists_sign_eval_eq_neg`). For `R(x)`, a sum of squares
`r = p/q` is cleared of denominators to a polynomial `p q D² = (sum of squares)`, and the
criterion `(ii)` passes from `p q D²` to `p q`.

## Main results

* `POLY.Polynomial.tfae_nonneg`: the three equivalent conditions.
* `POLY.Polynomial.exists_eq_sq_add_sq_of_isSumSq`: sums of squares in `R[x]` are sums of two
  squares.
* `POLY.RatFunc.exists_eq_sq_add_sq_of_isSumSq`: the same in `R(x)`.

## References

* M. Marshall, *Positive Polynomials and Sums of Squares*, Proposition 1.2.1, p. 4.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Example 6.4.2, p. 114.
-/

public section

open Polynomial

namespace POLY

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Polynomial

/-- A sum of two squares of polynomials is nonnegative everywhere. -/
theorem nonneg_eval_of_eq_sq_add_sq {f g h : R[X]} (hf : f = g ^ 2 + h ^ 2) (a : R) :
    0 ≤ f.eval a := by
  rw [hf, eval_add, eval_pow, eval_pow]
  positivity

/-- A nonzero polynomial that is nonnegative on an ordered field has positive leading
coefficient. -/
theorem leadingCoeff_pos_of_nonneg {f : R[X]} (hf0 : f ≠ 0) (hf : ∀ a, 0 ≤ f.eval a) :
    0 < f.leadingCoeff := by
  obtain ⟨B, hB⟩ := f.exists_sign_atTop
  have h := hB (B + 1) (by linarith)
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
  rcases (hf (B + 1)).eq_or_lt with h0 | h0
  · rw [← h0, sign_zero] at h
    exact absurd (sign_eq_zero_iff.1 h.symm) hlc
  · rw [sign_pos h0] at h
    exact sign_eq_one_iff.1 h.symm

/-- Every root of a nonzero polynomial that is nonnegative on an ordered field has even
multiplicity. -/
theorem even_rootMultiplicity_of_nonneg {f : R[X]} (hf0 : f ≠ 0) (hf : ∀ a, 0 ≤ f.eval a)
    (a : R) : Even (f.rootMultiplicity a) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd, odd_rootMultiplicity_iff_exists_sign_eval_eq_neg hf0] at hodd
  obtain ⟨l, u, hl, hu, h⟩ := hodd
  obtain ⟨y, hy⟩ := exists_between hu
  have hzero : ∀ x ∈ Set.Ioo l a, f.IsRoot x := fun x hx => by
    have h1 := h x hx y hy
    rcases (hf x).eq_or_lt with hx0 | hx0
    · exact hx0.symm
    · rcases (hf y).eq_or_lt with hy0 | hy0
      · rw [sign_pos hx0, ← hy0, sign_zero, neg_zero] at h1; exact absurd h1 (by decide)
      · rw [sign_pos hx0, sign_pos hy0] at h1; exact absurd h1 (by decide)
  exact hf0 (eq_zero_of_infinite_isRoot f ((Set.Ioo_infinite hl).mono hzero))

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Multiplying two sums of two squares. -/
theorem exists_sq_add_sq_mul {p q : R[X]} (hp : ∃ g h : R[X], p = g ^ 2 + h ^ 2)
    (hq : ∃ g h : R[X], q = g ^ 2 + h ^ 2) : ∃ g h : R[X], p * q = g ^ 2 + h ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨c, d, rfl⟩ := hq
  exact ⟨_, _, sq_add_sq_mul_sq_add_sq⟩

variable [IsRealClosed R]

/-- Over a real closed field, a monic quadratic without roots is a sum of two squares
`(x + b/2)² + (c - b²/4)`. -/
theorem exists_eq_sq_add_sq_of_monic_quadratic {p : R[X]} (hm : p.Monic) (hd : p.natDegree = 2)
    (hroot : ∀ x, ¬ p.IsRoot x) : ∃ u v : R[X], p = u ^ 2 + v ^ 2 := by
  have hp := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hd.le)
  have h2 : p.coeff 2 = 1 := by rw [← hd]; exact hm
  have hx (x : R) : p.eval x = x ^ 2 + p.coeff 1 * x + p.coeff 0 := by rw [hp]; simp [h2]
  set b := p.coeff 1
  set c := p.coeff 0
  obtain ⟨s, hs⟩ : IsSquare (c - b ^ 2 / 4) := by
    refine IsRealClosed.nonneg_iff_isSquare.1 (le_of_not_gt fun hneg => ?_)
    obtain ⟨t, ht⟩ := IsRealClosed.nonneg_iff_isSquare.1 (neg_nonneg.2 hneg.le)
    refine hroot (-b / 2 + t) ?_
    rw [IsRoot.def, hx]
    linear_combination -ht
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  refine ⟨X + C (b / 2), C s, Polynomial.funext fun x => ?_⟩
  simp only [hx, eval_add, eval_pow, eval_X, eval_C]
  linear_combination hs

/-- Over a real closed field, a polynomial with positive leading coefficient whose roots all have
even multiplicity is a sum of two squares: split off the roots, and the irreducible quadratic
factors, and multiply with the two-square identity. -/
theorem exists_eq_sq_add_sq_of_leadingCoeff_pos_of_even (f : R[X]) (hlc : 0 < f.leadingCoeff)
    (hev : ∀ a, Even (f.rootMultiplicity a)) : ∃ g h : R[X], f = g ^ 2 + h ^ 2 := by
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
    obtain ⟨g, h, hgh⟩ := ih q.natDegree (by omega) q (hlcq ▸ hlc) hevq rfl
    refine ⟨(X - C a) ^ j * g, (X - C a) ^ j * h, ?_⟩
    rw [← hfq, hgh, hj]; ring
  push Not at hroot
  by_cases hd0 : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd0, leadingCoeff_C] at hlc
    obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.1 hlc.le
    exact ⟨C s, 0, by rw [eq_C_of_natDegree_eq_zero hd0, hs, C_mul]; ring⟩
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
  refine exists_sq_add_sq_mul (exists_eq_sq_add_sq_of_monic_quadratic hpm
    (by rw [natDegree_mul_C (inv_ne_zero hu), hp2]) fun x hx => hroot x ?_)
    (ih (q * C u).natDegree ?_ _ ?_ (fun a => ?_) rfl)
  · simp [IsRoot.def, hx.eq_zero]
  · rw [← hn, natDegree_mul hpm.ne_zero hq', natDegree_mul_C (inv_ne_zero hu), hp2]; omega
  · rwa [leadingCoeff_mul, hpm.leadingCoeff, one_mul] at hlc
  · rw [rootMultiplicity_eq_zero fun h => hroot a (by simp [IsRoot.def, h.eq_zero])]
    exact ⟨0, rfl⟩


/-- **Nonnegative polynomials in one variable.** For `f ∈ R[x]` over a real closed field the
following are equivalent: (i) `f(a) ≥ 0` for all `a ∈ R`; (ii) `f = 0`, or the leading
coefficient of `f` is positive and every root of `f` in `R` has even multiplicity; (iii)
`f = g² + h²` for some `g, h ∈ R[x]` (Marshall, Proposition 1.2.1, p. 4). -/
theorem tfae_nonneg (f : R[X]) :
    List.TFAE [∀ a, 0 ≤ f.eval a,
      f = 0 ∨ (0 < f.leadingCoeff ∧ ∀ a, Even (f.rootMultiplicity a)),
      ∃ g h : R[X], f = g ^ 2 + h ^ 2] := by
  tfae_have 3 → 1 := fun ⟨g, h, hf⟩ => nonneg_eval_of_eq_sq_add_sq hf
  tfae_have 1 → 2 := fun h => by
    by_cases hf : f = 0
    · exact Or.inl hf
    exact Or.inr ⟨leadingCoeff_pos_of_nonneg hf h, even_rootMultiplicity_of_nonneg hf h⟩
  tfae_have 2 → 3 := fun h => by
    rcases h with rfl | ⟨hlc, hev⟩
    · exact ⟨0, 0, by simp⟩
    · exact exists_eq_sq_add_sq_of_leadingCoeff_pos_of_even f hlc hev
  tfae_finish

/-- Over a real closed field, every sum of squares in `R[x]` is a sum of two squares
(Bochnak–Coste–Roy, Example 6.4.2, p. 114). -/
theorem exists_eq_sq_add_sq_of_isSumSq {f : R[X]} (hf : IsSumSq f) :
    ∃ g h : R[X], f = g ^ 2 + h ^ 2 :=
  (tfae_nonneg f).out 1 3 |>.mp fun a => (IsSumSq.map (evalRingHom a) hf).nonneg

/-- If `F D²` is nonnegative on a real closed field for some `D ≠ 0`, then `F` is a sum of two
squares. -/
theorem exists_eq_sq_add_sq_of_nonneg_mul_sq {F D : R[X]} (hD : D ≠ 0)
    (hS : ∀ a, 0 ≤ (F * D ^ 2).eval a) : ∃ g h : R[X], F = g ^ 2 + h ^ 2 := by
  by_cases hF : F = 0
  · exact ⟨0, 0, by simp [hF]⟩
  have hS0 : F * D ^ 2 ≠ 0 := mul_ne_zero hF (pow_ne_zero 2 hD)
  refine exists_eq_sq_add_sq_of_leadingCoeff_pos_of_even F ?_ fun a => ?_
  · have h := leadingCoeff_pos_of_nonneg hS0 hS
    rw [leadingCoeff_mul, leadingCoeff_pow] at h
    exact pos_of_mul_pos_left h (by positivity)
  · have h := even_rootMultiplicity_of_nonneg hS0 hS a
    rw [rootMultiplicity_mul hS0, sq, rootMultiplicity_mul (mul_ne_zero hD hD)] at h
    exact (Nat.even_add.1 h).2 ⟨_, rfl⟩


end Polynomial

namespace RatFunc

variable [IsRealClosed R]

/-- Over a real closed field, every sum of squares in the field `R(x)` of rational functions is
a sum of two squares (Bochnak–Coste–Roy, Example 6.4.2, p. 114). -/
theorem exists_eq_sq_add_sq_of_isSumSq {r : RatFunc R} (hr : IsSumSq r) :
    ∃ g h : RatFunc R, r = g ^ 2 + h ^ 2 := by
  obtain ⟨k, b, rfl⟩ := IsSumSq.exists_fin hr
  obtain ⟨⟨D, hD⟩, hDb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R[X]) b
  choose P hP using hDb
  set r := ∑ i, b i ^ 2
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hD
  have hd0 := RatFunc.denom_ne_zero r
  have key : r.num * D ^ 2 = r.denom * ∑ i, P i ^ 2 := by
    apply RatFunc.algebraMap_injective R
    have hr := RatFunc.num_div_denom r
    have had : algebraMap R[X] (RatFunc R) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective R)).2 hd0
    rw [div_eq_iff had] at hr
    simp only [map_mul, map_pow, map_sum, hP, Algebra.smul_def, mul_pow,
      ← Finset.mul_sum]
    rw [hr]
    ring
  obtain ⟨g, h, hgh⟩ := Polynomial.exists_eq_sq_add_sq_of_nonneg_mul_sq (F := r.num * r.denom)
    hD0 fun a => by
      have hS : r.num * r.denom * D ^ 2 = r.denom ^ 2 * ∑ i, P i ^ 2 := by
        linear_combination r.denom * key
      rw [hS, eval_mul, eval_pow, ← coe_evalRingHom, map_sum]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => by rw [map_pow]; positivity)
  have had : algebraMap R[X] (RatFunc R) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective R)).2 hd0
  refine ⟨algebraMap _ _ g / algebraMap _ _ r.denom, algebraMap _ _ h / algebraMap _ _ r.denom, ?_⟩
  have := congrArg (algebraMap R[X] (RatFunc R)) hgh
  simp only [map_mul, map_add, map_pow] at this
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [div_pow, div_pow, ← add_div, eq_div_iff (pow_ne_zero 2 had), ← this]
  field_simp

end RatFunc

end POLY
