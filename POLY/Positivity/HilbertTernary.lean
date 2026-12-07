/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Positivity.Homogenize

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import POLY.Positivity.NormForm
import POLY.Positivity.OneVariable

/-!
# Psd ternary quartics with a nontrivial real zero

Over a real closed field `R`, a psd ternary quartic form `f` with a nontrivial zero is a sum of
three squares of quadratic forms (Pfister–Scheiderer, Proposition 2.4). After a linear change
of coordinates the zero is `(1, 0, 0)`; then `f = f₂ x₀² + f₃ x₀ + f₄` with binary forms `fⱼ` in
`x₁, x₂`, and `f₂, f₄, 4 f₂ f₄ - f₃²` are psd. Dehomogenizing the binary forms at `x₂ = 1`
reduces the construction to the univariate statement
`POLY.Polynomial.exists_quartic_decomposition`, and the squares are rehomogenized.

Positive definite forms are treated in `POLY.Positivity.QuarticBad` (over `ℝ`) and
`POLY.Positivity.HilbertTransfer` (over every real closed field).

## Main results

* `POLY.MvPolynomial.exists_sum_three_sq_of_eval_eq_zero`: a psd ternary quartic form with a
  nontrivial real zero is a sum of three squares of quadratic forms.

## References

* A. Pfister, C. Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*,
  J. Algebra 371 (2012), 1–25, Section 2, Proposition 2.4 (arXiv:1009.3144, pp. 6–7).
-/

public section

open MvPolynomial

namespace POLY

namespace MvPolynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Evaluating a substitution: `(aeval T f)(z) = f(T(z))`. -/
private theorem eval_aeval_eq {σ τ : Type*} (z : τ → R) (T : σ → MvPolynomial τ R)
    (f : MvPolynomial σ R) : eval z (aeval T f) = eval (fun j => eval z (T j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Substituting polynomials of degree at most one into a multivariate polynomial gives a
univariate polynomial of degree at most its total degree. -/
private theorem natDegree_aeval_le {σ : Type*} {g : σ → Polynomial R}
    (hg : ∀ i, (g i).natDegree ≤ 1) (c : MvPolynomial σ R) :
    (aeval g c).natDegree ≤ c.totalDegree := by
  conv_lhs => rw [c.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => ?_).trans (le_totalDegree hm)
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))

/-- Two polynomials over an infinite domain that agree wherever the variable `i` is nonzero are
equal. -/
private theorem eq_of_eval_eq_of_ne_zero {σ : Type*} [Infinite R] {P Q : MvPolynomial σ R}
    (i : σ) (h : ∀ x : σ → R, x i ≠ 0 → eval x P = eval x Q) : P = Q := by
  refine mul_left_cancel₀ (X_ne_zero i) (MvPolynomial.funext fun x => ?_)
  by_cases hx : x i = 0
  · simp [hx]
  · simp [h x hx]

/-- The binary form `x₂ᵈ p(x₁/x₂)` in the variables `x₁, x₂` of `R[x₀, x₁, x₂]`. -/
private noncomputable def binaryForm (d : ℕ) (p : Polynomial R) : MvPolynomial (Fin 3) R :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * X 1 ^ k * X 2 ^ (d - k)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem eval_binaryForm {d : ℕ} {p : Polynomial R} (hp : p.natDegree ≤ d)
    {x : Fin 3 → R} (hx : x 2 ≠ 0) : eval x (binaryForm d p) = x 2 ^ d * p.eval (x 1 / x 2) := by
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega), Finset.mul_sum, binaryForm, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hpow : x 2 ^ d = x 2 ^ k * x 2 ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [div_pow, hpow]
  field_simp

/-- A psd polynomial of degree at most three has vanishing cubic coefficient. -/
private theorem coeff_three_eq_zero_of_nonneg {Q : Polynomial R} (hQ : Q.natDegree ≤ 3)
    (h : ∀ w, 0 ≤ Q.eval w) : Q.coeff 3 = 0 := by
  by_contra h3
  have hd : Q.natDegree = 3 := le_antisymm hQ (Polynomial.le_natDegree_of_ne_zero h3)
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at h3
  have h1 := POLY.Polynomial.leadingCoeff_pos_of_nonneg hQ0 h
  have hdeg : (Q.comp (-Polynomial.X)).natDegree = 3 := by
    rw [Polynomial.natDegree_comp, hd, Polynomial.natDegree_neg, Polynomial.natDegree_X]
  have hQ'0 : Q.comp (-Polynomial.X) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have h2 := POLY.Polynomial.leadingCoeff_pos_of_nonneg hQ'0 fun w => by
    rw [Polynomial.eval_comp]; exact h _
  rw [Polynomial.leadingCoeff_comp (by simp), hd] at h2
  simp only [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X] at h2
  linarith

/-- A psd ternary quartic vanishing at `(1, 0, 0)` is quadratic in `x₀`: its value at
`(w, s)` is `c₂(s) w² + c₁(s) w + c₀(s)` with `cⱼ` the coefficients of `x₀ʲ`. -/
private theorem eval_cons_eq_quadratic {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 4)
    (hpsd : PosSemidef f) (h0 : eval ![1, 0, 0] f = 0) (w : R) (s : Fin 2 → R) :
    eval (Fin.cons w s) f = eval s ((finSuccEquiv R 2 f).coeff 2) * w ^ 2 +
      eval s ((finSuccEquiv R 2 f).coeff 1) * w + eval s ((finSuccEquiv R 2 f).coeff 0) := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  set F := finSuccEquiv R 2 f
  set Q := fun s : Fin 2 → R => F.map (eval s)
  have hev (w : R) (s : Fin 2 → R) : eval (Fin.cons w s) f = (Q s).eval w :=
    eval_eq_eval_mv_eval' s w f
  have hdegF : F.natDegree ≤ 4 := by
    rw [natDegree_finSuccEquiv]; exact (degreeOf_le_totalDegree f 0).trans hf.totalDegree_le
  have hdegQ (s : Fin 2 → R) : (Q s).natDegree ≤ 4 :=
    (Polynomial.natDegree_map_le).trans hdegF
  -- the coefficient of `x₀⁴` vanishes
  have hc4 (s : Fin 2 → R) : eval s (F.coeff 4) = 0 := by
    have hs : eval s (F.coeff 4) = eval (0 : Fin 2 → R) (F.coeff 4) := by
      have := (hf.finSuccEquiv_coeff_isHomogeneous 4 0 rfl).eval_smul 0 s
      rwa [zero_smul, pow_zero, one_mul, eq_comm] at this
    have hQ0 : Q 0 = 0 := Polynomial.funext fun w => by
      rw [← hev, Polynomial.eval_zero]
      have hw : (Fin.cons w 0 : Fin 3 → R) = w • ![1, 0, 0] := by
        ext j; fin_cases j <;> simp; rfl
      rw [hw, hf.eval_smul, h0, mul_zero]
    rw [hs, ← Polynomial.coeff_map]
    exact (congrArg (fun P : Polynomial R => P.coeff 4) hQ0).trans (Polynomial.coeff_zero 4)
  -- the coefficient of `x₀³` vanishes
  have hdeg3 (s : Fin 2 → R) : (Q s).natDegree ≤ 3 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rcases (Nat.succ_le_of_lt hN).eq_or_lt with h4 | h4
    · rw [← h4, Polynomial.coeff_map]; exact hc4 s
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hdegQ s).trans_lt h4)
  have hc3 : eval s (F.coeff 3) = 0 := by
    rw [← Polynomial.coeff_map]
    exact coeff_three_eq_zero_of_nonneg (hdeg3 s) fun w => (hev w s) ▸ hpsd.nonneg _
  rw [hev, Polynomial.eval_eq_sum_range' (n := 4) (by have := hdeg3 s; omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_map, hc3, Q]
  ring

/-- A psd ternary quartic form vanishing at `(1, 0, 0)` is a sum of three squares (the case of
Pfister–Scheiderer, Proposition 2.4, with the zero at `(1, 0, 0)`). -/
private theorem exists_sum_three_sq_of_eval_basis_eq_zero {f : MvPolynomial (Fin 3) R}
    [IsRealClosed R] (hf : f.IsHomogeneous 4) (hpsd : PosSemidef f)
    (h0 : eval ![1, 0, 0] f = 0) : ∃ g : Fin 3 → MvPolynomial (Fin 3) R, f = ∑ i, g i ^ 2 := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  have hQ := eval_cons_eq_quadratic hf hpsd h0
  set F := finSuccEquiv R 2 f
  -- dehomogenization of the binary coefficients at `x₂ = 1`
  set D : MvPolynomial (Fin 2) R → Polynomial R :=
    fun c => aeval (fun i : Fin 2 => ![(Polynomial.X : Polynomial R), 1] i) c
  have hD (c : MvPolynomial (Fin 2) R) (t : R) : (D c).eval t = eval ![t, 1] c := by
    have hfun : (fun o : Fin 2 => Polynomial.eval t (![(Polynomial.X : Polynomial R), 1] o)) =
        ![t, 1] := by
      funext i; fin_cases i <;> simp
    rw [Polynomial.eval_aeval_mvPolynomial, hfun]
  have hDdeg (j : ℕ) (hj : j ≤ 4) : (D (F.coeff j)).natDegree ≤ 4 - j :=
    (natDegree_aeval_le (fun i => by fin_cases i <;> simp) _).trans
      (hf.finSuccEquiv_coeff_isHomogeneous j (4 - j) (by omega)).totalDegree_le
  -- the pointwise inequalities from the quadratic in `x₀`
  have hquad (s : Fin 2 → R) : 0 ≤ eval s (F.coeff 2) ∧ 0 ≤ eval s (F.coeff 0) ∧
      eval s (F.coeff 1) ^ 2 ≤ 4 * eval s (F.coeff 2) * eval s (F.coeff 0) := by
    have hnn (w : R) := (hQ w s) ▸ hpsd.nonneg (Fin.cons w s)
    have hdisc := discrim_le_zero (a := eval s (F.coeff 2)) (b := eval s (F.coeff 1))
      (c := eval s (F.coeff 0)) fun w => by rw [← sq]; exact hnn w
    rw [discrim] at hdisc
    have h0' := hnn 0
    have h1' := hnn 1
    simp only [zero_pow two_ne_zero, mul_zero, add_zero, zero_add, one_pow, mul_one] at h0' h1'
    refine ⟨?_, h0', by linarith⟩
    by_contra! hneg
    have hm1 := hnn (-1)
    simp only [even_two, Even.neg_pow, one_pow, mul_one, mul_neg] at hm1
    have he0 : 0 < eval s (F.coeff 0) := by linarith
    nlinarith [mul_neg_of_neg_of_pos hneg he0, sq_nonneg (eval s (F.coeff 1))]
  obtain ⟨l₁, l₂, h₁, h₂, ξ, hl, h3, h4⟩ :=
    POLY.Polynomial.exists_quartic_decomposition (p₂ := D (F.coeff 2)) (p₃ := D (F.coeff 1))
      (p₄ := D (F.coeff 0)) (hDdeg 2 (by omega))
      (fun t => by rw [hD]; exact (hquad _).1) (fun t => by rw [hD]; exact (hquad _).2.1)
      (fun t => by simp only [hD]; exact (hquad _).2.2)
  -- degree bounds for the univariate pieces
  have hb1 (i : Fin 2) : (![l₁, l₂] i).natDegree ≤ 1 :=
    POLY.Polynomial.natDegree_le_of_sum_sq_eq (s := Finset.univ) (g := ![l₁, l₂])
      (by simpa [Fin.sum_univ_two] using hl) (by simpa using hDdeg 2 (by omega))
      (Finset.mem_univ i)
  have hb2 (i : Fin 3) : (![ξ, h₁, h₂] i).natDegree ≤ 2 :=
    POLY.Polynomial.natDegree_le_of_sum_sq_eq (s := Finset.univ) (g := ![ξ, h₁, h₂])
      (by simpa [Fin.sum_univ_three] using h4) (by simpa using hDdeg 0 (by omega))
      (Finset.mem_univ i)
  have dl₁ : l₁.natDegree ≤ 1 := by simpa using hb1 0
  have dl₂ : l₂.natDegree ≤ 1 := by simpa using hb1 1
  have dξ : ξ.natDegree ≤ 2 := by simpa using hb2 0
  have dh₁ : h₁.natDegree ≤ 2 := by simpa using hb2 1
  have dh₂ : h₂.natDegree ≤ 2 := by simpa using hb2 2
  refine ⟨![binaryForm 2 ξ, binaryForm 2 h₁ + X 0 * binaryForm 1 l₁,
    binaryForm 2 h₂ + X 0 * binaryForm 1 l₂], eq_of_eval_eq_of_ne_zero 2 fun x hx => ?_⟩
  -- the coefficients of `f` at `x` in terms of the dehomogenized ones at `t = x₁ / x₂`
  have htail : Fin.tail x = x 2 • ![x 1 / x 2, 1] := by
    funext i; fin_cases i <;> simp [Fin.tail]; field_simp
  have hc (j : ℕ) (hj : j ≤ 4) :
      eval (Fin.tail x) (F.coeff j) = x 2 ^ (4 - j) * (D (F.coeff j)).eval (x 1 / x 2) := by
    rw [htail, (hf.finSuccEquiv_coeff_isHomogeneous j (4 - j) (by omega)).eval_smul, hD]
  have e1 := congrArg (Polynomial.eval (x 1 / x 2)) hl
  have e3 := congrArg (Polynomial.eval (x 1 / x 2)) h3
  have e4 := congrArg (Polynomial.eval (x 1 / x 2)) h4
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat] at e1 e3 e4
  conv_lhs => rw [← Fin.cons_self_tail x, hQ, hc 2 (by omega), hc 1 (by omega), hc 0 (by omega)]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_pow, map_mul, eval_X]
  rw [eval_binaryForm dξ hx, eval_binaryForm dh₁ hx, eval_binaryForm dh₂ hx,
    eval_binaryForm dl₁ hx, eval_binaryForm dl₂ hx]
  norm_num
  linear_combination (-(x 2 ^ 4)) * e4 - x 0 * x 2 ^ 3 * e3 - x 0 ^ 2 * x 2 ^ 2 * e1

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A representation as a sum of squares after a linear substitution `T` with inverse `T'`
gives one before. -/
private theorem eq_sum_sq_of_aeval_eq_sum_sq [Infinite R] {f : MvPolynomial (Fin 3) R}
    {T T' : Fin 3 → MvPolynomial (Fin 3) R}
    (hT : ∀ y : Fin 3 → R, (fun j => eval (fun k => eval y (T' k)) (T j)) = y)
    {g : Fin 3 → MvPolynomial (Fin 3) R} (hg : aeval T f = ∑ i, g i ^ 2) :
    f = ∑ i, aeval T' (g i) ^ 2 := by
  refine MvPolynomial.funext fun y => ?_
  have := congrArg (eval fun k => eval y (T' k)) hg
  rw [eval_aeval_eq, hT] at this
  simp only [this, map_sum, map_pow, eval_aeval_eq]

/-- **Psd ternary quartics with a real zero.** Over a real closed field, a psd ternary quartic
form with a nontrivial zero is a sum of three squares of quadratic forms (Pfister–Scheiderer,
Proposition 2.4). -/
theorem exists_sum_three_sq_of_eval_eq_zero [IsRealClosed R] {f : MvPolynomial (Fin 3) R}
    (hf : f ∈ psdForms (Fin 3) R 4) {v : Fin 3 → R} (hv : v ≠ 0) (h0 : eval v f = 0) :
    ∃ g : Fin 3 → MvPolynomial (Fin 3) R, (∀ i, (g i).IsHomogeneous 2) ∧ f = ∑ i, g i ^ 2 := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨hhom, hpsd⟩ := mem_psdForms.1 hf
  suffices ∃ g : Fin 3 → MvPolynomial (Fin 3) R, f = ∑ i, g i ^ 2 by
    obtain ⟨g, hg⟩ := this
    exact ⟨g, fun i => isHomogeneous_of_eq_sum_sq hhom hg i, hg⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  replace hi : v i ≠ 0 := hi
  set σ := Equiv.swap (0 : Fin 3) i
  have hσ0 (k : Fin 3) : σ k = 0 ↔ k = i := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  -- the substitution `z ↦ z₀ v + Σ_{j ≠ 0} z_j e_{σ j}` and its inverse
  set T : Fin 3 → MvPolynomial (Fin 3) R :=
    fun k => C (v k) * X 0 + if k = i then 0 else X (σ k)
  set T' : Fin 3 → MvPolynomial (Fin 3) R :=
    fun m => if m = 0 then C (v i)⁻¹ * X i else X (σ m) - C (v (σ m) / v i) * X i
  have hT : ∀ y : Fin 3 → R, (fun j => eval (fun k => eval y (T' k)) (T j)) = y := by
    intro y; funext k
    by_cases hk : k = i
    · subst hk; simp [T, T']; field_simp
    · have hk' : σ k ≠ 0 := fun h => hk ((hσ0 k).1 h)
      simp only [T, T', hk, hk', ↓reduceIte, eval_add, eval_mul, eval_C, eval_X,
        map_sub, Equiv.swap_apply_self, σ]
      field_simp
      ring
  have hThom : (aeval T f).IsHomogeneous 4 := by
    have := hhom.aeval T fun k => by
      by_cases hk : k = i
      · simpa [T, hk] using isHomogeneous_C_mul_X (v k) (0 : Fin 3)
      · simpa [T, hk] using (isHomogeneous_C_mul_X (v k) (0 : Fin 3)).add (isHomogeneous_X R _)
    simpa using this
  have hTpsd : PosSemidef (aeval T f) := posSemidef_iff.2 fun z => by
    rw [eval_aeval_eq]; exact hpsd.nonneg _
  have hv' : (fun k => eval ![1, 0, 0] (T k)) = v := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [T]
    · have hk' : σ k ≠ 0 := fun h => hk ((hσ0 k).1 h)
      obtain ⟨m, hm⟩ : ∃ m : Fin 2, σ k = m.succ := ⟨(σ k).pred hk', by simp⟩
      simp only [T, hk, hm, ↓reduceIte, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_succ, mul_one]
      rw [show (![0, 0] : Fin 2 → R) m = 0 by fin_cases m <;> rfl, add_zero]
  have hT0 : eval ![1, 0, 0] (aeval T f) = 0 := by rw [eval_aeval_eq, hv', h0]
  obtain ⟨g, hg⟩ := exists_sum_three_sq_of_eval_basis_eq_zero hThom hTpsd hT0
  exact ⟨_, eq_sum_sq_of_aeval_eq_sum_sq hT hg⟩

end MvPolynomial

end POLY
