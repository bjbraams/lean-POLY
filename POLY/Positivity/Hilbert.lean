/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import POLY.Positivity.Basic

/-!
# Hilbert's theorem on psd forms and psd forms that are not sums of squares

Let `R` be a real closed field. Hilbert's theorem (1888, synopsis item 15.2) states that every
psd form of even degree `d` in `n` variables is a sum of squares exactly when `n ≤ 2`, or
`d = 2`, or `(n, d) = (3, 4)`; over `ℝ` a psd ternary quartic is even a sum of three squares of
quadratic forms. Homogenization `x₀ᵈ f(x/x₀)` transfers psd and sos between polynomials of
degree at most `d` in `n - 1` variables and forms of degree `d` in `n` variables, which gives
the corresponding statement for polynomials.

The explicit examples of psd forms that are not sums of squares (synopsis item 15.3) are the
Motzkin polynomial `1 + x⁴y² + x²y⁴ - 3x²y²` and its homogenization, Robinson's form and the
Choi–Lam form; multiplying them by even powers of a variable gives elements of
`P_{n,d} \ Σ_{n,d}` for all `n ≥ 3, d ≥ 6` and all `n ≥ 4, d ≥ 4`. The statements about these
examples hold over every ordered field.

## Main definitions

* `POLY.MvPolynomial.homogenize d f`: the homogenization `x₀ᵈ f(x/x₀)`, with the new variable
  `x₀ = X none`.
* `POLY.MvPolynomial.motzkin`, `POLY.MvPolynomial.motzkinForm`, `POLY.MvPolynomial.robinsonForm`,
  `POLY.MvPolynomial.choiLamForm`.

## Main results

* `POLY.MvPolynomial.psdForms_eq_sosForms_iff`: Hilbert's theorem.
* `POLY.MvPolynomial.exists_isHomogeneous_sum_sq_of_isSumSq`: an sos form of degree `d` is a sum
  of squares of forms of degree `d/2`.
* `POLY.MvPolynomial.exists_ternary_quartic_eq_sum_three_sq`: psd ternary quartics over `ℝ`.
* `POLY.MvPolynomial.posSemidef_homogenize_iff`, `POLY.MvPolynomial.isSumSq_homogenize_iff`,
  `POLY.MvPolynomial.forall_posSemidef_isSumSq_iff`: the dehomogenized form.
* `POLY.MvPolynomial.not_isSumSq_motzkin`, `POLY.MvPolynomial.motzkin_mul_sq_eq` and the
  statements on `motzkinForm`, `robinsonForm` and `choiLamForm`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Notation 6.3.1 and Remark 6.3.2,
  p. 111, Propositions 6.3.3 and 6.3.4, pp. 111–113, Proposition 6.3.6, pp. 113–114,
  Theorem 6.3.7, p. 114.
* M. Marshall, *Positive Polynomials and Sums of Squares*, Proposition 1.2.2 and
  Remarks 1.2.3, pp. 5–6, Proposition 1.2.4, p. 7, Theorem 1.2.6, pp. 7–8.
* V. V. Prasolov, *Polynomials*, Theorem 7.1.8, p. 253, Examples 7.1.1 and 7.1.2, pp. 244–245.
-/

public section

open MvPolynomial

namespace POLY

namespace MvPolynomial

variable {σ R : Type*}

section Homogenize

variable [CommSemiring R]

/-- The *homogenization* of `f ∈ R[x₁, …, xₙ]` in degree `d`: the polynomial
`x₀ᵈ f(x₁/x₀, …, xₙ/x₀) ∈ R[x₀, x₁, …, xₙ]`, where the new variable `x₀` is `X none` and `xᵢ`
is `X (some i)`. Each monomial `xᵐ` of `f` becomes `x₀^(d - |m|) xᵐ`; for `totalDegree f ≤ d`
the result is a form of degree `d`. -/
noncomputable def homogenize (d : ℕ) (f : MvPolynomial σ R) : MvPolynomial (Option σ) R :=
  ∑ m ∈ f.support,
    monomial (Finsupp.single none (d - m.degree) + m.mapDomain some) (f.coeff m)

theorem homogenize_def (d : ℕ) (f : MvPolynomial σ R) :
    homogenize d f = ∑ m ∈ f.support,
      monomial (Finsupp.single none (d - m.degree) + m.mapDomain some) (f.coeff m) :=
  (rfl)

/-- The homogenization of a polynomial of total degree at most `d` is a form of degree `d`. -/
theorem isHomogeneous_homogenize {d : ℕ} {f : MvPolynomial σ R} (hf : f.totalDegree ≤ d) :
    (homogenize d f).IsHomogeneous d := by
  rw [homogenize_def]
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  have hm : m.degree ≤ d := (le_totalDegree hm).trans hf
  rw [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain]
  omega

end Homogenize

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Homogenization preserves psd in even degree.** For `d` even and `totalDegree f ≤ d`, the
homogenization `x₀ᵈ f(x/x₀)` is psd if and only if `f` is (Marshall, Proposition 1.2.4, p. 7). -/
theorem posSemidef_homogenize_iff {d : ℕ} (hd : Even d) {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ d) : PosSemidef (homogenize d f) ↔ PosSemidef f := by
  sorry

/-- **Homogenization preserves sums of squares in even degree.** For `d` even and
`totalDegree f ≤ d`, the homogenization `x₀ᵈ f(x/x₀)` is a sum of squares if and only if `f` is
(Marshall, Proposition 1.2.4, p. 7). -/
theorem isSumSq_homogenize_iff {d : ℕ} (hd : Even d) {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ d) : IsSumSq (homogenize d f) ↔ IsSumSq f := by
  sorry

/-- **Sums of squares of forms.** A form of degree `d` over an ordered field that is a sum of
squares of polynomials is a sum of squares of forms of degree `d / 2` (Bochnak–Coste–Roy,
Remark 6.3.2, p. 111). For odd `d` such a form is zero and the list is empty. -/
theorem exists_isHomogeneous_sum_sq_of_isSumSq {d : ℕ} {f : MvPolynomial σ R}
    (hhom : f.IsHomogeneous d) (hf : IsSumSq f) :
    ∃ l : List (MvPolynomial σ R), (∀ g ∈ l, g.IsHomogeneous (d / 2)) ∧
      f = (l.map (· ^ 2)).sum := by
  sorry

end OrderedField

section Hilbert

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Hilbert's theorem on psd forms.** Over a real closed field, for `n ≥ 1` and even `d ≥ 2`,
every psd form of degree `d` in `n` variables is a sum of squares if and only if `n ≤ 2`, or
`d = 2`, or `n = 3` and `d = 4` (Bochnak–Coste–Roy, Theorem 6.3.7, p. 114; Marshall,
Theorem 1.2.6, pp. 7–8). -/
theorem psdForms_eq_sosForms_iff {n d : ℕ} (hn : 1 ≤ n) (hd : Even d) (hd₂ : 2 ≤ d) :
    psdForms (Fin n) R d = sosForms (Fin n) R d ↔ n ≤ 2 ∨ d = 2 ∨ (n = 3 ∧ d = 4) := by
  sorry

/-- **Hilbert's theorem for polynomials.** Over a real closed field, for even `d ≥ 2`, every
psd polynomial of total degree at most `d` in `m` variables is a sum of squares if and only if
`m ≤ 1`, or `d = 2`, or `m = 2` and `d = 4` (Marshall, Theorem 1.2.6, pp. 7–8, with
Proposition 1.2.4, p. 7). -/
theorem forall_posSemidef_isSumSq_iff {m d : ℕ} (hd : Even d) (hd₂ : 2 ≤ d) :
    (∀ f : MvPolynomial (Fin m) R, f.totalDegree ≤ d → PosSemidef f → IsSumSq f) ↔
      m ≤ 1 ∨ d = 2 ∨ (m = 2 ∧ d = 4) := by
  sorry

end Hilbert

/-- **Hilbert's theorem on ternary quartics.** Every psd ternary quartic form over `ℝ` is a sum
of three squares of quadratic forms (Prasolov, Theorem 7.1.8, p. 253). -/
theorem exists_ternary_quartic_eq_sum_three_sq {f : MvPolynomial (Fin 3) ℝ}
    (hf : f ∈ psdForms (Fin 3) ℝ 4) :
    ∃ g : Fin 3 → MvPolynomial (Fin 3) ℝ, (∀ i, (g i).IsHomogeneous 2) ∧ f = ∑ i, g i ^ 2 := by
  sorry

section Examples

variable [CommRing R]

variable (R) in
/-- The *Motzkin polynomial* `M(x, y) = 1 + x⁴y² + x²y⁴ - 3x²y²`, with `x = X 0`, `y = X 1`. -/
noncomputable def motzkin : MvPolynomial (Fin 2) R :=
  1 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2

theorem motzkin_def :
    motzkin R = 1 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 :=
  (rfl)

variable (R) in
/-- The *Motzkin form* `z⁶ + x⁴y² + x²y⁴ - 3x²y²z²`, the homogenization of the Motzkin
polynomial, with `x = X 0`, `y = X 1`, `z = X 2`. -/
noncomputable def motzkinForm : MvPolynomial (Fin 3) R :=
  X 2 ^ 6 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2

theorem motzkinForm_def :
    motzkinForm R =
      X 2 ^ 6 + X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 :=
  (rfl)

variable (R) in
/-- *Robinson's form* `x⁶ + y⁶ + z⁶ - (x⁴y² + x²y⁴ + x⁴z² + x²z⁴ + y⁴z² + y²z⁴) + 3x²y²z²`, with
`x = X 0`, `y = X 1`, `z = X 2`. -/
noncomputable def robinsonForm : MvPolynomial (Fin 3) R :=
  X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 -
    (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 4 +
      X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) +
    3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2

theorem robinsonForm_def :
    robinsonForm R = X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 -
      (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 4 +
        X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) +
      3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 :=
  (rfl)

variable (R) in
/-- The *Choi–Lam form* `w⁴ + x²y² + y²z² + z²x² - 4xyzw`, with `w = X 0`, `x = X 1`,
`y = X 2`, `z = X 3`. -/
noncomputable def choiLamForm : MvPolynomial (Fin 4) R :=
  X 0 ^ 4 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 2 + X 3 ^ 2 * X 1 ^ 2 -
    4 * X 1 * X 2 * X 3 * X 0

theorem choiLamForm_def :
    choiLamForm R = X 0 ^ 4 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 2 + X 3 ^ 2 * X 1 ^ 2 -
      4 * X 1 * X 2 * X 3 * X 0 :=
  (rfl)

/-- **The Motzkin polynomial as a sum of squares of rational functions.** The polynomial
identity `M (x² + y²)² = x²y²(x² + y² + 1)(x² + y² - 2)² + (x² - y²)²`, which exhibits `M` as a
sum of four squares in `R(x, y)` (Marshall, Remarks 1.2.3, p. 6). -/
theorem motzkin_mul_sq_eq :
    motzkin R * (X 0 ^ 2 + X 1 ^ 2) ^ 2 =
      X 0 ^ 2 * X 1 ^ 2 * (X 0 ^ 2 + X 1 ^ 2 + 1) * (X 0 ^ 2 + X 1 ^ 2 - 2) ^ 2 +
        (X 0 ^ 2 - X 1 ^ 2) ^ 2 := by
  rw [motzkin_def]
  ring

/-- The Motzkin polynomial vanishes at the four points `(±1, ±1)` (Marshall, Remarks 1.2.3,
p. 5). -/
theorem eval_motzkin_eq_zero {a : Fin 2 → R} (h₀ : a 0 ^ 2 = 1) (h₁ : a 1 ^ 2 = 1) :
    eval a (motzkin R) = 0 := by
  have h₀' : a 0 ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h₀, one_pow]
  have h₁' : a 1 ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h₁, one_pow]
  simp only [motzkin_def, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, eval_X, h₀,
    h₁, h₀', h₁']
  norm_num

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The Motzkin polynomial is psd, by the inequality of arithmetic and geometric means applied
to `1, x⁴y², x²y⁴` (Marshall, Proposition 1.2.2, p. 5). -/
theorem posSemidef_motzkin : PosSemidef (motzkin R) := by
  rw [posSemidef_iff]
  intro a
  have key := congrArg (eval a) (motzkin_mul_sq_eq (R := R))
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, eval_X] at key
  rcases (add_nonneg (sq_nonneg (a 0)) (sq_nonneg (a 1))).eq_or_lt with h | h
  · have hx : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have hy : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    simp [motzkin_def, hx, hy]
  · have hr : 0 ≤ eval a (motzkin R) * (a 0 ^ 2 + a 1 ^ 2) ^ 2 := by
      rw [key]
      have : 0 ≤ a 0 ^ 2 + a 1 ^ 2 + 1 := by positivity
      positivity
    exact nonneg_of_mul_nonneg_left hr (by positivity)

/-- **The Motzkin polynomial is not a sum of squares** in `R[x, y]` over an ordered field
(Marshall, Proposition 1.2.2, p. 5). -/
theorem not_isSumSq_motzkin : ¬ IsSumSq (motzkin R) := by
  sorry

/-- The Motzkin form is a psd ternary sextic that is not a sum of squares:
it lies in `P_{3,6} \ Σ_{3,6}` (Bochnak–Coste–Roy, Proposition 6.3.6, pp. 113–114). -/
theorem motzkinForm_mem_psdForms_diff_sosForms :
    motzkinForm R ∈ psdForms (Fin 3) R 6 \ sosForms (Fin 3) R 6 := by
  sorry

/-- Robinson's form is a psd ternary sextic that is not a sum of squares: it lies in
`P_{3,6} \ Σ_{3,6}` (Marshall, Remarks 1.2.3, pp. 5–6; Prasolov, Example 7.1.2,
pp. 244–245). -/
theorem robinsonForm_mem_psdForms_diff_sosForms :
    robinsonForm R ∈ psdForms (Fin 3) R 6 \ sosForms (Fin 3) R 6 := by
  sorry

/-- The Choi–Lam form is a psd quaternary quartic that is not a sum of squares: it lies in
`P_{4,4} \ Σ_{4,4}` (Bochnak–Coste–Roy, Proposition 6.3.6, pp. 113–114). -/
theorem choiLamForm_mem_psdForms_diff_sosForms :
    choiLamForm R ∈ psdForms (Fin 4) R 4 \ sosForms (Fin 4) R 4 := by
  sorry

/-- For `n ≥ 3` and even `d ≥ 6`, the Motzkin form regarded as a form in `n` variables and
multiplied by `x^(d - 6)` lies in `P_{n,d} \ Σ_{n,d}` (Bochnak–Coste–Roy, Proposition 6.3.6,
pp. 113–114; Marshall, Theorem 1.2.6, pp. 7–8). -/
theorem pow_mul_rename_motzkinForm_mem {n d : ℕ} (hn : 3 ≤ n) (hd : Even d) (hd₆ : 6 ≤ d) :
    X (Fin.castLE hn 0) ^ (d - 6) * rename (Fin.castLE hn) (motzkinForm R) ∈
      psdForms (Fin n) R d \ sosForms (Fin n) R d := by
  sorry

/-- For `n ≥ 4` and even `d ≥ 4`, the Choi–Lam form regarded as a form in `n` variables and
multiplied by `w^(d - 4)` lies in `P_{n,d} \ Σ_{n,d}` (Bochnak–Coste–Roy, Proposition 6.3.6,
pp. 113–114; Marshall, Theorem 1.2.6, pp. 7–8). -/
theorem pow_mul_rename_choiLamForm_mem {n d : ℕ} (hn : 4 ≤ n) (hd : Even d) (hd₄ : 4 ≤ d) :
    X (Fin.castLE hn 0) ^ (d - 4) * rename (Fin.castLE hn) (choiLamForm R) ∈
      psdForms (Fin n) R d \ sosForms (Fin n) R d := by
  sorry

end Examples

end MvPolynomial

end POLY
