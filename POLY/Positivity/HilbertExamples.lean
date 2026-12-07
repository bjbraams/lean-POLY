/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Positivity.Basic
public import POLY.Positivity.SumSqWeight

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Psd forms that are not sums of squares

The explicit examples of psd forms that are not sums of squares (synopsis item 15.3) are the
Motzkin polynomial `1 + x⁴y² + x²y⁴ - 3x²y²` and its homogenization, Robinson's form and the
Choi–Lam form; multiplying them by even powers of a variable gives elements of
`P_{n,d} \ Σ_{n,d}` for all `n ≥ 3, d ≥ 6` and all `n ≥ 4, d ≥ 4`. The statements hold over
every ordered field. The examples are shown not to be sums of squares by the Newton polytope
argument of `POLY.Positivity.SumSqWeight`.

## Main definitions

* `POLY.MvPolynomial.motzkin`, `POLY.MvPolynomial.motzkinForm`, `POLY.MvPolynomial.robinsonForm`,
  `POLY.MvPolynomial.choiLamForm`.

## Main results

* `POLY.MvPolynomial.not_isSumSq_motzkin`, `POLY.MvPolynomial.motzkin_mul_sq_eq` and the
  statements on `motzkinForm`, `robinsonForm` and `choiLamForm`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Proposition 6.3.6, pp. 113–114.
* M. Marshall, *Positive Polynomials and Sums of Squares*, Proposition 1.2.2 and
  Remarks 1.2.3, pp. 5–6, Theorem 1.2.6, pp. 7–8.
* V. V. Prasolov, *Polynomials*, Examples 7.1.1 and 7.1.2, pp. 244–245.
-/

public section

open MvPolynomial Finsupp

namespace POLY

namespace MvPolynomial

variable {σ R : Type*}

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

/-- The Motzkin polynomial as a combination of monomials. -/
theorem motzkin_eq_monomials : motzkin R = monomial 0 1 + monomial (single 0 4 + single 1 2) 1 +
    monomial (single 0 2 + single 1 4) 1 - monomial (single 0 2 + single 1 2) 3 := by
  simp only [motzkin_def, X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← C_apply, map_one,
    ← map_ofNat C 3, C_mul_monomial]

/-- The Motzkin form is a form of degree `6`. -/
theorem isHomogeneous_motzkinForm : (motzkinForm R).IsHomogeneous 6 := by
  rw [motzkinForm_def, ← map_ofNat C 3]
  exact (((isHomogeneous_X_pow 2 6).add
    ((isHomogeneous_X_pow 0 4).mul (isHomogeneous_X_pow 1 2))).add
    ((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X_pow 1 4))).sub
    ((((isHomogeneous_C _ 3).mul (isHomogeneous_X_pow 0 2)).mul (isHomogeneous_X_pow 1 2)).mul
      (isHomogeneous_X_pow 2 2))

/-- The Choi–Lam form is a form of degree `4`. -/
theorem isHomogeneous_choiLamForm : (choiLamForm R).IsHomogeneous 4 := by
  rw [choiLamForm_def, ← map_ofNat C 4]
  exact ((((isHomogeneous_X_pow 0 4).add
    ((isHomogeneous_X_pow 1 2).mul (isHomogeneous_X_pow 2 2))).add
    ((isHomogeneous_X_pow 2 2).mul (isHomogeneous_X_pow 3 2))).add
    ((isHomogeneous_X_pow 3 2).mul (isHomogeneous_X_pow 1 2))).sub
    (((((isHomogeneous_C _ 4).mul (isHomogeneous_X _ 1)).mul (isHomogeneous_X _ 2)).mul
      (isHomogeneous_X _ 3)).mul (isHomogeneous_X _ 0))

/-- The dehomogenized Choi–Lam polynomial as a combination of monomials. -/
theorem choiLamDehom_eq_monomials (x y z : σ) :
    (1 + X x ^ 2 * X y ^ 2 + X y ^ 2 * X z ^ 2 + X z ^ 2 * X x ^ 2 - 4 * X x * X y * X z :
      MvPolynomial σ R) = monomial 0 1 + monomial (single x 2 + single y 2) 1 +
      monomial (single y 2 + single z 2) 1 + monomial (single z 2 + single x 2) 1 -
      monomial (single x 1 + single y 1 + single z 1) 4 := by
  simp only [X, monomial_pow, monomial_mul_monomial, one_pow, mul_one, smul_single,
    smul_eq_mul, ← map_ofNat C 4, C_mul_monomial, ← C_apply, map_one]

/-- The dehomogenized Choi–Lam polynomial has total degree at most `4`. -/
theorem totalDegree_choiLamDehom_le (x y z : σ) :
    (1 + X x ^ 2 * X y ^ 2 + X y ^ 2 * X z ^ 2 + X z ^ 2 * X x ^ 2 - 4 * X x * X y * X z :
      MvPolynomial σ R).totalDegree ≤ 4 := by
  rw [choiLamDehom_eq_monomials]
  refine totalDegree_le_of_weightLE ((((weightLE_monomial _ ?_).add (weightLE_monomial _ ?_)).add
    (weightLE_monomial _ ?_)).add (weightLE_monomial _ ?_) |>.sub (weightLE_monomial _ ?_)) <;>
    simp [weight_single]

/-- The Motzkin polynomial has total degree at most `6`. -/
theorem totalDegree_motzkin_le : (motzkin R).totalDegree ≤ 6 := by
  rw [motzkin_eq_monomials]
  refine totalDegree_le_of_weightLE ((((weightLE_monomial _ ?_).add (weightLE_monomial _ ?_)).add
    (weightLE_monomial _ ?_)).sub (weightLE_monomial _ ?_)) <;> simp [weight_single]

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
  have hW (w : Fin 2 → ℤ) (B : ℤ) (h0 : 0 ≤ B) (h1 : 4 * w 0 + 2 * w 1 ≤ B)
      (h2 : 2 * w 0 + 4 * w 1 ≤ B) (h3 : 2 * w 0 + 2 * w 1 ≤ B) : WeightLE w B (motzkin R) := by
    rw [motzkin_eq_monomials]
    refine (((weightLE_monomial _ ?_).add (weightLE_monomial _ ?_)).add
      (weightLE_monomial _ ?_)).sub (weightLE_monomial _ ?_) <;>
      simpa [weight_single] using by assumption
  refine not_isSumSq_of_coeff_neg (m := single 0 2 + single 1 2) ?_
    fun k g hfg i p q hp hq hpq => ?_
  · rw [motzkin_eq_monomials]
    simp [coeff_monomial, coeff_one, Finsupp.ext_iff, Fin.forall_fin_two]
  have key (w : Fin 2 → ℤ) (B : ℤ) (hB : WeightLE w B (motzkin R)) (r : Fin 2 →₀ ℕ)
      (hr : (g i).coeff r ≠ 0) : 2 * (r 0 * w 0 + r 1 * w 1) ≤ B := by
    rw [← weight_fin_two]
    exact weight_le_of_sum_sq _ g w B (hfg ▸ weightLE_iff.1 hB) i (Finset.mem_univ i) r hr
  have hA := hW ![1, 1] 6 (by norm_num) (by simp) (by simp) (by simp)
  have hB := hW ![1, -2] 0 le_rfl (by simp) (by simp) (by simp)
  have hC := hW ![-2, 1] 0 le_rfl (by simp) (by simp) (by simp)
  have := key _ _ hA p hp; have := key _ _ hA q hq
  have := key _ _ hB p hp; have := key _ _ hB q hq
  have := key _ _ hC p hp; have := key _ _ hC q hq
  have e0 := congrArg (· 0) hpq; have e1 := congrArg (· 1) hpq
  simp only [coe_add, Pi.add_apply, single_apply] at e0 e1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
  norm_num at e0 e1
  ext j; fin_cases j <;> simp <;> omega

/-- The Motzkin form is psd: `F (x² + y²)² = x²y²(x² + y² + z²)(x² + y² - 2z²)² + (x² - y²)² z⁶`
(the homogenized form of `motzkin_mul_sq_eq`). -/
theorem posSemidef_motzkinForm : PosSemidef (motzkinForm R) := by
  rw [posSemidef_iff]
  intro a
  have key : eval a (motzkinForm R) * (a 0 ^ 2 + a 1 ^ 2) ^ 2 =
      a 0 ^ 2 * a 1 ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (a 0 ^ 2 + a 1 ^ 2 - 2 * a 2 ^ 2) ^ 2 +
        (a 0 ^ 2 - a 1 ^ 2) ^ 2 * a 2 ^ 6 := by
    simp only [motzkinForm_def, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X]
    ring
  rcases (add_nonneg (sq_nonneg (a 0)) (sq_nonneg (a 1))).eq_or_lt with h | h
  · have hx : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have hy : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    simp only [motzkinForm_def, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, hx, hy]
    have : (0 : R) ≤ a 2 ^ 6 := by positivity
    linarith [this]
  · have hr : 0 ≤ eval a (motzkinForm R) * (a 0 ^ 2 + a 1 ^ 2) ^ 2 := by
      rw [key]
      have : 0 ≤ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by positivity
      positivity
    exact nonneg_of_mul_nonneg_left hr (by positivity)

/-- The Choi–Lam inequality `w⁴ + x²y² + y²z² + z²x² ≥ 4xyzw`. -/
theorem choiLam_nonneg (w x y z : R) :
    0 ≤ w ^ 4 + x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 - 4 * x * y * z * w := by
  have h (a b c d : R) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      0 ≤ a ^ 4 + b ^ 2 * c ^ 2 + c ^ 2 * d ^ 2 + d ^ 2 * b ^ 2 - 4 * b * c * d * a := by
    nlinarith [sq_nonneg (a ^ 2 - b * c), mul_nonneg (sq_nonneg d) (sq_nonneg (b - c)),
      mul_nonneg (mul_nonneg hb hc) (sq_nonneg (a - d))]
  have := h |w| |x| |y| |z| (abs_nonneg x) (abs_nonneg y)
  have habs : |x| * |y| * |z| * |w| = |x * y * z * w| := by simp [abs_mul]
  have h4 : |w| ^ 4 = w ^ 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4, sq_abs, sq_abs, sq_abs] at this
  linarith [le_abs_self (x * y * z * w)]

/-- The Choi–Lam form is psd. -/
theorem posSemidef_choiLamForm : PosSemidef (choiLamForm R) := posSemidef_iff.2 fun a => by
  simpa only [choiLamForm_def, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X] using
    choiLam_nonneg (a 0) (a 1) (a 2) (a 3)


/-- The dehomogenized Choi–Lam polynomial `1 + x²y² + y²z² + z²x² - 4xyz` is psd. -/
theorem posSemidef_choiLamDehom (x y z : σ) :
    PosSemidef (1 + X x ^ 2 * X y ^ 2 + X y ^ 2 * X z ^ 2 + X z ^ 2 * X x ^ 2 -
      4 * X x * X y * X z : MvPolynomial σ R) := posSemidef_iff.2 fun a => by
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, map_one, one_pow, mul_one]
    using choiLam_nonneg 1 (a x) (a y) (a z)

section Shift

variable [DecidableEq σ]

/-- The Motzkin form multiplied by an even power of `x` is not a sum of squares. -/
theorem not_isSumSq_X_pow_mul_motzkin {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (k : ℕ) : ¬ IsSumSq (X x ^ (2 * k) * (X z ^ 6 + X x ^ 4 * X y ^ 2 + X x ^ 2 * X y ^ 4 -
      3 * X x ^ 2 * X y ^ 2 * X z ^ 2) : MvPolynomial σ R) := by
  set m₀ := single x (2 * k) + (single x 2 + single y 2 + single z 2)
  have hf : (X x ^ (2 * k) * (X z ^ 6 + X x ^ 4 * X y ^ 2 + X x ^ 2 * X y ^ 4 -
      3 * X x ^ 2 * X y ^ 2 * X z ^ 2) : MvPolynomial σ R) =
      monomial (single x (2 * k) + single z 6) 1 +
      monomial (single x (2 * k) + (single x 4 + single y 2)) 1 +
      monomial (single x (2 * k) + (single x 2 + single y 4)) 1 - monomial m₀ 3 := by
    simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one, mul_add, mul_sub, one_mul,
      ← map_ofNat C 3, C_mul_monomial, m₀]
  rw [hf]
  have hW (w : σ → ℤ) (B : ℤ) (h1 : weight w (single x (2 * k) + single z 6) ≤ B)
      (h2 : weight w (single x (2 * k) + (single x 4 + single y 2)) ≤ B)
      (h3 : weight w (single x (2 * k) + (single x 2 + single y 4)) ≤ B)
      (h4 : weight w m₀ ≤ B) :
      WeightLE w B (monomial (single x (2 * k) + single z 6) 1 +
        monomial (single x (2 * k) + (single x 4 + single y 2)) 1 +
        monomial (single x (2 * k) + (single x 2 + single y 4)) (1 : R) - monomial m₀ 3) :=
    (((weightLE_monomial _ h1).add (weightLE_monomial _ h2)).add
      (weightLE_monomial _ h3)).sub (weightLE_monomial _ h4)
  refine not_isSumSq_of_coeff_neg (m := m₀) ?_ fun n g hfg i p q hp hq hpq => ?_
  · have h1 : single x (2 * k) + single z 6 ≠ m₀ := fun h => by
      have := congrArg (· z) h; simp [m₀, hxz.symm, hyz.symm] at this
    have h2 : single x (2 * k) + (single x 4 + single y 2) ≠ m₀ := fun h => by
      have := congrArg (· z) h; simp [m₀, hxz.symm, hyz.symm] at this
    have h3 : single x (2 * k) + (single x 2 + single y 4) ≠ m₀ := fun h => by
      have := congrArg (· y) h; simp [m₀, hxy.symm, hyz] at this
    simp [coeff_monomial, h1, h2, h3]
  have key (a b c : ℤ) (B : ℤ)
      (hB : WeightLE (Pi.single x a + Pi.single y b + Pi.single z c) B
        (∑ i, g i ^ 2)) (r : σ →₀ ℕ) (hr : (g i).coeff r ≠ 0) :
      2 * (r x * a + r y * b + r z * c) ≤ B := by
    rw [← weight_three]
    exact weight_le_of_sum_sq _ g _ B (weightLE_iff.1 hB) i (Finset.mem_univ i) r hr
  have hoth (j : σ) (hjx : j ≠ x) (hjy : j ≠ y) (hjz : j ≠ z) (r : σ →₀ ℕ)
      (hr : (g i).coeff r ≠ 0) : r j = 0 := by
    have hWj := hW (Pi.single j 1) 0 (by
      simp [weight_single_index, hjx, hjz]) (by simp [weight_single_index, hjx, hjy])
      (by simp [weight_single_index, hjx, hjy]) (by simp [weight_single_index, m₀, hjx, hjy, hjz])
    rw [hfg] at hWj
    have := weight_le_of_sum_sq _ g _ 0 (weightLE_iff.1 hWj) i (Finset.mem_univ i) r hr
    rw [weight_single_index] at this
    simp at this
    omega
  have hW' (a b c B : ℤ) (h1 : 2 * k * a + 6 * c ≤ B) (h2 : (2 * k + 4) * a + 2 * b ≤ B)
      (h3 : (2 * k + 2) * a + 4 * b ≤ B) (h4 : (2 * k + 2) * a + 2 * b + 2 * c ≤ B) :
      WeightLE (Pi.single x a + Pi.single y b + Pi.single z c) B (∑ i, g i ^ 2) := by
    rw [← hfg]
    refine hW _ _ ?_ ?_ ?_ ?_ <;> rw [weight_three] <;>
      simp [m₀, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm] <;> linarith
  have hA := hW' 1 1 1 (2 * k + 6) (by linarith) (by linarith) (by linarith) (by linarith)
  have hB := hW' (-1) (-1) (-1) (-(2 * k + 6)) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hC := hW' 1 (-2) 0 (2 * k) (by linarith) (by linarith) (by linarith) (by linarith)
  have hD := hW' (-2) 1 0 (-(4 * k)) (by linarith) (by linarith) (by linarith) (by linarith)
  have := key _ _ _ _ hA p hp; have := key _ _ _ _ hA q hq
  have := key _ _ _ _ hB p hp; have := key _ _ _ _ hB q hq
  have := key _ _ _ _ hC p hp; have := key _ _ _ _ hC q hq
  have := key _ _ _ _ hD p hp; have := key _ _ _ _ hD q hq
  have ex := congrArg (· x) hpq; have ey := congrArg (· y) hpq; have ez := congrArg (· z) hpq
  simp only [coe_add, Pi.add_apply, m₀, single_apply, hxy, hxz, hyz, hxy.symm, hxz.symm,
    hyz.symm, ite_true, ite_false] at ex ey ez
  ext j
  by_cases hjx : j = x
  · subst hjx; omega
  by_cases hjy : j = y
  · subst hjy; omega
  by_cases hjz : j = z
  · subst hjz; omega
  rw [hoth j hjx hjy hjz p hp, hoth j hjx hjy hjz q hq]

/-- The Choi–Lam form multiplied by an even power of `w` is not a sum of squares. -/
theorem not_isSumSq_X_pow_mul_choiLam {w x y z : σ} (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (k : ℕ) :
    ¬ IsSumSq (X w ^ (2 * k) * (X w ^ 4 + X x ^ 2 * X y ^ 2 + X y ^ 2 * X z ^ 2 +
      X z ^ 2 * X x ^ 2 - 4 * X x * X y * X z * X w) : MvPolynomial σ R) := by
  set m₀ := single w (2 * k) + (single x 1 + single y 1 + single z 1 + single w 1)
  set n₁ := single w (2 * k) + single w 4
  set n₂ := single w (2 * k) + (single x 2 + single y 2)
  set n₃ := single w (2 * k) + (single y 2 + single z 2)
  set n₄ := single w (2 * k) + (single z 2 + single x 2)
  have hf : (X w ^ (2 * k) * (X w ^ 4 + X x ^ 2 * X y ^ 2 + X y ^ 2 * X z ^ 2 +
      X z ^ 2 * X x ^ 2 - 4 * X x * X y * X z * X w) : MvPolynomial σ R) =
      monomial n₁ 1 + monomial n₂ 1 + monomial n₃ 1 + monomial n₄ 1 - monomial m₀ 4 := by
    simp only [X, monomial_pow, monomial_mul_monomial, one_pow, mul_one, mul_add, mul_sub,
      smul_single, smul_eq_mul, ← map_ofNat C 4, C_mul_monomial, one_mul, n₁, n₂, n₃, n₄, m₀]
  rw [hf]
  have hW (v : σ → ℤ) (B : ℤ) (h1 : weight v n₁ ≤ B) (h2 : weight v n₂ ≤ B)
      (h3 : weight v n₃ ≤ B) (h4 : weight v n₄ ≤ B) (h5 : weight v m₀ ≤ B) :
      WeightLE v B (monomial n₁ 1 + monomial n₂ 1 + monomial n₃ 1 + monomial n₄ (1 : R) -
        monomial m₀ 4) :=
    ((((weightLE_monomial _ h1).add (weightLE_monomial _ h2)).add
      (weightLE_monomial _ h3)).add (weightLE_monomial _ h4)).sub (weightLE_monomial _ h5)
  refine not_isSumSq_of_coeff_neg (m := m₀) ?_ fun n g hfg i p q hp hq hpq => ?_
  · have h1 : n₁ ≠ m₀ := fun h => by
      have := congrArg (· x) h; simp [n₁, m₀, hwx, hxy, hxz] at this
    have h2 : n₂ ≠ m₀ := fun h => by
      have := congrArg (· x) h; simp [n₂, m₀, hwx, hxy, hxz] at this
    have h3 : n₃ ≠ m₀ := fun h => by
      have := congrArg (· y) h; simp [n₃, m₀, hwy, hxy.symm, hyz] at this
    have h4 : n₄ ≠ m₀ := fun h => by
      have := congrArg (· x) h; simp [n₄, m₀, hwx, hxz.symm, hxy] at this
    simp [coeff_monomial, h1, h2, h3, h4]
  have key (a b c e : ℤ) (B : ℤ)
      (hB : WeightLE (Pi.single w a + Pi.single x b + Pi.single y c + Pi.single z e) B
        (∑ i, g i ^ 2)) (r : σ →₀ ℕ) (hr : (g i).coeff r ≠ 0) :
      2 * (r w * a + r x * b + r y * c + r z * e) ≤ B := by
    rw [← weight_four]
    exact weight_le_of_sum_sq _ g _ B (weightLE_iff.1 hB) i (Finset.mem_univ i) r hr
  have hoth (j : σ) (hjw : j ≠ w) (hjx : j ≠ x) (hjy : j ≠ y) (hjz : j ≠ z) (r : σ →₀ ℕ)
      (hr : (g i).coeff r ≠ 0) : r j = 0 := by
    have hWj := hW (Pi.single j 1) 0
      (by simp [weight_single_index, n₁, hjw]) (by simp [weight_single_index, n₂, hjw, hjx, hjy])
      (by simp [weight_single_index, n₃, hjw, hjy, hjz])
      (by simp [weight_single_index, n₄, hjw, hjx, hjz])
      (by simp [weight_single_index, m₀, hjw, hjx, hjy, hjz])
    rw [hfg] at hWj
    have := weight_le_of_sum_sq _ g _ 0 (weightLE_iff.1 hWj) i (Finset.mem_univ i) r hr
    rw [weight_single_index] at this
    simp at this
    omega
  have hW' (a b c e B : ℤ) (h1 : (2 * k + 4) * a ≤ B) (h2 : 2 * k * a + 2 * b + 2 * c ≤ B)
      (h3 : 2 * k * a + 2 * c + 2 * e ≤ B) (h4 : 2 * k * a + 2 * e + 2 * b ≤ B)
      (h5 : (2 * k + 1) * a + b + c + e ≤ B) :
      WeightLE (Pi.single w a + Pi.single x b + Pi.single y c + Pi.single z e) B
        (∑ i, g i ^ 2) := by
    rw [← hfg]
    refine hW _ _ ?_ ?_ ?_ ?_ ?_ <;> rw [weight_four] <;>
      simp [n₁, n₂, n₃, n₄, m₀, hwx, hwy, hwz, hxy, hxz, hyz, hwx.symm, hwy.symm, hwz.symm,
        hxy.symm, hxz.symm, hyz.symm] <;> linarith
  have hA := hW' 1 1 1 1 (2 * k + 4) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hB := hW' (-1) (-1) (-1) (-1) (-(2 * k + 4)) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hC := hW' 0 1 (-1) (-1) 0 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hD := hW' 0 (-1) 1 (-1) 0 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hE := hW' 0 (-1) (-1) 1 0 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hF := hW' (-1) 0 0 0 (-(2 * k)) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have := key _ _ _ _ _ hA p hp; have := key _ _ _ _ _ hA q hq
  have := key _ _ _ _ _ hB p hp; have := key _ _ _ _ _ hB q hq
  have := key _ _ _ _ _ hC p hp; have := key _ _ _ _ _ hC q hq
  have := key _ _ _ _ _ hD p hp; have := key _ _ _ _ _ hD q hq
  have := key _ _ _ _ _ hE p hp; have := key _ _ _ _ _ hE q hq
  have := key _ _ _ _ _ hF p hp; have := key _ _ _ _ _ hF q hq
  have ew := congrArg (· w) hpq; have ex := congrArg (· x) hpq
  have ey := congrArg (· y) hpq; have ez := congrArg (· z) hpq
  simp only [coe_add, Pi.add_apply, m₀, single_apply, hwx, hwy, hwz, hxy, hxz, hyz, hwx.symm,
    hwy.symm, hwz.symm, hxy.symm, hxz.symm, hyz.symm, ite_true, ite_false] at ew ex ey ez
  exfalso
  omega

/-- The dehomogenized Choi–Lam polynomial `1 + x²y² + y²z² + z²x² - 4xyz` is not a sum of
squares. -/
theorem not_isSumSq_choiLam_dehomogenized {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : ¬ IsSumSq (1 + X x ^ 2 * X y ^ 2 + X y ^ 2 * X z ^ 2 + X z ^ 2 * X x ^ 2 -
      4 * X x * X y * X z : MvPolynomial σ R) := by
  have hf := choiLamDehom_eq_monomials (R := R) x y z
  set m₀ := single x 1 + single y 1 + single z 1
  set n₂ := single x 2 + single y 2
  set n₃ := single y 2 + single z 2
  set n₄ := single z 2 + single x 2
  rw [hf]
  have hW (v : σ → ℤ) (B : ℤ) (h1 : weight v 0 ≤ B) (h2 : weight v n₂ ≤ B)
      (h3 : weight v n₃ ≤ B) (h4 : weight v n₄ ≤ B) (h5 : weight v m₀ ≤ B) :
      WeightLE v B (monomial 0 1 + monomial n₂ 1 + monomial n₃ 1 + monomial n₄ (1 : R) -
        monomial m₀ 4) :=
    ((((weightLE_monomial _ h1).add (weightLE_monomial _ h2)).add
      (weightLE_monomial _ h3)).add (weightLE_monomial _ h4)).sub (weightLE_monomial _ h5)
  refine not_isSumSq_of_coeff_neg (m := m₀) ?_ fun n g hfg i p q hp hq hpq => ?_
  · have h1 : (0 : σ →₀ ℕ) ≠ m₀ := fun h => by
      have := congrArg (· x) h; simp [m₀, hxy, hxz] at this
    have h2 : n₂ ≠ m₀ := fun h => by
      have := congrArg (· x) h; simp [n₂, m₀, hxy, hxz] at this
    have h3 : n₃ ≠ m₀ := fun h => by
      have := congrArg (· y) h; simp [n₃, m₀, hxy.symm, hyz] at this
    have h4 : n₄ ≠ m₀ := fun h => by
      have := congrArg (· x) h; simp [n₄, m₀, hxz.symm, hxy] at this
    simp [coeff_monomial, coeff_one, h1, h2, h3, h4]
  have key (a b c : ℤ) (B : ℤ)
      (hB : WeightLE (Pi.single x a + Pi.single y b + Pi.single z c) B (∑ i, g i ^ 2))
      (r : σ →₀ ℕ) (hr : (g i).coeff r ≠ 0) : 2 * (r x * a + r y * b + r z * c) ≤ B := by
    rw [← weight_three]
    exact weight_le_of_sum_sq _ g _ B (weightLE_iff.1 hB) i (Finset.mem_univ i) r hr
  have hW' (a b c B : ℤ) (h1 : 0 ≤ B) (h2 : 2 * a + 2 * b ≤ B) (h3 : 2 * b + 2 * c ≤ B)
      (h4 : 2 * c + 2 * a ≤ B) (h5 : a + b + c ≤ B) :
      WeightLE (Pi.single x a + Pi.single y b + Pi.single z c) B (∑ i, g i ^ 2) := by
    rw [← hfg]
    refine hW _ _ ?_ ?_ ?_ ?_ ?_ <;> rw [weight_three] <;>
      simp [n₂, n₃, n₄, m₀, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm] <;> linarith
  have hA := hW' 1 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC := hW' 1 (-1) (-1) 0 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD := hW' (-1) 1 (-1) 0 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hE := hW' (-1) (-1) 1 0 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := key _ _ _ _ hA p hp; have := key _ _ _ _ hA q hq
  have := key _ _ _ _ hC p hp; have := key _ _ _ _ hC q hq
  have := key _ _ _ _ hD p hp; have := key _ _ _ _ hD q hq
  have := key _ _ _ _ hE p hp; have := key _ _ _ _ hE q hq
  have ex := congrArg (· x) hpq; have ey := congrArg (· y) hpq; have ez := congrArg (· z) hpq
  simp only [coe_add, Pi.add_apply, m₀, single_apply, hxy, hxz, hyz, hxy.symm, hxz.symm,
    hyz.symm, ite_true, ite_false] at ex ey ez
  exfalso
  omega

end Shift


/-- The Motzkin form is a psd ternary sextic that is not a sum of squares:
it lies in `P_{3,6} \ Σ_{3,6}` (Bochnak–Coste–Roy, Proposition 6.3.6, pp. 113–114). -/
theorem motzkinForm_mem_psdForms_diff_sosForms :
    motzkinForm R ∈ psdForms (Fin 3) R 6 \ sosForms (Fin 3) R 6 := by
  refine ⟨mem_psdForms.2 ⟨isHomogeneous_motzkinForm, posSemidef_motzkinForm⟩, fun h => ?_⟩
  have := not_isSumSq_X_pow_mul_motzkin (R := R) (x := (0 : Fin 3)) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) 0
  rw [mul_zero, pow_zero, one_mul, ← motzkinForm_def] at this
  exact this (mem_sosForms.1 h).2

/-- **Schur's inequality** of degree `3`: for `a, b, c ≥ 0`,
`a(a - b)(a - c) + b(b - a)(b - c) + c(c - a)(c - b) ≥ 0`. -/
theorem schur_three {a b c : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a ^ 3 + b ^ 3 + c ^ 3 - (a ^ 2 * b + a * b ^ 2 + a ^ 2 * c + a * c ^ 2 + b ^ 2 * c +
      b * c ^ 2) + 3 * a * b * c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.2 h1)) (sub_nonneg.2 h3),
      mul_nonneg (mul_nonneg hb (sub_nonneg.2 h1)) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg hc (sub_nonneg.2 h2)) (sub_nonneg.2 h3),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) (add_nonneg ha hb),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2)) (add_nonneg hb hc),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3)) (add_nonneg ha hc),
      mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

/-- The Robinson form is psd: it is Schur's inequality at `(x², y², z²)`. -/
theorem posSemidef_robinsonForm : PosSemidef (robinsonForm R) := posSemidef_iff.2 fun a => by
  have := schur_three (sq_nonneg (a 0)) (sq_nonneg (a 1)) (sq_nonneg (a 2))
  simp only [robinsonForm_def, map_add, map_sub, map_mul, map_pow, eval_X, map_ofNat]
  linarith

/-- The exponents of the ten cubic monomials in three variables. -/
private def cubicExps : Finset (Fin 3 → ℕ) :=
  {![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![0, 2, 1],
    ![1, 0, 2], ![0, 1, 2], ![1, 1, 1]}

private theorem mem_cubicExps {v : Fin 3 → ℕ} (h : v 0 + v 1 + v 2 = 3) : v ∈ cubicExps := by
  have hv : v = ![v 0, v 1, 3 - v 0 - v 1] := by
    ext j; fin_cases j <;> simp; omega
  have hab : v 0 + v 1 ≤ 3 := by omega
  rw [hv]
  generalize v 0 = a at hab ⊢
  generalize v 1 = b at hab ⊢
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    first | omega | decide

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem eval_eq_sum_cubicExps {g : MvPolynomial (Fin 3) R} (hg : g.IsHomogeneous 3)
    (p : Fin 3 → R) : eval p g = ∑ v ∈ cubicExps,
      g.coeff (equivFunOnFinite.symm v) * ∏ j, p j ^ v j := by
  have hsub : g.support ⊆ cubicExps.map (equivFunOnFinite (α := Fin 3) (M := ℕ)).symm.toEmbedding :=
    fun m hm => by
      rw [Finset.mem_map_equiv, Equiv.symm_symm]
      have := hg (MvPolynomial.mem_support_iff.1 hm)
      have h3 : m.degree = 3 := by rw [degree_eq_weight_one]; exact this
      rw [degree_eq_sum, Fin.sum_univ_three] at h3
      exact mem_cubicExps h3
  rw [eval_eq', Finset.sum_subset hsub fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul], Finset.sum_map]
  rfl

/-- A ternary cubic form vanishing at the ten zeros `(1, 1, 1), (1, 1, -1), …, (0, 1, -1)` of the
Robinson form is zero. -/
theorem eq_zero_of_robinsonForm_eval_eq_zero {g : MvPolynomial (Fin 3) R}
    (hg : g.IsHomogeneous 3) (h : ∀ p, eval p (robinsonForm R) = 0 → eval p g = 0) : g = 0 := by
  have he (p : Fin 3 → R) (hp : eval p (robinsonForm R) = 0) := by
    have := h p hp
    rw [eval_eq_sum_cubicExps hg] at this
    simp only [cubicExps] at this
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at this
    simp only [Fin.prod_univ_three] at this
    exact this
  have e0 := he ![1, 1, 1] (by norm_num [robinsonForm_def])
  have e1 := he ![1, 1, -1] (by norm_num [robinsonForm_def])
  have e2 := he ![1, -1, 1] (by norm_num [robinsonForm_def])
  have e3 := he ![-1, 1, 1] (by norm_num [robinsonForm_def])
  have e4 := he ![1, 1, 0] (by norm_num [robinsonForm_def])
  have e5 := he ![1, -1, 0] (by norm_num [robinsonForm_def])
  have e6 := he ![1, 0, 1] (by norm_num [robinsonForm_def])
  have e7 := he ![1, 0, -1] (by norm_num [robinsonForm_def])
  have e8 := he ![0, 1, 1] (by norm_num [robinsonForm_def])
  have e9 := he ![0, 1, -1] (by norm_num [robinsonForm_def])
  simp at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hz : ∀ v ∈ cubicExps, g.coeff (equivFunOnFinite.symm v) = 0 := by
    simp only [cubicExps, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> linarith
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm' => ?_)
  have hm := MvPolynomial.mem_support_iff.1 hm'
  have h3 : m.degree = 3 := by rw [degree_eq_weight_one]; exact hg hm
  rw [degree_eq_sum, Fin.sum_univ_three] at h3
  exact hm (by simpa using hz (equivFunOnFinite m) (mem_cubicExps h3))

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The Robinson form is a form of degree `6`. -/
theorem isHomogeneous_robinsonForm : (robinsonForm R).IsHomogeneous 6 := by
  rw [robinsonForm_def, ← map_ofNat C 3]
  have h42 (i j : Fin 3) : (X i ^ 4 * X j ^ 2 : MvPolynomial (Fin 3) R).IsHomogeneous 6 :=
    (isHomogeneous_X_pow i 4).mul (isHomogeneous_X_pow j 2)
  have h24 (i j : Fin 3) : (X i ^ 2 * X j ^ 4 : MvPolynomial (Fin 3) R).IsHomogeneous 6 :=
    (isHomogeneous_X_pow i 2).mul (isHomogeneous_X_pow j 4)
  exact ((((isHomogeneous_X_pow 0 6).add (isHomogeneous_X_pow 1 6)).add
    (isHomogeneous_X_pow 2 6)).sub (((((h42 0 1).add (h24 0 1)).add (h42 0 2)).add
      (h24 0 2)).add (h42 1 2) |>.add (h24 1 2))).add
    ((((isHomogeneous_C _ 3).mul (isHomogeneous_X_pow 0 2)).mul (isHomogeneous_X_pow 1 2)).mul
      (isHomogeneous_X_pow 2 2))

/-- Robinson's form is a psd ternary sextic that is not a sum of squares: it lies in
`P_{3,6} \ Σ_{3,6}` (Marshall, Remarks 1.2.3, pp. 5–6; Prasolov, Example 7.1.2,
pp. 244–245). -/
theorem robinsonForm_mem_psdForms_diff_sosForms :
    robinsonForm R ∈ psdForms (Fin 3) R 6 \ sosForms (Fin 3) R 6 := by
  refine ⟨mem_psdForms.2 ⟨isHomogeneous_robinsonForm, posSemidef_robinsonForm⟩, fun h => ?_⟩
  obtain ⟨hhom, hsos⟩ := mem_sosForms.1 h
  obtain ⟨k, g, heq⟩ := IsSumSq.exists_fin hsos
  have hhg (i : Fin k) : (g i).IsHomogeneous 3 := fun m hm => by
    have hup := weight_le_of_sum_sq Finset.univ g (fun _ => 1) ((6 : ℕ) : ℤ) (fun m hm => by
      rw [weight_const_eq, one_mul, Nat.cast_le]; exact (hhom (heq ▸ hm)).le) i
      (Finset.mem_univ i) m hm
    have hlow := weight_le_of_sum_sq Finset.univ g (fun _ => -1) (-6) (fun m hm => by
      rw [weight_const_eq]; have := hhom (heq ▸ hm); omega) i (Finset.mem_univ i) m hm
    rw [weight_const_eq] at hup hlow
    omega
  have hz (i : Fin k) : g i = 0 := eq_zero_of_robinsonForm_eval_eq_zero (hhg i) fun p hp => by
    rw [heq, map_sum] at hp
    simp only [map_pow] at hp
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hp i (Finset.mem_univ i)
  have := congrArg (eval ![1, 0, 0]) heq
  norm_num [robinsonForm_def, hz] at this

/-- The Choi–Lam form is a psd quaternary quartic that is not a sum of squares: it lies in
`P_{4,4} \ Σ_{4,4}` (Bochnak–Coste–Roy, Proposition 6.3.6, pp. 113–114). -/
theorem choiLamForm_mem_psdForms_diff_sosForms :
    choiLamForm R ∈ psdForms (Fin 4) R 4 \ sosForms (Fin 4) R 4 := by
  refine ⟨mem_psdForms.2 ⟨isHomogeneous_choiLamForm, posSemidef_choiLamForm⟩, fun h => ?_⟩
  have := not_isSumSq_X_pow_mul_choiLam (R := R) (w := (0 : Fin 4)) (x := 1) (y := 2) (z := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0
  rw [mul_zero, pow_zero, one_mul, ← choiLamForm_def] at this
  exact this (mem_sosForms.1 h).2

/-- A form `x^e F` with `e` even and `F` a psd form of degree `d₀` renamed along an embedding is a
psd form of degree `e + d₀`. -/
theorem pow_mul_rename_mem_psdForms {m n d₀ e : ℕ} (f : Fin m → Fin n) (i : Fin n) (he : Even e)
    {F : MvPolynomial (Fin m) R} (hF : F ∈ psdForms (Fin m) R d₀) :
    X i ^ e * rename f F ∈ psdForms (Fin n) R (e + d₀) := by
  rw [mem_psdForms] at hF ⊢
  refine ⟨(isHomogeneous_X_pow i e).mul hF.1.rename_isHomogeneous, posSemidef_iff.2 fun a => ?_⟩
  rw [map_mul, map_pow, eval_X, eval_rename]
  exact mul_nonneg (he.pow_nonneg _) (hF.2.nonneg _)

/-- For `n ≥ 3` and even `d ≥ 6`, the Motzkin form regarded as a form in `n` variables and
multiplied by `x^(d - 6)` lies in `P_{n,d} \ Σ_{n,d}` (Bochnak–Coste–Roy, Proposition 6.3.6,
pp. 113–114; Marshall, Theorem 1.2.6, pp. 7–8). -/
theorem pow_mul_rename_motzkinForm_mem {n d : ℕ} (hn : 3 ≤ n) (hd : Even d) (hd₆ : 6 ≤ d) :
    X (Fin.castLE hn 0) ^ (d - 6) * rename (Fin.castLE hn) (motzkinForm R) ∈
      psdForms (Fin n) R d \ sosForms (Fin n) R d := by
  obtain ⟨j, rfl⟩ := hd
  have hk : j + j - 6 = 2 * (j - 3) := by omega
  refine ⟨?_, fun h => ?_⟩
  · have := pow_mul_rename_mem_psdForms (e := j + j - 6) (Fin.castLE hn) (Fin.castLE hn 0)
      ⟨j - 3, by omega⟩ (motzkinForm_mem_psdForms_diff_sosForms (R := R)).1
    rwa [show j + j - 6 + 6 = j + j by omega] at this
  have hinj := Fin.castLE_injective hn
  have := not_isSumSq_X_pow_mul_motzkin (R := R) (x := Fin.castLE hn 0) (y := Fin.castLE hn 1)
    (z := Fin.castLE hn 2) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (j - 3)
  rw [← hk] at this
  refine this ?_
  convert (mem_sosForms.1 h).2 using 2
  simp [motzkinForm_def, rename_X, map_ofNat]

/-- For `n ≥ 4` and even `d ≥ 4`, the Choi–Lam form regarded as a form in `n` variables and
multiplied by `w^(d - 4)` lies in `P_{n,d} \ Σ_{n,d}` (Bochnak–Coste–Roy, Proposition 6.3.6,
pp. 113–114; Marshall, Theorem 1.2.6, pp. 7–8). -/
theorem pow_mul_rename_choiLamForm_mem {n d : ℕ} (hn : 4 ≤ n) (hd : Even d) (hd₄ : 4 ≤ d) :
    X (Fin.castLE hn 0) ^ (d - 4) * rename (Fin.castLE hn) (choiLamForm R) ∈
      psdForms (Fin n) R d \ sosForms (Fin n) R d := by
  obtain ⟨j, rfl⟩ := hd
  have hk : j + j - 4 = 2 * (j - 2) := by omega
  refine ⟨?_, fun h => ?_⟩
  · have := pow_mul_rename_mem_psdForms (e := j + j - 4) (Fin.castLE hn) (Fin.castLE hn 0)
      ⟨j - 2, by omega⟩ (choiLamForm_mem_psdForms_diff_sosForms (R := R)).1
    rwa [show j + j - 4 + 4 = j + j by omega] at this
  have hinj := Fin.castLE_injective hn
  have := not_isSumSq_X_pow_mul_choiLam (R := R) (w := Fin.castLE hn 0) (x := Fin.castLE hn 1)
    (y := Fin.castLE hn 2) (z := Fin.castLE hn 3) (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (j - 2)
  rw [← hk] at this
  refine this ?_
  convert (mem_sosForms.1 h).2 using 2
  simp [choiLamForm_def, rename_X, map_ofNat]

end Examples

end MvPolynomial

end POLY
