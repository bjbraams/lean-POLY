/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# The Mahler measure of a polynomial in several variables

For a nonzero `P ∈ ℂ[x_i : i ∈ σ]` with `σ` finite, the logarithmic Mahler measure is
`m(P) = ∫_{[0,1]^σ} log |P(e^{2π i t})| dt`, where `e^{2π i t}` is the point with coordinates
`e^{2π i tᵢ}`, and the Mahler measure is `M(P) = e^{m(P)}`. This file states (synopsis
item 16.8) that the integral converges, that `M` is multiplicative, and that for one variable
it is the Mahler measure of Mathlib's `Polynomial.mahlerMeasure`.

As in Mathlib's one-variable definition, `M(0) = 0`; the logarithmic measure of `0` is the junk
value `0` (the integrand `log 0` is `0` in Lean).

## Main definitions

* `POLY.MvPolynomial.logMahlerMeasure P`: the integral `m(P)`.
* `POLY.MvPolynomial.mahlerMeasure P`: `M(P) = e^{m(P)}` for `P ≠ 0`, and `M(0) = 0`.

## Main results

* `POLY.MvPolynomial.integrableOn_log_norm_eval`: integrability of `log |P|` on the torus.
* `POLY.MvPolynomial.logMahlerMeasure_mul`, `POLY.MvPolynomial.mahlerMeasure_mul`:
  multiplicativity.
* `POLY.MvPolynomial.logMahlerMeasure_eq_polynomial_logMahlerMeasure`,
  `POLY.MvPolynomial.mahlerMeasure_eq_polynomial_mahlerMeasure`: agreement with the
  one-variable Mahler measure.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, §3.1, p. 30, and
  Proposition 3.1, p. 31.
-/

public section

open MeasureTheory

namespace POLY

namespace MvPolynomial

variable {σ : Type*}

/-- The point `(e^{2π i tᵢ})_{i ∈ σ}` of the unit torus in `ℂ^σ`. -/
noncomputable def torusPoint (t : σ → ℝ) : σ → ℂ :=
  fun i ↦ Complex.exp (2 * Real.pi * Complex.I * t i)

/-- Unfolding `torusPoint`. -/
theorem torusPoint_apply (t : σ → ℝ) (i : σ) :
    torusPoint t i = Complex.exp (2 * Real.pi * Complex.I * t i) := by
  rw [torusPoint]

variable [Fintype σ]

/-- The **logarithmic Mahler measure** `m(P) = ∫_{[0,1]^σ} log |P(e^{2π i t})| dt` of
`P ∈ ℂ[x_i : i ∈ σ]`. -/
noncomputable def logMahlerMeasure (P : MvPolynomial σ ℂ) : ℝ :=
  ∫ t in Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1, Real.log ‖MvPolynomial.eval (torusPoint t) P‖

/-- Unfolding `logMahlerMeasure`. -/
theorem logMahlerMeasure_def (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P =
      ∫ t in Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1,
        Real.log ‖MvPolynomial.eval (torusPoint t) P‖ := by
  rw [logMahlerMeasure]

/-- The **Mahler measure** `M(P) = e^{m(P)}` of a nonzero `P ∈ ℂ[x_i : i ∈ σ]`, with
`M(0) = 0`. -/
noncomputable def mahlerMeasure (P : MvPolynomial σ ℂ) : ℝ :=
  open scoped Classical in if P ≠ 0 then Real.exp (logMahlerMeasure P) else 0

/-- The Mahler measure of a nonzero polynomial is `e^{m(P)}`. -/
theorem mahlerMeasure_of_ne_zero {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    mahlerMeasure P = Real.exp (logMahlerMeasure P) := by
  simp [mahlerMeasure, hP]

/-- The Mahler measure of `0` is `0`. -/
@[simp]
theorem mahlerMeasure_zero : mahlerMeasure (0 : MvPolynomial σ ℂ) = 0 := by
  simp [mahlerMeasure]

/-- **Convergence of the Mahler integral.** For nonzero `P ∈ ℂ[x_i : i ∈ σ]`, the function
`t ↦ log |P(e^{2π i t})|` is integrable on `[0,1]^σ`. (Brunault–Zudilin, Proposition 3.1,
p. 31.) -/
theorem integrableOn_log_norm_eval {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    IntegrableOn (fun t : σ → ℝ ↦ Real.log ‖MvPolynomial.eval (torusPoint t) P‖)
      (Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1) := by
  sorry

/-- **Additivity of the logarithmic Mahler measure.** For nonzero `P, Q`,
`m(PQ) = m(P) + m(Q)`. (Brunault–Zudilin, §3.1, p. 30.) -/
theorem logMahlerMeasure_mul {P Q : MvPolynomial σ ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    logMahlerMeasure (P * Q) = logMahlerMeasure P + logMahlerMeasure Q := by
  sorry

/-- **Multiplicativity of the Mahler measure.** `M(PQ) = M(P) M(Q)` for all
`P, Q ∈ ℂ[x_i : i ∈ σ]`. (Brunault–Zudilin, §3.1, p. 30.) -/
theorem mahlerMeasure_mul (P Q : MvPolynomial σ ℂ) :
    mahlerMeasure (P * Q) = mahlerMeasure P * mahlerMeasure Q := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  rw [mahlerMeasure_of_ne_zero hP, mahlerMeasure_of_ne_zero hQ,
    mahlerMeasure_of_ne_zero (mul_ne_zero hP hQ), logMahlerMeasure_mul hP hQ, Real.exp_add]

/-- **One variable.** For a polynomial in one variable (`σ` with a single element), the
logarithmic Mahler measure is that of Mathlib's `Polynomial.logMahlerMeasure`, the circle
average of `log |P|`; the two integrals agree by the change of variables `θ = 2π t`.
(Brunault–Zudilin, §3.1, p. 30.) -/
theorem logMahlerMeasure_eq_polynomial_logMahlerMeasure [Unique σ] (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P = (MvPolynomial.uniqueAlgEquiv ℂ σ P).logMahlerMeasure := by
  sorry

/-- **One variable.** For a polynomial in one variable (`σ` with a single element), the Mahler
measure is Mathlib's `Polynomial.mahlerMeasure`. (Brunault–Zudilin, §3.1, p. 30.) -/
theorem mahlerMeasure_eq_polynomial_mahlerMeasure [Unique σ] (P : MvPolynomial σ ℂ) :
    mahlerMeasure P = (MvPolynomial.uniqueAlgEquiv ℂ σ P).mahlerMeasure := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hP' : MvPolynomial.uniqueAlgEquiv ℂ σ P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv ℂ σ).injective).mpr hP
  rw [mahlerMeasure_of_ne_zero hP, logMahlerMeasure_eq_polynomial_logMahlerMeasure]
  simp only [Polynomial.mahlerMeasure, ne_eq, hP', not_false_eq_true, ↓reduceIte]

end MvPolynomial

end POLY
