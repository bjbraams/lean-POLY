/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.MvPolynomial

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

## Implementation notes

Integrability and the almost-everywhere nonvanishing of `P(e^{2π i t})` are proved together by
induction on the number of variables (`volume_setOf_eval_eq_zero_and_integrableOn_fin`): the
inner one-variable integral of `log |P|` is a Mathlib Mahler measure, bounded below by the
logarithm of the leading coefficient
(`Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots`) and above by the
logarithm of the coefficient sum. Mathlib's product-measure and `MeasurableEquiv.piFinSuccAbove`
machinery reduces the integral over `[0,1]^(n+1)` to iterated
integrals.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, §3.1, p. 30, and
  Proposition 3.1, p. 31.
-/

public section

open MeasureTheory

namespace POLY

namespace MvPolynomial

/-- The point `e^{2π i s}` of the unit circle. -/
noncomputable def circlePoint (s : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * s)

/-- The point `e^{2π i s}` has absolute value `1`. -/
theorem norm_circlePoint (s : ℝ) : ‖circlePoint s‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [circlePoint, h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `s ↦ e^{2π i s}` is continuous. -/
theorem continuous_circlePoint : Continuous circlePoint :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- `circleMap 0 1 (2πs) = e^{2π i s}`. -/
theorem circleMap_two_pi_mul (s : ℝ) : circleMap 0 1 (2 * Real.pi * s) = circlePoint s := by
  rw [circleMap_zero, circlePoint, Complex.ofReal_one, one_mul]
  congr 1
  push_cast
  ring

/-- For a one-variable polynomial `Q`, `s ↦ log |Q(e^{2π i s})|` is integrable on `[0,1]`. -/
theorem integrableOn_log_norm_eval_circlePoint (Q : Polynomial ℂ) :
    IntegrableOn (fun s ↦ Real.log ‖Q.eval (circlePoint s)‖) (Set.Icc 0 1) := by
  have h := (Polynomial.intervalIntegrable_mahlerMeasure (p := Q)).comp_mul_left
    (c := 2 * Real.pi)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [zero_div, div_self hpi] at h
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one]
  simpa only [circleMap_two_pi_mul] using h

/-- For a one-variable polynomial `Q`, `∫_0^1 log |Q(e^{2π i s})| ds` is Mathlib's
logarithmic Mahler measure of `Q`. -/
theorem integral_log_norm_eval_circlePoint (Q : Polynomial ℂ) :
    ∫ s in Set.Icc (0 : ℝ) 1, Real.log ‖Q.eval (circlePoint s)‖ = Q.logMahlerMeasure := by
  simp_rw [← circleMap_two_pi_mul]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖Q.eval (circleMap 0 1 θ)‖)
      (by positivity), mul_zero, mul_one, Polynomial.logMahlerMeasure_def,
    Real.circleAverage_def, smul_eq_mul]

/-- The logarithmic Mahler measure of `Q ∈ ℂ[X]` is at least `log |lc(Q)|`. -/
theorem log_norm_leadingCoeff_le_logMahlerMeasure (Q : Polynomial ℂ) :
    Real.log ‖Q.leadingCoeff‖ ≤ Q.logMahlerMeasure := by
  rw [Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
  refine le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx ↦ ?_)
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
  exact Real.posLog_nonneg

/-- A nonzero `Q ∈ ℂ[X]` vanishes at `e^{2π i s}` only for countably many real `s`. -/
theorem countable_setOf_eval_circlePoint_eq_zero {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    {s : ℝ | Q.eval (circlePoint s) = 0}.Countable := by
  have hsub : {s : ℝ | Q.eval (circlePoint s) = 0} ⊆
      ⋃ z ∈ Q.roots.toFinset, {s | circlePoint s = z} := by
    intro s hs
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop,
      exists_eq_right']
    exact (Polynomial.mem_roots hQ).mpr hs
  refine (Set.Countable.biUnion Q.roots.toFinset.countable_toSet fun z _ ↦ ?_).mono hsub
  by_cases h : ∃ s₀, circlePoint s₀ = z
  · obtain ⟨s₀, rfl⟩ := h
    refine (Set.countable_range fun n : ℤ ↦ s₀ + n).mono fun s hs ↦ ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hs
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((s₀ + n : ℝ) : ℂ) = s := by
      apply mul_left_cancel₀ h2
      push_cast
      linear_combination -hn
    exact_mod_cast this
  · simp only [not_exists] at h
    simp [h]

variable {σ : Type*}

/-- The point `(e^{2π i tᵢ})_{i ∈ σ}` of the unit torus in `ℂ^σ`. -/
noncomputable def torusPoint (t : σ → ℝ) : σ → ℂ :=
  fun i ↦ Complex.exp (2 * Real.pi * Complex.I * t i)

/-- Unfolding `torusPoint`. -/
theorem torusPoint_apply (t : σ → ℝ) (i : σ) :
    torusPoint t i = Complex.exp (2 * Real.pi * Complex.I * t i) := by
  rw [torusPoint]

/-- The coordinates of `torusPoint t` are points of the unit circle. -/
theorem torusPoint_apply_eq_circlePoint (t : σ → ℝ) (i : σ) :
    torusPoint t i = circlePoint (t i) := by
  rw [torusPoint_apply, circlePoint]

/-- On the unit torus, `|P|` is bounded by the sum of the absolute values of the
coefficients of `P`. -/
theorem norm_eval_torusPoint_le (P : MvPolynomial σ ℂ) (t : σ → ℝ) :
    ‖MvPolynomial.eval (torusPoint t) P‖ ≤ ∑ d ∈ P.support, ‖P.coeff d‖ := by
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul, norm_prod]
  simp [norm_pow, torusPoint_apply_eq_circlePoint, norm_circlePoint]

/-- `t ↦ P(e^{2π i t})` is continuous. -/
theorem continuous_eval_torusPoint (P : MvPolynomial σ ℂ) :
    Continuous fun t : σ → ℝ ↦ MvPolynomial.eval (torusPoint t) P :=
  (MvPolynomial.continuous_eval P).comp
    (continuous_pi fun i ↦ continuous_circlePoint.comp (continuous_apply i))

/-- `t ↦ log |P(e^{2π i t})|` is measurable. -/
theorem measurable_log_norm_eval_torusPoint [Fintype σ] (P : MvPolynomial σ ℂ) :
    Measurable fun t : σ → ℝ ↦ Real.log ‖MvPolynomial.eval (torusPoint t) P‖ :=
  Real.measurable_log.comp (continuous_eval_torusPoint P).norm.measurable

/-- `torusPoint` commutes with prepending a coordinate. -/
theorem torusPoint_cons {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    torusPoint (Fin.cons s t : Fin (n + 1) → ℝ) = Fin.cons (circlePoint s) (torusPoint t) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

private theorem volume_cube_lt_top (ι : Type*) [Fintype ι] :
    volume (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) < ⊤ := by
  rw [volume_pi_pi]
  simp

private theorem abs_log_le_two_mul_posLog_sub_log {x S : ℝ} (hx : 0 ≤ x) (hxS : x ≤ S) :
    |Real.log x| ≤ 2 * Real.posLog S - Real.log x := by
  have h1 := Real.half_mul_log_add_log_abs (x := x)
  have h2 := Real.posLog_le_posLog (by linarith) hxS
  linarith

/-- For nonzero `P ∈ ℂ[x_0, …, x_{n-1}]`, the zero set of `t ↦ P(e^{2π i t})` is a null set
and `t ↦ log |P(e^{2π i t})|` is integrable on `[0,1]^n`. The proof is by induction on `n`,
expanding in the first variable and bounding the inner one-variable Mahler measure from below
by the logarithm of the leading coefficient and from above by the coefficient sum. -/
theorem volume_setOf_eval_eq_zero_and_integrableOn_fin (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (hP : P ≠ 0) :
    volume {t : Fin n → ℝ | MvPolynomial.eval (torusPoint t) P = 0} = 0 ∧
    IntegrableOn (fun t ↦ Real.log ‖MvPolynomial.eval (torusPoint t) P‖)
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  induction n with
  | zero =>
    have hc : ∀ t : Fin 0 → ℝ, MvPolynomial.eval (torusPoint t) P = P.coeff 0 := fun t ↦ by
      rw [P.eq_C_of_isEmpty]
      simp
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP (by rw [P.eq_C_of_isEmpty, h, map_zero])
    simp only [hc, hc0, Set.ofPred_false, measure_empty, true_and]
    exact integrableOn_const (volume_cube_lt_top _).ne
  | succ n ih =>
    set F := MvPolynomial.finSuccEquiv ℂ n P with hF
    have hF0 : F ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ n).injective).mpr hP
    set a := F.leadingCoeff with ha
    have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0
    obtain ⟨iha_b, iha_a⟩ := ih a ha0
    set Q : (Fin n → ℝ) → Polynomial ℂ := fun y ↦ F.map (MvPolynomial.eval (torusPoint y))
      with hQ
    have hQeval : ∀ s y, MvPolynomial.eval (torusPoint (Fin.cons s y : Fin (n + 1) → ℝ)) P =
        (Q y).eval (circlePoint s) := fun s y ↦ by
      rw [torusPoint_cons, MvPolynomial.eval_eq_eval_mv_eval']
    have hQlc : ∀ y, MvPolynomial.eval (torusPoint y) a ≠ 0 →
        (Q y).leadingCoeff = MvPolynomial.eval (torusPoint y) a ∧ Q y ≠ 0 := fun y hy ↦ by
      have h : (Q y).leadingCoeff = MvPolynomial.eval (torusPoint y) a :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval (torusPoint y)) hy
      refine ⟨h, fun h0 ↦ hy ?_⟩
      rw [← h, h0, Polynomial.leadingCoeff_zero]
    have hae : ∀ᵐ y : Fin n → ℝ, MvPolynomial.eval (torusPoint y) a ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp iha_b
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm with he_def
    have hem : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm _
    have he : ∀ x, e x = Fin.cons x.1 x.2 := fun x ↦ by
      simp [he_def, MeasurableEquiv.piFinSuccAbove_symm_apply]
    constructor
    · have hZ : MeasurableSet {t : Fin (n + 1) → ℝ | MvPolynomial.eval (torusPoint t) P = 0} :=
        (isClosed_eq (continuous_eval_torusPoint P) continuous_const).measurableSet
      rw [← hem.measure_preimage hZ.nullMeasurableSet,
        Measure.prod_apply_symm (hem.measurable hZ)]
      refine (lintegral_congr_ae (hae.mono fun y hy ↦ ?_)).trans lintegral_zero
      have hset : (fun x ↦ (x, y)) ⁻¹' (e ⁻¹' {t | MvPolynomial.eval (torusPoint t) P = 0}) =
          {s : ℝ | (Q y).eval (circlePoint s) = 0} := by
        ext s
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, he, hQeval]
      rw [hset]
      exact (countable_setOf_eval_circlePoint_eq_zero (hQlc y hy).2).measure_zero _
    · rw [← hem.integrableOn_comp_preimage e.measurableEmbedding]
      have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) =
          Set.Icc 0 1 ×ˢ Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
        ext ⟨s, y⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Fin.forall_fin_succ, he,
          Fin.cons_zero, Fin.cons_succ]
      set G : ℝ × (Fin n → ℝ) → ℝ :=
        (fun t ↦ Real.log ‖MvPolynomial.eval (torusPoint t) P‖) ∘ e with hG
      have hGeval : ∀ s y, G (s, y) = Real.log ‖(Q y).eval (circlePoint s)‖ := fun s y ↦ by
        simp only [hG, Function.comp_apply, he, hQeval]
      have hGm : StronglyMeasurable G :=
        ((measurable_log_norm_eval_torusPoint P).comp e.measurable).stronglyMeasurable
      rw [hpre, IntegrableOn, ← Measure.prod_restrict,
        integrable_prod_iff' hGm.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
      · simp only [hGeval]
        exact integrableOn_log_norm_eval_circlePoint (Q y)
      set S := ∑ d ∈ P.support, ‖P.coeff d‖ with hS
      have : IsFiniteMeasure (volume.restrict (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :=
        isFiniteMeasure_restrict.mpr (volume_cube_lt_top _).ne
      refine Integrable.mono' ((integrable_const (2 * Real.posLog S)).sub iha_a)
        (hGm.norm.integral_prod_left').aestronglyMeasurable
        (ae_restrict_of_ae (hae.mono fun y hy ↦ ?_))
      obtain ⟨hlc, hQ0⟩ := hQlc y hy
      have hint := integrableOn_log_norm_eval_circlePoint (Q y)
      have hle : ∀ s, ‖G (s, y)‖ ≤ 2 * Real.posLog S - G (s, y) := fun s ↦ by
        rw [Real.norm_eq_abs]
        refine abs_log_le_two_mul_posLog_sub_log (norm_nonneg _) ?_
        exact norm_eval_torusPoint_le P _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ s in Set.Icc (0 : ℝ) 1, ‖G (s, y)‖
          ≤ ∫ s in Set.Icc (0 : ℝ) 1, (2 * Real.posLog S - G (s, y)) := by
            refine integral_mono ?_ ?_ hle
            · simp only [hGeval]
              exact hint.norm
            · simp only [hGeval]
              exact (integrable_const _).sub hint
        _ = 2 * Real.posLog S - (Q y).logMahlerMeasure := by
            simp only [hGeval]
            rw [integral_sub (integrable_const _) hint, integral_const,
              integral_log_norm_eval_circlePoint]
            simp
        _ ≤ 2 * Real.posLog S - Real.log ‖MvPolynomial.eval (torusPoint y) a‖ := by
            rw [← hlc]
            linarith [log_norm_leadingCoeff_le_logMahlerMeasure (Q y)]

variable [Fintype σ]

/-- For nonzero `P ∈ ℂ[x_i : i ∈ σ]`, the zero set of `t ↦ P(e^{2π i t})` is a null set
and `t ↦ log |P(e^{2π i t})|` is integrable on `[0,1]^σ`. -/
theorem volume_setOf_eval_eq_zero_and_integrableOn {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) :
    volume {t : σ → ℝ | MvPolynomial.eval (torusPoint t) P = 0} = 0 ∧
    IntegrableOn (fun t ↦ Real.log ‖MvPolynomial.eval (torusPoint t) P‖)
      (Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1) := by
  set e := Fintype.equivFin σ
  have hP' : MvPolynomial.rename e P ≠ 0 :=
    (MvPolynomial.rename_injective e e.injective).ne_iff.mpr (by simpa using hP)
  obtain ⟨hb, ha⟩ := volume_setOf_eval_eq_zero_and_integrableOn_fin _ _ hP'
  set φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card σ) ↦ ℝ) e with hφ
  have hφm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card σ) ↦ ℝ) e
  have hφapp : ∀ (t : σ → ℝ) (i : σ), φ t (e i) = t i := fun t i ↦ by
    rw [hφ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have heval : ∀ t : σ → ℝ, MvPolynomial.eval (torusPoint (φ t)) (MvPolynomial.rename e P) =
      MvPolynomial.eval (torusPoint t) P := fun t ↦ by
    have hcomp : torusPoint (φ t) ∘ e = torusPoint t := by
      funext i
      simp only [Function.comp_apply, torusPoint, hφapp]
    rw [MvPolynomial.eval_rename, hcomp]
  constructor
  · have hZ : MeasurableSet {u : Fin (Fintype.card σ) → ℝ |
        MvPolynomial.eval (torusPoint u) (MvPolynomial.rename e P) = 0} :=
      (isClosed_eq (continuous_eval_torusPoint _) continuous_const).measurableSet
    rw [← hφm.measure_preimage hZ.nullMeasurableSet] at hb
    simpa only [Set.preimage, Set.mem_ofPred_eq, heval] using hb
  · have hpre : φ ⁻¹' (Set.univ.pi fun _ : Fin (Fintype.card σ) ↦ Set.Icc (0 : ℝ) 1) =
        Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      rw [← e.forall_congr_right]
      simp only [hφapp]
    rw [← hφm.integrableOn_comp_preimage φ.measurableEmbedding, hpre] at ha
    simpa only [Function.comp_def, heval] using ha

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
      (Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1) :=
  (volume_setOf_eval_eq_zero_and_integrableOn hP).2

/-- **Additivity of the logarithmic Mahler measure.** For nonzero `P, Q`,
`m(PQ) = m(P) + m(Q)`. (Brunault–Zudilin, §3.1, p. 30.) -/
theorem logMahlerMeasure_mul {P Q : MvPolynomial σ ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    logMahlerMeasure (P * Q) = logMahlerMeasure P + logMahlerMeasure Q := by
  obtain ⟨hPb, hPi⟩ := volume_setOf_eval_eq_zero_and_integrableOn hP
  obtain ⟨hQb, hQi⟩ := volume_setOf_eval_eq_zero_and_integrableOn hQ
  rw [logMahlerMeasure_def, logMahlerMeasure_def, logMahlerMeasure_def, ← integral_add hPi hQi]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hPb, measure_eq_zero_iff_ae_notMem.mp hQb]
    with t hPt hQt
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hPt) (norm_ne_zero_iff.mpr hQt)]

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
  obtain rfl : ‹Fintype σ› = Unique.fintype := Subsingleton.elim _ _
  set Q := MvPolynomial.uniqueAlgEquiv ℂ σ P with hQ
  set F : ℝ → ℝ := fun θ ↦ Real.log ‖Q.eval (circleMap 0 1 θ)‖ with hF
  have heval : ∀ t : σ → ℝ, MvPolynomial.eval (torusPoint t) P = Q.eval (torusPoint t default) :=
    fun t ↦ by
      rw [hQ, Polynomial.eval, MvPolynomial.eval₂_uniqueAlgEquiv]
      rfl
  have hpre : (MeasurableEquiv.funUnique σ ℝ) ⁻¹' Set.Icc 0 1 =
      Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ_pi, Unique.forall_iff]
    rfl
  have h1 : logMahlerMeasure P = ∫ x in Set.Icc (0 : ℝ) 1, F (2 * Real.pi * x) := by
    have := (volume_preserving_funUnique σ ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique σ ℝ).measurableEmbedding (fun x ↦ F (2 * Real.pi * x))
      (Set.Icc 0 1)
    rw [hpre] at this
    rw [logMahlerMeasure, ← this]
    congr 1
    funext t
    rw [heval, hF]
    simp only [circleMap_zero, torusPoint, Complex.ofReal_one, one_mul,
      MeasurableEquiv.funUnique_apply]
    congr 4
    push_cast
    ring
  rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left F (by positivity), mul_zero, mul_one,
    Polynomial.logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]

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
