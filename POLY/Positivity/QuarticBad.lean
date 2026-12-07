/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Positivity.QuarticCoords

import Mathlib.Analysis.Analytic.Polynomial
import POLY.Positivity.QuadricNet
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hilbert's theorem on positive definite ternary quartics

A positive definite real ternary quartic form is a sum of three squares of quadratic forms. The
proof is the continuity argument of Hilbert in the form of Pfister and Scheiderer: the set of
sums of three squares is closed (`POLY.MvPolynomial.isClosed_range_sumSqMap`), and it is a
neighbourhood of every sum `∑ gᵢ²` whose terms have no common complex zero
(`POLY.MvPolynomial.range_sumSqMap_mem_nhds`). For a positive definite sum `∑ gᵢ²` whose terms do
have a common zero `z ∈ ℂ³ ∖ ℝ³`, the plane of `ℝ³` spanned by the real and imaginary parts of `z`
shows that the quartic lies in the image of one of three polynomial maps from `ℝ¹³`. The cones
over these images with apex `x⁴ + y⁴ + z⁴` have Hausdorff dimension at most `14`, so their
complement is dense in the `15`-dimensional space of quartic forms. Away from these cones, the
segment from `x⁴ + y⁴ + z⁴` to a positive definite quartic stays in the set of sums of three
squares.

## Main results

* `POLY.MvPolynomial.mem_range_sumSqMap_of_pos`: every positive definite quartic form is a sum
  of three squares of quadratic forms.
-/

public section

open MvPolynomial Finsupp

namespace POLY

namespace MvPolynomial

/-- The parameters of the charts: `α, β, p, r, c, l₀, l₁` and a quadratic form. -/
private abbrev ChartIdx := Fin 7 ⊕ FormIdx 2

/-- The generic quartic in the ideal `(m, N)²` where `m = x₂ - α x₀ - β x₁` and
`N = x₀² + p x₀ x₁ + r x₁²`, with the parameters as variables of the coefficient ring. -/
private noncomputable def chartPsi : MvPolynomial (Fin 3) (MvPolynomial ChartIdx ℝ) :=
  let P : Fin 7 → MvPolynomial (Fin 3) (MvPolynomial ChartIdx ℝ) := fun k => C (X (Sum.inl k))
  let Y := X 2 - P 0 * X 0 - P 1 * X 1
  let N := X 0 ^ 2 + P 2 * X 0 * X 1 + P 3 * X 1 ^ 2
  P 4 * N ^ 2 + Y * N * (P 5 * X 0 + P 6 * X 1) +
    Y ^ 2 * ∑ v : FormIdx 2, C (X (Sum.inr v)) * (X 0 ^ v.1 0 * X 1 ^ v.1 1 * Y ^ v.1 2)

/-- The quartic of the chart at the parameter `u`. -/
private noncomputable def chartPoly (u : ChartIdx → ℝ) : MvPolynomial (Fin 3) ℝ :=
  map (eval u) chartPsi

private theorem aeval_formPoly {d : ℕ} (Y : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (c : FormIdx d → ℝ) :
    aeval Y (formPoly d c) = ∑ v, C (c v) * (Y 0 ^ v.1 0 * Y 1 ^ v.1 1 * Y 2 ^ v.1 2) := by
  rw [formPoly_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, algebraMap_eq]
  simp [FormIdx.exp]

private theorem chartPoly_eq (u : ChartIdx → ℝ) :
    chartPoly u =
      let Y := X 2 - C (u (.inl 0)) * X 0 - C (u (.inl 1)) * X 1
      let N := X 0 ^ 2 + C (u (.inl 2)) * X 0 * X 1 + C (u (.inl 3)) * X 1 ^ 2
      C (u (.inl 4)) * N ^ 2 + Y * N * (C (u (.inl 5)) * X 0 + C (u (.inl 6)) * X 1) +
        Y ^ 2 * aeval ![X 0, X 1, Y] (formPoly 2 (u ∘ Sum.inr)) := by
  dsimp only
  rw [aeval_formPoly]
  simp [chartPoly, chartPsi]

private theorem differentiable_coeff_chartPoly (σ : Equiv.Perm (Fin 3)) :
    Differentiable ℝ fun u => formCoord 4 (rename σ (chartPoly u)) := by
  have h (u : ChartIdx → ℝ) : formCoord 4 (rename σ (chartPoly u)) =
      fun v => eval u ((rename σ chartPsi).coeff (FormIdx.exp v)) := by
    ext v
    rw [formCoord_apply, chartPoly, ← map_rename, coeff_map]
  simp only [h]
  exact differentiable_pi.2 fun v u =>
    (AnalyticOnNhd.eval_mvPolynomial _ u (Set.mem_univ _)).differentiableAt

private theorem eq_of_quadratic_root {A B C : ℝ} {t : ℂ} (ht : t.im ≠ 0)
    (h : (A : ℂ) * t ^ 2 + B * t + C = 0) :
    B = A * (-2 * t.re) ∧ C = A * (t.re ^ 2 + t.im ^ 2) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im, add_zero,
    Complex.zero_im] at hre him
  have hB : B = A * (-2 * t.re) := by
    have h2 : (2 * A * t.re + B) * t.im = 0 := by linear_combination him
    linear_combination (mul_eq_zero.1 h2).resolve_right ht
  exact ⟨hB, by linear_combination hre - t.re * hB⟩

/-- A ternary quadratic form whose complexification vanishes at a point `z` with `z₂ = α z₀ + β z₁`
and `z₀ / z₁ = t ∉ ℝ` has the shape `a N + m ℓ` with `m = x₂ - α x₀ - β x₁`,
`N = x₀² - 2 Re(t) x₀ x₁ + |t|² x₁²` and a linear form `ℓ`. -/
private theorem exists_eq_chart_of_eval_eq_zero {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 2) {z : Fin 3 → ℂ} (hz : eval z (map Complex.ofRealHom g) = 0)
    {α β : ℝ} (hz2 : z 2 = α * z 0 + β * z 1) (hz1 : z 1 ≠ 0) (ht : (z 0 / z 1).im ≠ 0) :
    ∃ a l m n : ℝ, g = C a * (X 0 ^ 2 + C (-2 * (z 0 / z 1).re) * X 0 * X 1 +
      C ((z 0 / z 1).re ^ 2 + (z 0 / z 1).im ^ 2) * X 1 ^ 2) +
      (X 2 - C α * X 0 - C β * X 1) * (C l * X 0 + C m * X 1 + C n *
        (X 2 - C α * X 0 - C β * X 1)) := by
  have hq := eq_sum_quadCoeff hg
  set q := quadCoeff g
  have h10 : q 1 0 = q 0 1 := quadCoeff_comm _ 1 0
  have h20 : q 2 0 = q 0 2 := quadCoeff_comm _ 2 0
  have h21 : q 2 1 = q 1 2 := quadCoeff_comm _ 2 1
  rw [hq] at hz
  simp only [Fin.sum_univ_three, map_add, map_mul, map_C, map_X, eval_C, eval_X,
    Complex.ofRealHom_eq_coe, h10, h20, h21, hz2] at hz
  have hroot : ((q 0 0 + 2 * α * q 0 2 + α ^ 2 * q 2 2 : ℝ) : ℂ) * (z 0 / z 1) ^ 2 +
      ((2 * q 0 1 + 2 * β * q 0 2 + 2 * α * q 1 2 + 2 * α * β * q 2 2 : ℝ) : ℂ) * (z 0 / z 1) +
      ((q 1 1 + 2 * β * q 1 2 + β ^ 2 * q 2 2 : ℝ) : ℂ) = 0 := by
    have hz1' : z 1 ^ 2 ≠ 0 := pow_ne_zero 2 hz1
    refine (mul_eq_zero.1 (?_ : _ * z 1 ^ 2 = 0)).resolve_right hz1'
    field_simp
    push_cast
    linear_combination hz
  obtain ⟨hB, hC⟩ := eq_of_quadratic_root ht hroot
  refine ⟨q 0 0 + 2 * α * q 0 2 + α ^ 2 * q 2 2, 2 * q 0 2 + 2 * α * q 2 2,
    2 * q 1 2 + 2 * β * q 2 2, q 2 2, ?_⟩
  have hB' := congrArg (C : ℝ → MvPolynomial (Fin 3) ℝ) hB
  have hC' := congrArg (C : ℝ → MvPolynomial (Fin 3) ℝ) hC
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat] at hB' hC' ⊢
  rw [hq]
  simp only [Fin.sum_univ_three, h10, h20, h21]
  linear_combination (X 0 * X 1) * hB' + X 1 ^ 2 * hC'

private theorem exists_chartPoly_of_det_ne_zero {G : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hG : ∀ i, (G i).IsHomogeneous 2) {z : Fin 3 → ℂ}
    (hz : ∀ i, eval z (map Complex.ofRealHom (G i)) = 0)
    (hD : (z 0).re * (z 1).im - (z 1).re * (z 0).im ≠ 0) :
    ∃ u, ∑ i, G i ^ 2 = chartPoly u := by
  set D := (z 0).re * (z 1).im - (z 1).re * (z 0).im
  set α := ((z 2).re * (z 1).im - (z 1).re * (z 2).im) / D
  set β := ((z 0).re * (z 2).im - (z 2).re * (z 0).im) / D
  have hz2 : z 2 = α * z 0 + β * z 1 := by
    apply Complex.ext <;> simp [α, β] <;> field_simp <;> ring
  have hz1 : z 1 ≠ 0 := fun h => hD (by simp [D, h])
  have ht : (z 0 / z 1).im ≠ 0 := by
    have : (z 0 / z 1).im = -D / Complex.normSq (z 1) := by
      simp only [Complex.div_im, D]; ring
    rw [this]
    exact div_ne_zero (neg_ne_zero.2 hD) (Complex.normSq_pos.2 hz1).ne'
  choose a l m n hkey using fun i =>
    exists_eq_chart_of_eval_eq_zero (hG i) (hz i) hz2 hz1 ht
  set p := -2 * (z 0 / z 1).re
  set r := (z 0 / z 1).re ^ 2 + (z 0 / z 1).im ^ 2
  obtain ⟨Q, hQdef⟩ : ∃ Q : MvPolynomial (Fin 3) ℝ,
      Q = ∑ i, (C (l i) * X 0 + C (m i) * X 1 + C (n i) * X 2) ^ 2 +
    C (2 * ∑ i, a i * n i) * (X 0 ^ 2 + C p * X 0 * X 1 + C r * X 1 ^ 2) := ⟨_, rfl⟩
  have hQ : Q.IsHomogeneous 2 := by
    rw [hQdef]
    refine IsHomogeneous.add (IsHomogeneous.sum _ _ _ fun i _ => ?_) (IsHomogeneous.C_mul ?_ _)
    · exact (((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
        (isHomogeneous_C_mul_X _ _)).pow 2
    · refine ((isHomogeneous_X_pow _ 2).add ?_).add ?_
      · exact (isHomogeneous_C_mul_X (R := ℝ) p 0).mul (isHomogeneous_X ℝ (1 : Fin 3))
      · simpa using (isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 2).C_mul r
  refine ⟨Sum.elim ![α, β, p, r, ∑ i, a i ^ 2, 2 * ∑ i, a i * l i, 2 * ∑ i, a i * m i]
    (formCoord 2 Q), ?_⟩
  rw [chartPoly_eq]
  dsimp only
  rw [Sum.elim_comp_inr, formPoly_formCoord hQ, hQdef]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_add, map_pow, map_mul, aeval_C, aeval_X, algebraMap_eq, Fin.sum_univ_three,
    map_ofNat]
  rw [hkey 0, hkey 1, hkey 2]
  ring

private theorem eval_map_ofReal (x : Fin 3 → ℝ) (G : MvPolynomial (Fin 3) ℝ) :
    eval (fun j => (x j : ℂ)) (map Complex.ofRealHom G) = eval x G := by
  rw [eval_map]
  exact (eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x G).symm

/-- The charts covering the bad quartics. -/
private noncomputable def badMap (k : Fin 3) (u : ChartIdx → ℝ) : FormIdx 4 → ℝ :=
  formCoord 4 (rename (Equiv.swap k 2) (chartPoly u))

private theorem exists_badMap_of_swap {G : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hG : ∀ i, (G i).IsHomogeneous 2) {z : Fin 3 → ℂ}
    (hz : ∀ i, eval z (map Complex.ofRealHom (G i)) = 0) (k : Fin 3)
    (hD : (z (Equiv.swap k 2 0)).re * (z (Equiv.swap k 2 1)).im -
      (z (Equiv.swap k 2 1)).re * (z (Equiv.swap k 2 0)).im ≠ 0) :
    ∃ u, formCoord 4 (∑ i, G i ^ 2) = badMap k u := by
  set σ := Equiv.swap k (2 : Fin 3)
  have hσ (p : MvPolynomial (Fin 3) ℝ) : rename σ (rename σ p) = p := by
    rw [rename_rename, show ⇑σ ∘ ⇑σ = id from funext fun j => Equiv.swap_apply_self _ _ _,
      rename_id_apply]
  obtain ⟨u, hu⟩ := exists_chartPoly_of_det_ne_zero (G := fun i => rename σ (G i))
    (z := z ∘ σ) (fun i => (hG i).rename_isHomogeneous) (fun i => by
      rw [map_rename, eval_rename, Function.comp_assoc,
        show ⇑σ ∘ ⇑σ = id from funext fun j => Equiv.swap_apply_self _ _ _]
      exact hz i) hD
  refine ⟨u, ?_⟩
  rw [badMap, ← hu, map_sum (rename σ)]
  simp only [map_pow, hσ]

/-- A positive definite sum of squares of quadratic forms with a common zero in `ℂ³ ∖ {0}` lies in
the image of one of the three charts `badMap k`. -/
private theorem exists_badMap {G : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hG : ∀ i, (G i).IsHomogeneous 2) {z : Fin 3 → ℂ} (hz0 : z ≠ 0)
    (hz : ∀ i, eval z (map Complex.ofRealHom (G i)) = 0)
    (hreal : ∀ x : Fin 3 → ℝ, (∀ i, eval x (G i) = 0) → x = 0) :
    ∃ k u, formCoord 4 (∑ i, G i ^ 2) = badMap k u := by
  by_cases h2 : (z 0).re * (z 1).im - (z 1).re * (z 0).im ≠ 0
  · exact ⟨2, exists_badMap_of_swap hG hz 2 (by simpa using h2)⟩
  by_cases h0 : (z 2).re * (z 1).im - (z 1).re * (z 2).im ≠ 0
  · exact ⟨0, exists_badMap_of_swap hG hz 0 (by simpa [Equiv.swap_apply_of_ne_of_ne] using h0)⟩
  by_cases h1 : (z 0).re * (z 2).im - (z 2).re * (z 0).im ≠ 0
  · exact ⟨1, exists_badMap_of_swap hG hz 1 (by simpa [Equiv.swap_apply_of_ne_of_ne] using h1)⟩
  exfalso
  push Not at h0 h1 h2
  by_cases hb : ∀ j, (z j).im = 0
  · have hza : z = fun j => ((z j).re : ℂ) := funext fun j => Complex.ext (by simp) (by simp [hb])
    have ha : (fun j => (z j).re) = 0 := hreal _ fun i => by
      have := hz i
      rw [hza, eval_map_ofReal] at this
      exact_mod_cast this
    exact hz0 (by rw [hza]; ext j; simp [congrFun ha j])
  · push Not at hb
    obtain ⟨j, hj⟩ := hb
    have hab (i : Fin 3) : (z i).re = (z j).re / (z j).im * (z i).im := by
      rw [div_mul_eq_mul_div, eq_div_iff hj]
      fin_cases i <;> fin_cases j <;> simp at * <;> linarith
    have hzb : z = ((z j).re / (z j).im + Complex.I) • fun i => ((z i).im : ℂ) :=
      funext fun i => Complex.ext (by simp [hab i]) (by simp)
    have hne : ((z j).re / (z j).im + Complex.I : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero _ fun h => by simpa using congrArg Complex.im h
    refine hj (congrFun (hreal (fun i => (z i).im) fun i => ?_) j)
    have := hz i
    rw [hzb, ((hG i).map _).eval_smul, eval_map_ofReal] at this
    exact_mod_cast (mul_eq_zero.1 this).resolve_left hne

/-! ### The base point `x⁴ + y⁴ + z⁴` -/

/-- The triple `(x₀², x₁², x₂²)`. -/
private noncomputable def baseTriple : Fin 3 → FormIdx 2 → ℝ := fun i => formCoord 2 (X i ^ 2)

private theorem formPoly_baseTriple (i : Fin 3) : formPoly 2 (baseTriple i) = X i ^ 2 :=
  formPoly_formCoord (isHomogeneous_X_pow i 2)

private theorem formPoly_sumSqMap_baseTriple :
    formPoly 4 (sumSqMap baseTriple) = ∑ i, X i ^ 4 := by
  simp only [formPoly_sumSqMap, formPoly_baseTriple, ← pow_mul]

/-- Every representation of `x⁴ + y⁴ + z⁴` as a sum of three squares has no common complex zero,
since `x⁴ + y⁴ + z⁴` has no singular point. -/
private theorem eq_zero_of_sumSqMap_eq_base {g : Fin 3 → FormIdx 2 → ℝ}
    (hg : sumSqMap g = sumSqMap baseTriple) (z : Fin 3 → ℂ)
    (hz : ∀ i, eval z (map Complex.ofRealHom (formPoly 2 (g i))) = 0) : z = 0 := by
  have hsum : ∑ i, map Complex.ofRealHom (formPoly 2 (g i)) ^ 2 = ∑ i, X i ^ 4 := by
    have := congrArg (map Complex.ofRealHom) (congrArg (formPoly 4) hg)
    rw [formPoly_sumSqMap_baseTriple, formPoly_sumSqMap] at this
    simpa using this
  funext j
  have h := congrArg (fun p => eval z (pderiv j p)) hsum
  simp only [map_sum, Derivation.leibniz_pow, pderiv_X, map_nsmul, smul_eq_mul, map_mul,
    map_pow, hz, Pi.single_apply] at h
  simp at h
  simpa using h

/-! ### Positive definite forms -/

private theorem eval_formPoly {d : ℕ} (x : Fin 3 → ℝ) (c : FormIdx d → ℝ) :
    eval x (formPoly d c) = ∑ v, c v * (x 0 ^ v.1 0 * x 1 ^ v.1 1 * x 2 ^ v.1 2) := by
  rw [formPoly_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [FormIdx.exp]

/-- The positive definite quartic forms form an open set. -/
private theorem isOpen_pos :
    IsOpen {y : FormIdx 4 → ℝ | ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < eval x (formPoly 4 y)} := by
  have hF : Continuous fun q : (FormIdx 4 → ℝ) × (Fin 3 → ℝ) => eval q.2 (formPoly 4 q.1) := by
    simp only [eval_formPoly]
    fun_prop
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hS := isCompact_sphere (0 : Fin 3 → ℝ) 1
  have hev := hS.eventually_forall_of_forall_eventually (x₀ := y)
    (P := fun y' x => 0 < eval x (formPoly 4 y')) fun x hx =>
      continuousAt_const.eventually_lt hF.continuousAt
        (hy x (by rintro rfl; simp at hx))
  filter_upwards [hev] with y' hy' x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hx', (isHomogeneous_formPoly _).eval_smul]
  refine mul_pos (by positivity) (hy' _ ?_)
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

/-! ### The cones over the bad charts -/

/-- The cone with apex `x⁴ + y⁴ + z⁴` over the chart `badMap k`. -/
private noncomputable def badCone (k : Fin 3) (q : ℝ × (ChartIdx → ℝ)) : FormIdx 4 → ℝ :=
  sumSqMap baseTriple + q.1 • (badMap k q.2 - sumSqMap baseTriple)

private theorem dense_compl_badCone : Dense (⋃ k, Set.range (badCone k))ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  have hfin : Module.finrank ℝ (ℝ × (ChartIdx → ℝ)) = 14 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin, card_formIdx_two]
  rw [Module.finrank_fintype_fun_eq_card, card_formIdx_four, dimH_iUnion]
  refine lt_of_le_of_lt (iSup_le fun k => ?_) (by norm_num : ((14 : ℕ) : ENNReal) < (15 : ℕ))
  rw [← hfin]
  refine Differentiable.dimH_range_le ?_
  have hb : Differentiable ℝ (badMap k) := differentiable_coeff_chartPoly _
  unfold badCone
  fun_prop

/-! ### The continuity argument -/

private theorem mem_range_of_notMem_badCone {y : FormIdx 4 → ℝ}
    (hy : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < eval x (formPoly 4 y))
    (hZ : y ∉ ⋃ k, Set.range (badCone k)) : y ∈ Set.range sumSqMap := by
  set y₀ := sumSqMap baseTriple
  set γ : ℝ → FormIdx 4 → ℝ := fun t => y₀ + t • (y - y₀)
  have hγ : Continuous γ := by fun_prop
  set A := γ ⁻¹' Set.range sumSqMap
  have hA : IsClosed A := isClosed_range_sumSqMap.preimage hγ
  have hpos₀ (x : Fin 3 → ℝ) (hx : x ≠ 0) : 0 < eval x (formPoly 4 y₀) := by
    rw [formPoly_sumSqMap_baseTriple]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    simp only [map_sum, map_pow, eval_X]
    exact lt_of_lt_of_le (Even.pow_pos (n := 4) (by decide) hj)
      (Finset.single_le_sum (f := fun i => x i ^ 4) (fun i _ => by positivity)
        (Finset.mem_univ j))
  suffices Set.Icc (0 : ℝ) 1 ⊆ A by
    simpa [γ, A] using this ⟨zero_le_one, le_rfl⟩
  refine (hA.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
    ⟨baseTriple, by simp [γ, y₀]⟩ fun t ⟨⟨g, hg⟩, ht₀, ht₁⟩ => ?_
  refine nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds ?_)
  rw [← hg]
  refine range_sumSqMap_mem_nhds fun z hz => ?_
  rcases ht₀.eq_or_lt with rfl | htpos
  · exact eq_zero_of_sumSqMap_eq_base (by simpa [γ, y₀] using hg) z hz
  by_contra hz0
  have hev (x : Fin 3 → ℝ) : eval x (formPoly 4 (γ t)) =
      (1 - t) * eval x (formPoly 4 y₀) + t * eval x (formPoly 4 y) := by
    simp only [γ, map_add, map_smul, map_sub, smul_eval]
    ring
  have hreal (x : Fin 3 → ℝ) (hx : ∀ i, eval x (formPoly 2 (g i)) = 0) : x = 0 := by
    by_contra hx0
    have h1 : eval x (formPoly 4 (γ t)) = 0 := by
      rw [← hg, formPoly_sumSqMap]
      simp [hx]
    rw [hev] at h1
    have := hpos₀ x hx0
    have := hy x hx0
    nlinarith
  obtain ⟨k, u, hku⟩ := exists_badMap (fun i => isHomogeneous_formPoly (g i)) hz0 hz hreal
  rw [← formPoly_sumSqMap, formCoord_formPoly, hg] at hku
  refine hZ (Set.mem_iUnion.2 ⟨k, ⟨(t⁻¹, u), ?_⟩⟩)
  rw [badCone, ← hku]
  simp only [γ, y₀]
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, add_sub_cancel]

/-- **Hilbert's theorem on ternary quartics**, in coordinates: every positive definite real
ternary quartic form is a sum of three squares of quadratic forms. This is the analytic step of
the proof over `ℝ`; the statement over every real closed field is
`POLY.MvPolynomial.exists_sum_three_sq_of_pos`. -/
theorem mem_range_sumSqMap_of_pos {y : FormIdx 4 → ℝ}
    (hy : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < eval x (formPoly 4 y)) : y ∈ Set.range sumSqMap := by
  have hsub := dense_compl_badCone.open_subset_closure_inter isOpen_pos
  refine (closure_minimal (fun y' hy' => ?_) isClosed_range_sumSqMap) (hsub hy)
  exact mem_range_of_notMem_badCone hy'.1 hy'.2

end MvPolynomial

end POLY
