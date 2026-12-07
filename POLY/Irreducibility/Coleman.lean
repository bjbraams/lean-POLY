/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Multiplicity
public import TauCeti.NumberTheory.NewtonPolygon.Mul
public import TauCeti.NumberTheory.Padics.LogGauge

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Analysis.Convex.Sequence.Vertex

/-!
# Coleman's Newton polygon of the truncated exponential series

For a prime `p` and `n ≥ 1`, the `p`-adic Newton polygon of the truncated exponential series
`expTrunc n = ∑_{k ≤ n} xᵏ / k!` has its vertices at the points `N_t = pᵗ ⌊n / pᵗ⌋`, and on the
segment `[N_{t+1}, N_t]` it has slope `σ_t = -(pᵗ - 1) / ((p - 1) pᵗ)`, whose denominator is
`pᵗ`. The proof compares the coefficient valuations `-v_p(j!)` with these lines through
Legendre's formula `(p - 1) v_p(j!) = j - s_p(j)`, where `s_p` is the base-`p` digit sum.

If `pᵏ ∣ n`, then `N_t = n` for `t ≤ k`, so every slope is some `σ_t` with `t ≥ k`. For any
factor `g` of `expTrunc n`, the multiplicity of a slope `σ` among the slopes of `g` times `σ` is
an integer, so the multiplicity of `σ_t` is divisible by `pᵗ`; summing, `pᵏ` divides the degree
of `g`. Hence `n` divides the degree of every factor, and `expTrunc n` is irreducible over `ℚ`
(Schur's theorem, in Coleman's proof).

The Newton polygon machinery is TauCeti's: `Polynomial.newtonPolygon`,
`Polynomial.newtonSlopes`, `Polynomial.le_newtonPolygon`, `Polynomial.newtonSlopes_le_of_dvd`,
`Polynomial.count_newtonSlopes_of_isFiniteFace`, `TauCeti.IsLowerConvexEnvelope` and the real
`p`-adic valuation `TauCeti.padicRealValuation`.

## Main definitions

* `POLY.Polynomial.expTrunc n`: the truncated exponential series of order `n`.
* `POLY.Polynomial.padicRealValuationRat p`: the `p`-adic valuation on `ℚ` with real values.
* `POLY.Polynomial.expTruncSlope p t`: the slope `σ_t`.

## Main results

* `POLY.Polynomial.exists_eq_expTruncSlope_of_mem_newtonSlopes`: Coleman's description of the
  slopes.
* `POLY.Polynomial.dvd_natDegree_of_dvd_expTrunc`: `n` divides the degree of every factor.
* `POLY.Polynomial.irreducible_expTrunc`: Schur's theorem.

## References

* R. F. Coleman, *On the Galois groups of the exponential Taylor polynomials*, Enseign. Math.
  33 (1987), 183–189.
* V. V. Prasolov, *Polynomials*, Springer (2004), Example 2.1.6, p. 51 (statement).
-/

public section

namespace POLY

namespace Nat

/-- If `r < pᵗ`, the base-`p` digit sum of `r + pᵗ q` is the digit sum of `r` plus that of
`q`. -/
theorem digits_sum_add_pow_mul {p : ℕ} (hp : 1 < p) {t r : ℕ} (hr : r < p ^ t) (q : ℕ) :
    (p.digits (r + p ^ t * q)).sum = (p.digits r).sum + (p.digits q).sum := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hlen : (p.digits r).length ≤ t := (Nat.digits_length_le_iff hp r).2 hr
  have := Nat.digits_append_zeroes_append_digits (k := t - (p.digits r).length) (n := r) hp hq
  rw [Nat.add_sub_cancel' hlen] at this
  rw [← this, List.sum_append, List.sum_append, List.sum_replicate, smul_zero, add_zero]

/-- The multiplicity of `p` in `x!` is monotone in `x`. -/
theorem multiplicity_factorial_mono {p : ℕ} (hp : p.Prime) {x y : ℕ} (hxy : x ≤ y) :
    multiplicity p x.factorial ≤ multiplicity p y.factorial := by
  refine FiniteMultiplicity.le_multiplicity_of_pow_dvd ?_
    ((pow_multiplicity_dvd _ _).trans (Nat.factorial_dvd_factorial hxy))
  exact Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, Nat.factorial_pos y⟩


/-- The quantity `x - s_p(x) = (p - 1) v_p(x!)`, where `s_p` is the base-`p` digit sum, is
monotone in `x`. -/
theorem sub_digits_sum_mono {p : ℕ} (hp : p.Prime) {x y : ℕ} (hxy : x ≤ y) :
    (x : ℤ) - (p.digits x).sum ≤ (y : ℤ) - (p.digits y).sum := by
  have hx := hp.sub_one_mul_multiplicity_factorial (n := x)
  have hy := hp.sub_one_mul_multiplicity_factorial (n := y)
  have hsx := Nat.digit_sum_le p x
  have hsy := Nat.digit_sum_le p y
  have hm := Nat.mul_le_mul_left (p - 1) (multiplicity_factorial_mono hp hxy)
  rw [hx, hy] at hm
  omega

/-- Let `N = pᵗ ⌊n / pᵗ⌋` and `j ≤ n`. Then `j - N ≤ pᵗ (s_p(j) - s_p(N))`, where `s_p` is the
base-`p` digit sum. -/
theorem sub_le_pow_mul_digits_sum_sub {p : ℕ} (hp : p.Prime) (t : ℕ) {j n : ℕ} (hjn : j ≤ n) :
    (j : ℤ) - (p ^ t * (n / p ^ t) : ℕ) ≤
      p ^ t * (((p.digits j).sum : ℤ) - (p.digits (p ^ t * (n / p ^ t))).sum) := by
  have hpt : 0 < p ^ t := pow_pos hp.pos t
  have hj : j = j % p ^ t + p ^ t * (j / p ^ t) := (Nat.mod_add_div j (p ^ t)).symm
  have hq : j / p ^ t ≤ n / p ^ t := Nat.div_le_div_right hjn
  have hsj := digits_sum_add_pow_mul hp.one_lt (Nat.mod_lt j hpt) (j / p ^ t)
  have hsN := digits_sum_add_pow_mul hp.one_lt hpt (n / p ^ t)
  rw [← hj] at hsj
  rw [zero_add, Nat.digits_zero, List.sum_nil, zero_add] at hsN
  rw [hsj, hsN]
  have hmono := sub_digits_sum_mono hp hq
  have hr : (j % p ^ t : ℕ) ≤ p ^ t * (p.digits (j % p ^ t)).sum := by
    rcases Nat.eq_zero_or_pos (j % p ^ t) with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · have hnil : p.digits (j % p ^ t) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 h0.ne'
      have h1 : 0 < (p.digits (j % p ^ t)).sum :=
        List.sum_pos_iff_exists_pos_nat.mpr ⟨_, List.getLast_mem hnil,
          Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p h0.ne')⟩
      have : j % p ^ t < p ^ t := Nat.mod_lt j hpt
      nlinarith
  conv_lhs => rw [hj]
  generalize j % p ^ t = r at hr ⊢
  generalize j / p ^ t = q at hmono ⊢
  generalize n / p ^ t = Q at hmono ⊢
  generalize (p.digits r).sum = sr at hr ⊢
  generalize (p.digits q).sum = sq at hmono ⊢
  generalize (p.digits Q).sum = sQ at hmono ⊢
  have hP : ((p ^ t : ℕ) : ℤ) = (p : ℤ) ^ t := by push_cast; rfl
  rw [← hP]
  generalize p ^ t = P at hr ⊢
  push_cast at hr ⊢
  nlinarith


/-- The base-`p` digit sum of `pᵗ q` is that of `q`. -/
theorem digits_sum_pow_mul {p : ℕ} (hp : 1 < p) (t q : ℕ) :
    (p.digits (p ^ t * q)).sum = (p.digits q).sum := by
  have := digits_sum_add_pow_mul hp (pow_pos (by omega) t) q
  rwa [zero_add, Nat.digits_zero, List.sum_nil, zero_add] at this

/-- A single base-`p` digit `d < p` is its own digit sum. -/
theorem digits_sum_of_lt {p d : ℕ} (hd : d < p) : (p.digits d).sum = d := by
  rcases Nat.eq_zero_or_pos d with rfl | h0
  · simp
  rw [Nat.digits_of_lt p d h0.ne' hd, List.sum_singleton]

/-- With `N_t = pᵗ ⌊n / pᵗ⌋`, one has `N_t - N_{t+1} = pᵗ (s_p(N_t) - s_p(N_{t+1}))`. -/
theorem sub_eq_pow_mul_digits_sum_sub {p : ℕ} (hp : p.Prime) (t n : ℕ) :
    ((p ^ t * (n / p ^ t) : ℕ) : ℤ) - (p ^ (t + 1) * (n / p ^ (t + 1)) : ℕ) =
      p ^ t * (((p.digits (p ^ t * (n / p ^ t))).sum : ℤ) -
        (p.digits (p ^ (t + 1) * (n / p ^ (t + 1)))).sum) := by
  rw [digits_sum_pow_mul hp.one_lt, digits_sum_pow_mul hp.one_lt, pow_succ,
    ← Nat.div_div_eq_div_mul]
  have hQ := (Nat.mod_add_div (n / p ^ t) p).symm
  have hs := digits_sum_add_pow_mul hp.one_lt (t := 1)
    (by simpa using Nat.mod_lt (n / p ^ t) hp.pos)
    (n / p ^ t / p)
  rw [pow_one, ← hQ, digits_sum_of_lt (Nat.mod_lt _ hp.pos)] at hs
  rw [hs]
  generalize n / p ^ t = Q at hQ ⊢
  generalize Q % p = a at hQ ⊢
  generalize Q / p = b at hQ ⊢
  subst hQ
  push_cast
  ring


/-- **Legendre's formula** over `ℝ`: `(p - 1) v_p(x!) = x - s_p(x)`. -/
theorem sub_one_mul_multiplicity_factorial_real {p : ℕ} (hp : p.Prime) (x : ℕ) :
    ((p : ℝ) - 1) * (multiplicity p x.factorial : ℝ) = x - (p.digits x).sum := by
  have h := hp.sub_one_mul_multiplicity_factorial (n := x)
  have h1 := Nat.digit_sum_le p x
  have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [← h2, ← Nat.cast_mul, h, Nat.cast_sub h1]


end Nat

namespace Polynomial

open _root_.Polynomial Finset TauCeti


/-- The `p`-adic valuation on `ℚ` as a real additive valuation. -/
@[expose] noncomputable def padicRealValuationRat (p : ℕ) [Fact p.Prime] :
    AddValuation ℚ (WithTop ℝ) :=
  (padicRealValuation p).comap (algebraMap ℚ ℚ_[p])

/-- The **truncated exponential series** `∑_{k ≤ n} xᵏ / k!` of order `n`. -/
@[expose] noncomputable def expTrunc (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n + 1), C ((k.factorial : ℚ)⁻¹) * X ^ k

/-- The coefficient of `xʲ` in `expTrunc n` is `1 / j!` for `j ≤ n` and `0` otherwise. -/
theorem coeff_expTrunc (n j : ℕ) :
    (expTrunc n).coeff j = if j ≤ n then ((j.factorial : ℚ)⁻¹) else 0 := by
  simp only [expTrunc, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

variable {p : ℕ} [hp : Fact p.Prime]

/-- `padicRealValuationRat p x` is the valuation of `x` viewed in `ℚ_[p]`. -/
theorem padicRealValuationRat_apply (x : ℚ) :
    padicRealValuationRat p x = padicRealValuation p (x : ℚ_[p]) :=
  rfl

/-- Only `0` has valuation `⊤`. -/
theorem padicRealValuationRat_eq_top_iff (x : ℚ) : padicRealValuationRat p x = ⊤ ↔ x = 0 := by
  rw [padicRealValuationRat_apply, AddValuation.top_iff]
  exact_mod_cast Iff.rfl

/-- The valuation of `1 / j!` is `-v_p(j!)`. -/
theorem padicRealValuationRat_inv_factorial (j : ℕ) :
    padicRealValuationRat p ((j.factorial : ℚ)⁻¹) =
      ((-(multiplicity p j.factorial : ℝ) : ℝ) : WithTop ℝ) := by
  have h0 : ((j.factorial : ℚ_[p]))⁻¹ ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  rw [padicRealValuationRat_apply, Rat.cast_inv, Rat.cast_natCast]
  rw [padicRealValuation_eq_map, Padic.addValuation.apply h0, Padic.valuation_inv,
    Padic.valuation_natCast, WithTop.map_coe]
  norm_cast

/-- The valuation takes integer values on nonzero rationals. -/
theorem exists_int_padicRealValuationRat {x : ℚ} (hx : x ≠ 0) :
    ∃ n : ℤ, padicRealValuationRat p x = ((n : ℝ) : WithTop ℝ) := by
  rw [padicRealValuationRat_apply]
  exact exists_int_padicRealValuation (by exact_mod_cast hx)


/-- The slope `σ_t = -(pᵗ - 1) / ((p - 1) pᵗ)` of the Newton polygon of `expTrunc n` on the
segment `[N_{t+1}, N_t]`, where `N_t = pᵗ ⌊n / pᵗ⌋`. -/
@[expose] noncomputable def expTruncSlope (p t : ℕ) : ℝ := -(((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t))

omit hp in
/-- The line of slope `σ_t` through `(N_t, -v_p(N_t!))`, where `N_t = pᵗ ⌊n / pᵗ⌋`, lies on or
below every point `(j, -v_p(j!))` with `j ≤ n`. -/
theorem affine_le_neg_multiplicity_factorial (hp : p.Prime) (t : ℕ) {j n : ℕ} (hjn : j ≤ n) :
    -(multiplicity p (p ^ t * (n / p ^ t)).factorial : ℝ) -
      expTruncSlope p t * (p ^ t * (n / p ^ t) : ℕ)
      + expTruncSlope p t * j ≤ -(multiplicity p j.factorial : ℝ) := by
  set N := p ^ t * (n / p ^ t)
  have hC : (j : ℝ) - (N : ℝ) ≤ (p : ℝ) ^ t * (((p.digits j).sum : ℝ) - (p.digits N).sum) := by
    exact_mod_cast Nat.sub_le_pow_mul_digits_sum_sub hp t hjn
  have hj := Nat.sub_one_mul_multiplicity_factorial_real hp j
  have hN := Nat.sub_one_mul_multiplicity_factorial_real hp N
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpt : (0 : ℝ) < (p : ℝ) ^ t := by positivity
  have hd : (0 : ℝ) < ((p : ℝ) - 1) * p ^ t := by nlinarith
  have key : ((p : ℝ) - 1) * p ^ t * ((multiplicity p j.factorial : ℝ) -
      (multiplicity p N.factorial : ℝ)) ≤ ((p : ℝ) ^ t - 1) * (j - N) := by
    nlinarith
  rw [expTruncSlope]
  have : (multiplicity p j.factorial : ℝ) - (multiplicity p N.factorial : ℝ) ≤
      ((p : ℝ) ^ t - 1) / ((p - 1) * p ^ t) * (j - N) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  linarith

omit hp in
/-- The line of slope `σ_t` through `(N_t, -v_p(N_t!))` passes through
`(N_{t+1}, -v_p(N_{t+1}!))`. -/
theorem affine_eq_neg_multiplicity_factorial (hp : p.Prime) (t n : ℕ) :
    -(multiplicity p (p ^ t * (n / p ^ t)).factorial : ℝ) -
      expTruncSlope p t * (p ^ t * (n / p ^ t) : ℕ)
      + expTruncSlope p t * (p ^ (t + 1) * (n / p ^ (t + 1)) : ℕ) =
      -(multiplicity p (p ^ (t + 1) * (n / p ^ (t + 1))).factorial : ℝ) := by
  set N := p ^ t * (n / p ^ t)
  set N' := p ^ (t + 1) * (n / p ^ (t + 1))
  have hC : (N : ℝ) - (N' : ℝ) = (p : ℝ) ^ t * (((p.digits N).sum : ℝ) - (p.digits N').sum) := by
    exact_mod_cast Nat.sub_eq_pow_mul_digits_sum_sub hp t n
  have hj := Nat.sub_one_mul_multiplicity_factorial_real hp N'
  have hN := Nat.sub_one_mul_multiplicity_factorial_real hp N
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpt : (0 : ℝ) < (p : ℝ) ^ t := by positivity
  have hd : (0 : ℝ) < ((p : ℝ) - 1) * p ^ t := by nlinarith
  rw [expTruncSlope]
  field_simp
  linear_combination (p : ℝ) ^ t * hj - (p : ℝ) ^ t * hN - hC
  

/-- The truncated exponential series of order `n` has degree `n`. -/
theorem natDegree_expTrunc (n : ℕ) : (expTrunc n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_) ?_
  · rw [coeff_expTrunc, ite_eq_right (by exact_mod_cast hj.not_ge)]
  · rw [coeff_expTrunc, ite_eq_left le_rfl]
    simp [Nat.factorial_ne_zero]

/-- The constant coefficient of the truncated exponential series is `1`. -/
theorem coeff_zero_expTrunc (n : ℕ) : (expTrunc n).coeff 0 = 1 := by
  simp [coeff_expTrunc]

/-- The coefficient of `xʲ`, `j ≤ n`, of `expTrunc n` has valuation `-v_p(j!)`. -/
theorem padicRealValuationRat_coeff_expTrunc {n j : ℕ} (hj : j ≤ n) :
    padicRealValuationRat p ((expTrunc n).coeff j) =
      ((-(multiplicity p j.factorial : ℝ) : ℝ) : WithTop ℝ) := by
  rw [coeff_expTrunc, ite_eq_left hj, padicRealValuationRat_inv_factorial]

/-- The line of slope `σ_t` through `(N_t, -v_p(N_t!))` lies below the `p`-adic Newton polygon of
`expTrunc n`. -/
theorem affine_le_newtonPolygon_expTrunc (n t : ℕ) :
    (fun j : ℕ ↦ (((-(multiplicity p (p ^ t * (n / p ^ t)).factorial : ℝ) -
      expTruncSlope p t * (p ^ t * (n / p ^ t) : ℕ)) + expTruncSlope p t * j : ℝ) : WithTop ℝ)) ≤
      (expTrunc n).newtonPolygon (padicRealValuationRat p) := by
  refine le_newtonPolygon (isConvexSeq_affine _ _) fun j ↦ ?_
  rcases le_or_gt j n with hj | hj
  · rw [padicRealValuationRat_coeff_expTrunc hj, WithTop.coe_le_coe]
    exact affine_le_neg_multiplicity_factorial hp.out t hj
  · rw [coeff_expTrunc, ite_eq_right hj.not_ge, AddValuation.map_zero]
    exact le_top

/-- On `[N_{t+1}, N_t]` the `p`-adic Newton polygon of `expTrunc n` is the line of slope `σ_t`
through `(N_t, -v_p(N_t!))`. -/
theorem newtonPolygon_expTrunc_eq {n t j : ℕ} (h1 : p ^ (t + 1) * (n / p ^ (t + 1)) ≤ j)
    (h2 : j ≤ p ^ t * (n / p ^ t)) :
    (expTrunc n).newtonPolygon (padicRealValuationRat p) j =
      (((-(multiplicity p (p ^ t * (n / p ^ t)).factorial : ℝ) -
      expTruncSlope p t * (p ^ t * (n / p ^ t) : ℕ)) + expTruncSlope p t * j : ℝ) : WithTop ℝ) := by
  have hle := affine_le_newtonPolygon_expTrunc (p := p) n t
  have hN : p ^ t * (n / p ^ t) ≤ n := Nat.mul_div_le n (p ^ t)
  have hN' : p ^ (t + 1) * (n / p ^ (t + 1)) ≤ n := Nat.mul_div_le n (p ^ (t + 1))
  refine (isConvexSeq_newtonPolygon _ _).eq_affine_of_affine_le ?_ ?_ h1 h2 (hle j)
  · refine le_antisymm ?_ (hle _)
    refine (newtonPolygon_le _ _ _).trans_eq ?_
    rw [padicRealValuationRat_coeff_expTrunc hN', WithTop.coe_eq_coe,
      ← affine_eq_neg_multiplicity_factorial hp.out t n]
  · refine le_antisymm ?_ (hle _)
    refine (newtonPolygon_le _ _ _).trans_eq ?_
    rw [padicRealValuationRat_coeff_expTrunc hN, WithTop.coe_eq_coe]
    ring


/-- The unit edges of the `p`-adic Newton polygon of `expTrunc n` in `[N_{t+1}, N_t)` have slope
`σ_t`. -/
theorem unitSlope_newtonPolygon_expTrunc {n t j : ℕ} (h1 : p ^ (t + 1) * (n / p ^ (t + 1)) ≤ j)
    (h2 : j < p ^ t * (n / p ^ t)) :
    unitSlope ((expTrunc n).newtonPolygon (padicRealValuationRat p)) j = expTruncSlope p t := by
  rw [unitSlope_def, newtonPolygon_expTrunc_eq h1 h2.le,
    newtonPolygon_expTrunc_eq (by omega) h2, WithTop.untop₀_coe, WithTop.untop₀_coe]
  push_cast
  ring

/-- **Coleman's lemma**: every `p`-adic Newton slope of `expTrunc n` is `σ_t` for some `t ≥ k`,
when `pᵏ ∣ n`. -/
theorem exists_eq_expTruncSlope_of_mem_newtonSlopes {n : ℕ} {m : ℝ}
    (hm : m ∈ (expTrunc n).newtonSlopes (padicRealValuationRat p)) {k : ℕ} (hk : p ^ k ∣ n) :
    ∃ t, k ≤ t ∧ m = expTruncSlope p t := by
  obtain ⟨j, hj, rfl⟩ := (mem_newtonSlopes _ _).1 hm
  rw [finiteEdges_newtonPolygon _ _ fun x ↦ (padicRealValuationRat_eq_top_iff x).1,
    natDegree_expTrunc, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by
      simp [coeff_zero_expTrunc])] at hj
  have hjn : j < n := hj.2
  have hex : ∃ t, p ^ t * (n / p ^ t) ≤ j :=
    ⟨n, by rw [Nat.div_eq_of_lt (Nat.lt_pow_self hp.out.one_lt), mul_zero]; exact Nat.zero_le _⟩
  classical
  set t₀ := Nat.find hex with ht₀
  have hspec : p ^ t₀ * (n / p ^ t₀) ≤ j := Nat.find_spec hex
  have hdvd (t : ℕ) (ht : t ≤ k) : p ^ t * (n / p ^ t) = n :=
    Nat.mul_div_cancel' ((pow_dvd_pow p ht).trans hk)
  obtain ⟨t, ht⟩ : ∃ t, t₀ = t + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    rw [h0, hdvd 0 (Nat.zero_le _)] at hspec
    omega
  have hlt : j < p ^ t * (n / p ^ t) := by
    by_contra! h
    exact Nat.find_min hex (by omega : t < t₀) h
  refine ⟨t, ?_, unitSlope_newtonPolygon_expTrunc (ht ▸ hspec) hlt⟩
  by_contra! htk
  rw [ht, hdvd (t + 1) htk] at hspec
  omega


/-- For a nonzero `g ∈ ℚ[x]` and any real `σ`, the slope `σ` times its multiplicity among the
`p`-adic Newton slopes of `g` is an integer: it is the rise of the face of slope `σ`, whose
endpoints are coefficient points. -/
theorem exists_int_mul_count_newtonSlopes {g : ℚ[X]} (hg : g ≠ 0) (σ : ℝ) :
    ∃ z : ℤ, σ * ((g.newtonSlopes (padicRealValuationRat p)).count σ : ℝ) = z := by
  have hv : ∀ x, padicRealValuationRat p x = ⊤ → x = 0 :=
    fun x ↦ (padicRealValuationRat_eq_top_iff x).1
  obtain ⟨l, u, hf⟩ := exists_isFiniteFace_newtonPolygon (newtonPolygon_ne_top_of_ne_zero hv hg) σ
  have henv := isLowerConvexEnvelope_newtonPolygon g (padicRealValuationRat p)
  have hint (i : ℕ) (hi : g.newtonPolygon (padicRealValuationRat p) i ≠ ⊤)
      (he : g.newtonPolygon (padicRealValuationRat p) i = padicRealValuationRat p (g.coeff i)) :
      ∃ z : ℤ, (g.newtonPolygon (padicRealValuationRat p) i).untop₀ = z := by
    rw [he] at hi ⊢
    obtain ⟨z, hz⟩ := exists_int_padicRealValuationRat (p := p) (x := g.coeff i) fun h0 ↦ hi (by
      rw [h0, AddValuation.map_zero])
    exact ⟨z, by rw [hz, WithTop.untop₀_coe]⟩
  obtain ⟨zu, hzu⟩ := hint u hf.right_ne_top (henv.eq_right_of_isFiniteFace hf)
  obtain ⟨zl, hzl⟩ := hint l hf.left_ne_top (henv.eq_left_of_isFiniteFace hf)
  refine ⟨zu - zl, ?_⟩
  rw [count_newtonSlopes_of_isFiniteFace hf, hf.mul_width_eq_sub, hzu, hzl]
  push_cast
  ring

omit hp in
/-- If `σ_t c` is an integer for a natural number `c`, then `pᵗ ∣ c`, since `pᵗ - 1` is coprime
to `pᵗ`. -/
theorem pow_dvd_of_expTruncSlope_mul_eq (hp : p.Prime) {t c : ℕ} {z : ℤ}
    (h : expTruncSlope p t * c = z) : p ^ t ∣ c := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hd : ((p : ℝ) - 1) * p ^ t ≠ 0 := by positivity
  rw [expTruncSlope, neg_mul, div_mul_eq_mul_div, neg_eq_iff_eq_neg, div_eq_iff hd] at h
  have h' : ((p : ℤ) ^ t - 1) * c = -z * ((p - 1) * p ^ t) := by exact_mod_cast h
  have hdvd : (p : ℤ) ^ t ∣ ((p : ℤ) ^ t - 1) * c := ⟨-z * (p - 1), by rw [h']; ring⟩
  have hcop : IsCoprime ((p : ℤ) ^ t) ((p : ℤ) ^ t - 1) := ⟨1, -1, by ring⟩
  exact_mod_cast hcop.dvd_of_dvd_mul_left hdvd


/-- If `pᵏ ∣ n`, then `pᵏ` divides the degree of every factor of `expTrunc n` in `ℚ[x]`. -/
theorem pow_dvd_natDegree_of_dvd_expTrunc {n k : ℕ} (hk : p ^ k ∣ n) {g : ℚ[X]}
    (hg : g ∣ expTrunc n) : p ^ k ∣ g.natDegree := by
  have hv : ∀ x, padicRealValuationRat p x = ⊤ → x = 0 :=
    fun x ↦ (padicRealValuationRat_eq_top_iff x).1
  obtain ⟨h, hgh⟩ := hg
  have hg0 : g.coeff 0 ≠ 0 := by
    intro h0
    have := coeff_zero_expTrunc n
    rw [hgh, mul_coeff_zero, h0, zero_mul] at this
    exact zero_ne_one this
  have hgne : g ≠ 0 := by rintro rfl; exact hg0 (coeff_zero 0)
  have hf : expTrunc n ≠ 0 := by
    intro h0
    have := coeff_zero_expTrunc n
    rw [h0, coeff_zero] at this
    exact zero_ne_one this
  have hcard : (g.newtonSlopes (padicRealValuationRat p)).card = g.natDegree := by
    rw [card_newtonSlopes _ _ hv, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hg0,
      Nat.sub_zero]
  rw [← hcard, ← Multiset.toFinset_sum_count_eq]
  refine Finset.dvd_sum fun σ hσ ↦ ?_
  have hσf : σ ∈ (expTrunc n).newtonSlopes (padicRealValuationRat p) :=
    Multiset.mem_of_le (newtonSlopes_le_of_dvd (newtonPolygon_ne_top_of_ne_zero hv hf)
      ⟨h, hgh⟩) (Multiset.mem_toFinset.1 hσ)
  obtain ⟨t, hkt, rfl⟩ := exists_eq_expTruncSlope_of_mem_newtonSlopes hσf hk
  obtain ⟨z, hz⟩ := exists_int_mul_count_newtonSlopes (p := p) hgne (expTruncSlope p t)
  exact (pow_dvd_pow p hkt).trans (pow_dvd_of_expTruncSlope_mul_eq hp.out hz)

omit hp in
/-- **Coleman**: `n` divides the degree of every factor of `expTrunc n` in `ℚ[x]`. -/
theorem dvd_natDegree_of_dvd_expTrunc {n : ℕ} {g : ℚ[X]} (hg : g ∣ expTrunc n) :
    n ∣ g.natDegree :=
  (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hpk ↦ by
    have := Fact.mk hp
    exact pow_dvd_natDegree_of_dvd_expTrunc hpk hg

omit hp in
/-- **Schur's theorem**: for `n ≥ 1` the truncated exponential series `expTrunc n` is
irreducible over `ℚ`. -/
theorem irreducible_expTrunc {n : ℕ} (hn : 0 < n) : Irreducible (expTrunc n) := by
  have hdeg := natDegree_expTrunc n
  refine ⟨fun hu ↦ by rw [natDegree_eq_zero_of_isUnit hu] at hdeg; omega, fun a b hab ↦ ?_⟩
  have hf : expTrunc n ≠ 0 := by rintro h0; rw [h0, natDegree_zero] at hdeg; omega
  have ha : a ≠ 0 := by rintro rfl; exact hf (by rw [hab, zero_mul])
  have hb : b ≠ 0 := by rintro rfl; exact hf (by rw [hab, mul_zero])
  have hsum : a.natDegree + b.natDegree = n := by rw [← natDegree_mul ha hb, ← hab, hdeg]
  have hda := dvd_natDegree_of_dvd_expTrunc ⟨b, hab⟩
  have hdb := dvd_natDegree_of_dvd_expTrunc ⟨a, hab.trans (mul_comm a b)⟩
  rcases Nat.eq_zero_or_pos a.natDegree with h0 | h0
  · exact Or.inl (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree ha, h0]; rfl))
  rcases Nat.eq_zero_or_pos b.natDegree with h1 | h1
  · exact Or.inr (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hb, h1]; rfl))
  have := Nat.le_of_dvd h0 hda
  have := Nat.le_of_dvd h1 hdb
  omega

end Polynomial

end POLY
