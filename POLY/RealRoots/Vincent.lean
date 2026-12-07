/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import POLY.RealRoots.Isolation

import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import POLY.RealRoots.Descartes

/-!
# Vincent's theorem

Let `f` be a squarefree polynomial over an archimedean ordered field `K` and let `pₘ/qₘ` be the
convergents of a simple continued fraction `[h; b₀, b₁, …]` over `K` (Mathlib's
`SimpContFract K`) all of whose partial denominators `bᵢ` are at least `1`. Vincent's theorem
(synopsis item 7.9) states that for all large `m` the Möbius transform
`(qₘ₊₁y + qₘ)ⁿ f((pₘ₊₁y + pₘ)/(qₘ₊₁y + qₘ))` has at most one sign variation, and that the open
interval between `pₘ/qₘ` and `pₘ₊₁/qₘ₊₁` contains at most one root of `f`. The partial
denominators need not be integers, the head term `h` is arbitrary, and the fraction may
terminate. The continued-fraction method of real root isolation rests on the theorem. Both
statements fail over non-archimedean real closed fields, where two roots can be infinitely
close. Running-time bounds for the continued-fraction method (in particular the
Uspensky–Akritas bound on the number of steps) are not formalized.

## Main results

* `POLY.SimpContFract.one_le_dens_and_le`: `qₘ ≥ 1` and `qₘ ≥ m` for a non-terminating simple
  continued fraction with partial denominators at least `1`.
* `POLY.Polynomial.vincent`, `POLY.Polynomial.vincent_countP_le_one`: Vincent's theorem over an
  archimedean ordered field.

## Proofs

The transform by consecutive convergents is a rescaled `(1 + y)ⁿ f((c + dy)/(1 + y))` with
`c = pₘ/qₘ`, `d = pₘ₊₁/qₘ₊₁` and `|d - c| = 1/(qₘ qₘ₊₁)`, by Mathlib's determinant formula
`SimpContFract.determinant`; this tends to `0` because `qₘ ≥ m`, and the bound
`POLY.Polynomial.intervalSignVariations_le_one_of_separated` for short intervals then applies,
as in the proof of termination of the bisection method. Both statements are proved over `ℝ` and
transferred to an archimedean ordered field `K` along its order embedding into `ℝ`
(`POLY.Polynomial.exists_strictMono_ringHom_real`), which keeps the sign variations. If the
fraction terminates, the convergents are eventually constant, the transform is a constant
multiple of `(1 + y)ⁿ` and the interval is empty.

## References

* M. Mignotte, *Mathematics for Computer Algebra*, Theorem 5.6 (Vincent), pp. 202–204.
* J. M. McNamee, *Numerical Methods for Roots of Polynomials, Part I*, Theorem 3.3.3, p. 56.
-/

public section

open Polynomial

namespace POLY

section ContinuedFraction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For a non-terminating simple continued fraction over an ordered field all of whose partial
denominators are at least `1`, the denominators of the convergents satisfy `qₘ ≥ 1` and
`qₘ ≥ m`. -/
theorem SimpContFract.one_le_dens_and_le (c : SimpContFract K)
    (hc : ∀ n b, (c : GenContFract K).partDens.get? n = some b → 1 ≤ b)
    (hnt : ∀ n, ¬ (c : GenContFract K).TerminatedAt n) (n : ℕ) :
    1 ≤ (c : GenContFract K).dens n ∧ (n : K) ≤ (c : GenContFract K).dens n := by
  have hgp : ∀ n, ∃ gp : GenContFract.Pair K,
      (c : GenContFract K).s.get? n = some gp ∧ gp.a = 1 ∧ 1 ≤ gp.b := by
    intro n
    obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.1
      (mt GenContFract.terminatedAt_iff_s_none.2 (hnt n))
    exact ⟨gp, hgp, c.property n gp.a (GenContFract.partNum_eq_s_a hgp),
      hc n gp.b (GenContFract.partDen_eq_s_b hgp)⟩
  suffices h : ∀ n, (1 ≤ (c : GenContFract K).dens n ∧ (n : K) ≤ (c : GenContFract K).dens n) ∧
      (1 ≤ (c : GenContFract K).dens (n + 1) ∧
        (n : K) + 1 ≤ (c : GenContFract K).dens (n + 1)) from (h n).1
  intro n
  induction n with
  | zero =>
    obtain ⟨gp, h0, -, hb⟩ := hgp 0
    simp only [zero_add]
    rw [GenContFract.zeroth_den_eq_one, GenContFract.first_den_eq h0]
    simp [hb]
  | succ n ih =>
    obtain ⟨⟨h1, -⟩, h3, h4⟩ := ih
    obtain ⟨gp, hs, ha, hb⟩ := hgp (n + 1)
    have hrec : (c : GenContFract K).dens (n + 1 + 1) =
        gp.b * (c : GenContFract K).dens (n + 1) + gp.a * (c : GenContFract K).dens n :=
      GenContFract.dens_recurrence hs rfl rfl
    have h5 : (c : GenContFract K).dens (n + 1) ≤ gp.b * (c : GenContFract K).dens (n + 1) :=
      le_mul_of_one_le_left (by linarith) hb
    rw [ha, one_mul] at hrec
    refine ⟨⟨h3, by push_cast; exact h4⟩, ?_⟩
    rw [hrec]
    push_cast
    constructor <;> linarith

end ContinuedFraction

namespace Polynomial

/-- The analytic core of Vincent's theorem over `ℝ`. There is `M₀` such that for all real
`P, P', Q, Q'` with `Q' ≥ 1`, `Q ≥ M₀ + 1` and `(P Q' - P' Q)² = 1` the transform
`(Qy + Q')ⁿ f((Py + P')/(Qy + Q'))` has at most one sign variation and the open interval
between `P'/Q'` and `P/Q` contains at most one root of `f`: that interval is nondegenerate and
shorter than half the distance between any two distinct roots of `f` in `ℝ[i]`. -/
private theorem vincent_real {f : ℝ[X]} (hf : Squarefree f) :
    ∃ M₀ : ℕ, ∀ P P' Q Q' : ℝ, 1 ≤ Q' → (M₀ : ℝ) + 1 ≤ Q → (P * Q' - P' * Q) ^ 2 = 1 →
      (mobiusTransform f P P' Q Q').signVariations ≤ 1 ∧
      f.roots.countP (fun x => min (P' / Q') (P / Q) < x ∧ x < max (P' / Q') (P / Q)) ≤ 1 := by
  obtain ⟨ε, hε, hsep⟩ :=
    exists_pos_forall_ne_le (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 / ε)
  refine ⟨M₀, fun P P' Q Q' hQ'1 hQ1 hD => ?_⟩
  have hQ : 0 < Q := by linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
  have hQ' : 0 < Q' := by linarith
  have hdc : (P / Q - P' / Q') ^ 2 = 1 / (Q * Q') ^ 2 := by
    rw [div_sub_div _ _ hQ.ne' hQ'.ne', div_pow, show P * Q' - Q * P' = P * Q' - P' * Q by ring,
      hD]
  have hQQ : Q ≤ (Q * Q') ^ 2 := by
    have h1 : Q ≤ Q * Q' := by nlinarith
    have h2 : 1 ≤ Q * Q' := by nlinarith
    nlinarith
  have hlt : 4 * (P / Q - P' / Q') ^ 2 < ε := by
    rw [hdc]
    have h1 : 4 / ε < Q := by linarith
    rw [div_lt_iff₀ hε] at h1
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hcd : P' / Q' ≠ P / Q := by
    intro h
    rw [h, sub_self, zero_pow two_ne_zero] at hdc
    exact (one_div_pos.2 (by positivity)).ne hdc
  have hsep' : ∀ z ∈ (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots,
      ∀ w ∈ (f.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0))).roots, z ≠ w →
        4 * (P / Q - P' / Q') ^ 2 < (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 :=
    fun z hz w hw hzw => hlt.trans_le (hsep z hz w hw hzw)
  constructor
  · rw [mobiusTransform_eq_C_mul_comp f _ _ hQ.ne' hQ'.ne',
      signVariations_C_mul_comp_C_mul_X _ (pow_ne_zero _ hQ'.ne') (div_pos hQ hQ'),
      ← intervalSignVariations_def]
    exact intervalSignVariations_le_one_of_separated hf hcd hsep'
  · have hlt2 : min (P' / Q') (P / Q) < max (P' / Q') (P / Q) := min_lt_max.2 hcd
    have hsq : (max (P' / Q') (P / Q) - min (P' / Q') (P / Q)) ^ 2 = (P / Q - P' / Q') ^ 2 := by
      rcases le_total (P' / Q') (P / Q) with h | h
      · rw [max_eq_right h, min_eq_left h]
      · rw [max_eq_left h, min_eq_right h]
        ring
    obtain ⟨k, hk⟩ := exists_intervalSignVariations_eq_add_two_mul f hlt2.le
    have := intervalSignVariations_le_one_of_separated hf hlt2.ne fun z hz w hw hzw => by
      rw [hsq]
      exact hsep' z hz w hw hzw
    omega

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The facts about consecutive convergents `pₘ/qₘ`, `pₘ₊₁/qₘ₊₁` of a non-terminating simple
continued fraction with partial denominators at least `1` that `vincent_real` needs, transported
to `ℝ` along an order embedding: `qₘ ≥ 1`, `qₘ₊₁ ≥ M₀ + 1` for `m ≥ M₀`, and
`(pₘ₊₁ qₘ - pₘ qₘ₊₁)² = 1`. -/
private theorem vincent_aux (c : SimpContFract K)
    (hc : ∀ n b, (c : GenContFract K).partDens.get? n = some b → 1 ≤ b)
    (hnt : ∀ n, ¬ (c : GenContFract K).TerminatedAt n) {φ : K →+* ℝ} (hφ : StrictMono φ)
    {m M₀ : ℕ} (hm : M₀ ≤ m) :
    1 ≤ φ ((c : GenContFract K).dens m) ∧ (M₀ : ℝ) + 1 ≤ φ ((c : GenContFract K).dens (m + 1)) ∧
      (φ ((c : GenContFract K).nums (m + 1)) * φ ((c : GenContFract K).dens m) -
        φ ((c : GenContFract K).nums m) * φ ((c : GenContFract K).dens (m + 1))) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := hφ.monotone (SimpContFract.one_le_dens_and_le c hc hnt m).1
    rwa [map_one] at this
  · have := hφ.monotone (SimpContFract.one_le_dens_and_le c hc hnt (m + 1)).2
    rw [map_natCast] at this
    have h2 : (M₀ : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this
    linarith
  · have h := _root_.SimpContFract.determinant (hnt m)
    have h2 : ((c : GenContFract K).nums (m + 1) * (c : GenContFract K).dens m -
        (c : GenContFract K).nums m * (c : GenContFract K).dens (m + 1)) ^ 2 = 1 := by
      have e : (c : GenContFract K).nums (m + 1) * (c : GenContFract K).dens m -
          (c : GenContFract K).nums m * (c : GenContFract K).dens (m + 1) = -(-1) ^ (m + 1) := by
        rw [← h]
        ring
      rw [e, neg_sq, ← pow_mul, (Even.mul_left even_two _).neg_one_pow]
    have h3 := congrArg φ h2
    simpa only [map_pow, map_sub, map_mul, map_one] using h3

variable [Archimedean K]

/-- **Vincent's theorem.** Let `f` be a squarefree polynomial over an archimedean ordered field
`K` (for instance `ℚ` or `ℝ`), and let `c` be a simple continued fraction over `K` all of whose
partial denominators are at least `1`, with numerators `pₘ` and denominators `qₘ` of its
convergents. Then for all sufficiently large `m` the polynomial
`(qₘ₊₁y + qₘ)ⁿ f((pₘ₊₁y + pₘ)/(qₘ₊₁y + qₘ))` has at most one sign variation (Mignotte,
Theorem 5.6, pp. 202–204; McNamee, Theorem 3.3.3, p. 56, for positive integers as partial
denominators). The head term of `c` is arbitrary. If `c` terminates, the transform is eventually
a constant multiple of `(1 + y)ⁿ`, without sign variation. The proof embeds `K` into `ℝ` in
order. Over a non-archimedean real closed field the statement fails: for an infinitesimal
`ε > 0`, the golden ratio `g = [1; 1, 1, …]` and `f = (x - g - ε)(x - g - 2ε)`, both roots lie
strictly between any two consecutive convergents. -/
theorem vincent {f : K[X]} (hf : Squarefree f) (c : SimpContFract K)
    (hc : ∀ n b, (c : GenContFract K).partDens.get? n = some b → 1 ≤ b) :
    ∃ M, ∀ m ≥ M,
      (mobiusTransform f ((c : GenContFract K).nums (m + 1)) ((c : GenContFract K).nums m)
        ((c : GenContFract K).dens (m + 1)) ((c : GenContFract K).dens m)).signVariations ≤ 1 := by
  by_cases hT : ∃ n, (c : GenContFract K).TerminatedAt n
  · obtain ⟨n, hn⟩ := hT
    refine ⟨n, fun m hm => ?_⟩
    rw [GenContFract.nums_stable_of_terminated (Nat.le_succ_of_le hm) hn,
      GenContFract.nums_stable_of_terminated hm hn,
      GenContFract.dens_stable_of_terminated (Nat.le_succ_of_le hm) hn,
      GenContFract.dens_stable_of_terminated hm hn, signVariations_mobiusTransform_self]
    exact Nat.zero_le 1
  · rw [not_exists] at hT
    obtain ⟨φ, hφ⟩ := exists_strictMono_ringHom_real K
    have hfφ : Squarefree (f.map φ) :=
      (PerfectField.separable_iff_squarefree.2 hf).map.squarefree
    obtain ⟨M₀, hM⟩ := vincent_real hfφ
    refine ⟨M₀, fun m hm => ?_⟩
    obtain ⟨k1, k2, k3⟩ := vincent_aux c hc hT hφ hm
    rw [← signVariations_map hφ, mobiusTransform_map φ hφ.injective]
    exact (hM _ _ _ _ k1 k2 k3).1

/-- **Vincent's theorem, root count.** Under the hypotheses of `vincent`, for all sufficiently
large `m` the open interval between the consecutive convergents `pₘ/qₘ` and `pₘ₊₁/qₘ₊₁`
contains at most one root of `f`, counted with multiplicity (Mignotte, Theorem 5.6,
pp. 202–204). If `c` terminates, the interval is eventually empty. The field `K` is
archimedean, as in `vincent`. -/
theorem vincent_countP_le_one {f : K[X]} (hf : Squarefree f) (c : SimpContFract K)
    (hc : ∀ n b, (c : GenContFract K).partDens.get? n = some b → 1 ≤ b) :
    ∃ M, ∀ m ≥ M, f.roots.countP (fun x =>
      min ((c : GenContFract K).convs m) ((c : GenContFract K).convs (m + 1)) < x ∧
        x < max ((c : GenContFract K).convs m) ((c : GenContFract K).convs (m + 1))) ≤ 1 := by
  by_cases hT : ∃ n, (c : GenContFract K).TerminatedAt n
  · obtain ⟨n, hn⟩ := hT
    refine ⟨n, fun m hm => ?_⟩
    rw [GenContFract.convs_stable_of_terminated (Nat.le_succ_of_le hm) hn,
      GenContFract.convs_stable_of_terminated hm hn, min_self, max_self,
      Multiset.countP_eq_zero.2 fun _ _ hx => (hx.1.trans hx.2).false]
    exact Nat.zero_le 1
  · rw [not_exists] at hT
    obtain ⟨φ, hφ⟩ := exists_strictMono_ringHom_real K
    have hfφ : Squarefree (f.map φ) :=
      (PerfectField.separable_iff_squarefree.2 hf).map.squarefree
    obtain ⟨M₀, hM⟩ := vincent_real hfφ
    refine ⟨M₀, fun m hm => ?_⟩
    obtain ⟨k1, k2, k3⟩ := vincent_aux c hc hT hφ hm
    refine le_trans ?_ (hM _ _ _ _ k1 k2 k3).2
    set a : K := (c : GenContFract K).convs m with ha
    set d : K := (c : GenContFract K).convs (m + 1) with hd
    have ha' : φ a = φ ((c : GenContFract K).nums m) / φ ((c : GenContFract K).dens m) := by
      rw [ha, GenContFract.conv_eq_num_div_den, map_div₀]
    have hd' : φ d =
        φ ((c : GenContFract K).nums (m + 1)) / φ ((c : GenContFract K).dens (m + 1)) := by
      rw [hd, GenContFract.conv_eq_num_div_den, map_div₀]
    rw [← ha', ← hd']
    calc f.roots.countP (fun x => min a d < x ∧ x < max a d)
        = f.roots.countP (fun x => min (φ a) (φ d) < φ x ∧ φ x < max (φ a) (φ d)) :=
          Multiset.countP_congr rfl fun x _ => by
            rw [← hφ.monotone.map_min, ← hφ.monotone.map_max, hφ.lt_iff_lt, hφ.lt_iff_lt]
      _ ≤ _ := countP_roots_le_countP_roots_map
          (fun y : ℝ => min (φ a) (φ d) < y ∧ y < max (φ a) (φ d)) hφ.injective f

end Polynomial

end POLY
