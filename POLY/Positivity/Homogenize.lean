/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Positivity.Basic
public import POLY.Positivity.SumSqWeight
public import POLY.Positivity.LowDegree

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.Polynomial.Eval.OneSided

/-!
# Homogenization of psd polynomials and sums of squares

Homogenization `x₀ᵈ f(x/x₀)` transfers psd and sos between polynomials of total degree at most
`d` in the variables `x` and forms of degree `d` in `x₀, x`, for even `d`. A form that is a sum
of squares of polynomials is a sum of squares of forms of half its degree.

## Main definitions

* `POLY.MvPolynomial.homogenize d f`: the homogenization `x₀ᵈ f(x/x₀)`, with the new variable
  `x₀ = X none`.

## Main results

* `POLY.MvPolynomial.posSemidef_homogenize_iff`, `POLY.MvPolynomial.isSumSq_homogenize_iff`:
  homogenization preserves and reflects psd and sos in even degree.
* `POLY.MvPolynomial.isSumSq_of_mem_psdForms_option`: psd forms in `x₀, x` are sums of squares
  when psd polynomials in `x` of the same degree bound are.
* `POLY.MvPolynomial.exists_isHomogeneous_sum_sq_of_isSumSq`,
  `POLY.MvPolynomial.isHomogeneous_of_eq_sum_sq`: an sos form of degree `d` is a sum of squares
  of forms of degree `d/2`.

The value of a polynomial at a point to the right of `a` controls its value at `a` by
`Polynomial.exists_derivSignLeft_derivSignRight` and `Polynomial.derivSignRight_eq_sign_eval`
from TauCeti (`TauCeti.Algebra.Polynomial.Eval.OneSided`).

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Remark 6.3.2, p. 111.
* M. Marshall, *Positive Polynomials and Sums of Squares*, Proposition 1.2.4, p. 7.
-/

public section

open MvPolynomial Finsupp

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

/-- Dehomogenization (`x₀ ↦ 1`) of a monomial in `x₀` and the `xᵢ`. -/
theorem aeval_dehomogenize_monomial (k : ℕ) (m : σ →₀ ℕ) (c : R) :
    aeval (fun o : Option σ => o.elim (1 : MvPolynomial σ R) X)
      (monomial (single none k + m.mapDomain some) c) = monomial m c := by
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_single_index (by simp), Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]
  simp [one_pow, monomial_eq]

/-- Dehomogenization (`x₀ ↦ 1`) inverts homogenization. -/
theorem aeval_homogenize (d : ℕ) (f : MvPolynomial σ R) :
    aeval (fun o : Option σ => o.elim (1 : MvPolynomial σ R) X) (homogenize d f) = f := by
  rw [homogenize_def, map_sum]
  simp only [aeval_dehomogenize_monomial]
  exact f.support_sum_monomial_coeff

/-- Evaluating the dehomogenization at `x` is evaluating at `(1, x)`. -/
theorem eval_aeval_dehomogenize (x : σ → R) (H : MvPolynomial (Option σ) R) :
    eval x (aeval (fun o : Option σ => o.elim (1 : MvPolynomial σ R) X) H) =
      eval (fun o => o.elim 1 x) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

/-- `x₀ᵈ f(x/x₀)` evaluated at `(1, x)` is `f(x)`. -/
theorem eval_homogenize_elim_one (d : ℕ) (f : MvPolynomial σ R) (x : σ → R) :
    eval (fun o => o.elim 1 x) (homogenize d f) = eval x f := by
  rw [← eval_aeval_dehomogenize, aeval_homogenize]

end Homogenize

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A polynomial over an ordered field that is nonnegative to the right of `a` is nonnegative
at `a`. -/
theorem _root_.Polynomial.eval_nonneg_of_forall_gt {p : Polynomial R} {a : R}
    (h : ∀ x, a < x → 0 ≤ p.eval x) :
    0 ≤ p.eval a := by
  by_contra! ha
  obtain ⟨-, u, -, hau, -, hu⟩ := p.exists_derivSignLeft_derivSignRight a
  rw [p.derivSignRight_eq_sign_eval ha.ne, sign_neg ha] at hu
  have hx : (a + u) / 2 ∈ Set.Ioo a u := ⟨by linarith, by linarith⟩
  have := h _ hx.1
  have h2 := hu _ hx
  rw [sign_eq_neg_one_iff] at h2
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A form `H` of degree `d` in `x₀, x` satisfies `H(s, x) = sᵈ H(1, x/s)` for `s ≠ 0`. -/
theorem eval_elim_of_isHomogeneous {d : ℕ} {H : MvPolynomial (Option σ) R}
    (hH : H.IsHomogeneous d) {s : R} (hs : s ≠ 0) (x : σ → R) :
    eval (fun o => o.elim s x) H =
      s ^ d * eval (s⁻¹ • x) (aeval (fun o : Option σ => o.elim (1 : MvPolynomial σ R) X) H) := by
  have : (fun o : Option σ => o.elim s x) = s • fun o => o.elim 1 (s⁻¹ • x) := by
    ext o; cases o <;> simp [hs]
  rw [this, hH.eval_smul, eval_aeval_dehomogenize]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- For `s ≠ 0` and `totalDegree f ≤ d`, the homogenization at `(s, x)` is `sᵈ f(x/s)`. -/
theorem eval_homogenize_elim {d : ℕ} {f : MvPolynomial σ R} (hf : f.totalDegree ≤ d)
    {s : R} (hs : s ≠ 0) (x : σ → R) :
    eval (fun o => o.elim s x) (homogenize d f) = s ^ d * eval (s⁻¹ • x) f := by
  rw [eval_elim_of_isHomogeneous (isHomogeneous_homogenize hf) hs, aeval_homogenize]

/-- Two forms of the same degree with the same dehomogenization are equal. -/
theorem eq_of_aeval_dehomogenize_eq {d : ℕ}
    {H₁ H₂ : MvPolynomial (Option σ) R} (h₁ : H₁.IsHomogeneous d) (h₂ : H₂.IsHomogeneous d)
    (h : aeval (fun o : Option σ => o.elim (1 : MvPolynomial σ R) X) H₁ =
      aeval (fun o : Option σ => o.elim (1 : MvPolynomial σ R) X) H₂) : H₁ = H₂ := by
  have : Infinite R := Infinite.of_injective _ Nat.cast_injective
  have hD : (H₁ - H₂) * X none = 0 := MvPolynomial.funext fun b => by
    have hb : b = fun o => o.elim (b none) (b ∘ some) := by ext o; cases o <;> rfl
    rw [map_zero, map_mul, eval_X]
    by_cases hs : b none = 0
    · rw [hs, mul_zero]
    · rw [hb, eval_elim_of_isHomogeneous (h₁.sub h₂) hs, map_sub, h, sub_self, map_zero,
        mul_zero, zero_mul]
  rw [mul_eq_zero, sub_eq_zero] at hD
  exact hD.resolve_right (X_ne_zero _)

/-- **Homogenization preserves psd in even degree.** For `d` even and `totalDegree f ≤ d`, the
homogenization `x₀ᵈ f(x/x₀)` is psd if and only if `f` is (Marshall, Proposition 1.2.4, p. 7). -/
theorem posSemidef_homogenize_iff {d : ℕ} (hd : Even d) {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ d) : PosSemidef (homogenize d f) ↔ PosSemidef f := by
  refine ⟨fun h => posSemidef_iff.2 fun x => ?_, fun h => posSemidef_iff.2 fun b => ?_⟩
  · rw [← eval_homogenize_elim_one d f x]
    exact posSemidef_iff.1 h _
  have hb : b = fun o => o.elim (b none) (b ∘ some) := by ext o; cases o <;> rfl
  have hP (s : R) := Polynomial.eval_aeval_mvPolynomial
    (fun o : Option σ => o.elim Polynomial.X fun i => Polynomial.C (b (some i))) s (homogenize d f)
  have key (s : R) (hs : s ≠ 0) : 0 ≤ eval (fun o => o.elim s (b ∘ some)) (homogenize d f) := by
    rw [eval_homogenize_elim hf hs]
    exact mul_nonneg (hd.pow_nonneg s) (posSemidef_iff.1 h _)
  have hP' (s : R) : eval (fun o => o.elim s (b ∘ some)) (homogenize d f) =
      (aeval (fun o : Option σ => o.elim Polynomial.X fun i => Polynomial.C (b (some i)))
        (homogenize d f)).eval s := by
    have hfun : (fun o : Option σ => o.elim s (b ∘ some)) = fun o =>
        (o.elim Polynomial.X fun i => Polynomial.C (b (some i))).eval s := by
      funext o; cases o <;> simp
    rw [hP, hfun]
  rw [hb]
  by_cases hs : b none = 0
  · rw [hs, hP']
    exact Polynomial.eval_nonneg_of_forall_gt fun x hx => (hP' x) ▸ key x hx.ne'
  · exact key _ hs

/-- **Homogenization preserves sums of squares in even degree.** For `d` even and
`totalDegree f ≤ d`, the homogenization `x₀ᵈ f(x/x₀)` is a sum of squares if and only if `f` is
(Marshall, Proposition 1.2.4, p. 7). -/
theorem isSumSq_homogenize_iff {d : ℕ} (hd : Even d) {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ d) : IsSumSq (homogenize d f) ↔ IsSumSq f := by
  constructor
  · intro h
    obtain ⟨k, g, hg⟩ := IsSumSq.exists_fin h
    rw [← aeval_homogenize d f, hg, map_sum]
    simpa only [map_pow] using IsSumSq.sum_sq Finset.univ _
  intro h
  obtain ⟨k, g, rfl⟩ := IsSumSq.exists_fin h
  have hw := weight_le_of_sum_sq Finset.univ g (fun _ => 1) d (fun m hm => by
    rw [weight_const_eq, one_mul, Nat.cast_le]
    have := (le_totalDegree (MvPolynomial.mem_support_iff.2 hm)).trans hf
    simpa [weight_apply] using this)
  have hg (i : Fin k) : (g i).totalDegree ≤ d / 2 := by
    refine Finset.sup_le fun m hm => ?_
    have := hw i (Finset.mem_univ i) m (MvPolynomial.mem_support_iff.1 hm)
    rw [weight_const_eq, one_mul, weight_apply] at this
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
    omega
  have heq : homogenize d (∑ i, g i ^ 2) = ∑ i, homogenize (d / 2) (g i) ^ 2 := by
    refine eq_of_aeval_dehomogenize_eq (isHomogeneous_homogenize hf) ?_ ?_
    · refine IsHomogeneous.sum _ _ _ fun i _ => ?_
      convert (isHomogeneous_homogenize (hg i)).pow 2 using 1
      obtain ⟨j, rfl⟩ := hd
      omega
    · simp only [aeval_homogenize, map_sum, map_pow]
  rw [heq]
  exact IsSumSq.sum_sq _ _

/-- **Dehomogenization.** For even `d`, if every psd polynomial of total degree at most `d` in the
variables `x` is a sum of squares, then so is every psd form of degree `d` in `x₀, x`
(Marshall, Proposition 1.2.4, p. 7). -/
theorem isSumSq_of_mem_psdForms_option {d : ℕ} (hd : Even d)
    (H : ∀ g : MvPolynomial σ R, g.totalDegree ≤ d → PosSemidef g → IsSumSq g)
    {F : MvPolynomial (Option σ) R} (hF : F ∈ psdForms (Option σ) R d) : IsSumSq F := by
  obtain ⟨hF1, hF2⟩ := mem_psdForms.1 hF
  set g := aeval (fun o : Option σ => o.elim (1 : MvPolynomial σ R) X) F with hg
  have hgd : g.totalDegree ≤ d :=
    (totalDegree_aeval_le (fun o => by cases o <;> simp) F).trans hF1.totalDegree_le
  have hFg : homogenize d g = F :=
    eq_of_aeval_dehomogenize_eq (isHomogeneous_homogenize hgd) hF1 (by rw [aeval_homogenize])
  have hgp : PosSemidef g := posSemidef_iff.2 fun x => by
    rw [hg, eval_aeval_dehomogenize]
    exact hF2.nonneg _
  rw [← hFg, isSumSq_homogenize_iff hd hgd]
  exact H g hgd hgp

/-- **Sums of squares of forms.** If a form of degree `d` over an ordered field is the sum of
the squares of a family of polynomials, then each member of the family is a form of degree
`d / 2` (Bochnak–Coste–Roy, Remark 6.3.2, p. 111). -/
theorem isHomogeneous_of_eq_sum_sq {d k : ℕ} {f : MvPolynomial σ R} (hhom : f.IsHomogeneous d)
    {g : Fin k → MvPolynomial σ R} (hf : f = ∑ i, g i ^ 2) (i : Fin k) :
    (g i).IsHomogeneous (d / 2) := by
  subst hf
  have hup := weight_le_of_sum_sq Finset.univ g (fun _ => 1) d (fun m hm => by
    rw [weight_const_eq, one_mul, Nat.cast_le]; exact (hhom hm).le) i (Finset.mem_univ i)
  have hlow := weight_le_of_sum_sq Finset.univ g (fun _ => -1) (-d) (fun m hm => by
    rw [weight_const_eq]; have := hhom hm; omega) i (Finset.mem_univ i)
  intro m hm
  have h1 := hup m hm
  have h2 := hlow m hm
  rw [weight_const_eq] at h1 h2
  omega

/-- **Sums of squares of forms.** A form of degree `d` over an ordered field that is a sum of
squares of polynomials is a sum of squares of forms of degree `d / 2` (Bochnak–Coste–Roy,
Remark 6.3.2, p. 111). For odd `d` such a form is zero and the list is empty. -/
theorem exists_isHomogeneous_sum_sq_of_isSumSq {d : ℕ} {f : MvPolynomial σ R}
    (hhom : f.IsHomogeneous d) (hf : IsSumSq f) :
    ∃ l : List (MvPolynomial σ R), (∀ g ∈ l, g.IsHomogeneous (d / 2)) ∧
      f = (l.map (· ^ 2)).sum := by
  obtain ⟨k, g, rfl⟩ := IsSumSq.exists_fin hf
  refine ⟨List.ofFn g, fun p hp => ?_, by simp [List.sum_ofFn]⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
  exact isHomogeneous_of_eq_sum_sq hhom rfl i

end OrderedField

end MvPolynomial

end POLY
