/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Elimination and extension by resultants

Let `F` be a field and `f, g ∈ F[x₀, x₁, …, xₙ]`. Viewing `f` and `g` as polynomials in `x₀`
with coefficients in `F[x₁, …, xₙ]` (Mathlib's `MvPolynomial.finSuccEquiv`), let `c_f, c_g` be
their leading coefficients and `h = Res_{x₀}(f, g) ∈ F[x₁, …, xₙ]` their resultant. Then `h`
lies in the ideal `(f, g)` (the elimination property), and if `F` is algebraically closed and
`f, g` have positive degree in `x₀`, then for `c ∈ Fⁿ` the value `h(c)` vanishes exactly when
`c_f(c) = c_g(c) = 0` or `f(a, c) = g(a, c) = 0` for some `a ∈ F` (the extension property).
This is synopsis item 4.10, with the eliminated variable written `x₀` instead of `x₁`.

## Main definitions

* `POLY.MvPolynomial.resultantFinSucc f g`: the resultant of `f` and `g` in the variable `x₀`.

## Main results

* `POLY.MvPolynomial.rename_resultantFinSucc_mem_span`: `h ∈ (f, g)`.
* `POLY.MvPolynomial.eval_resultantFinSucc_eq_zero_iff`: the characterization of the zeros of
  `h` over an algebraically closed field.
* `POLY.Polynomial.resultant_eq_zero_iff_exists_eval_eq_zero`: over an algebraically closed
  field, `Res_{m,k}(p, q) = 0` with `deg p = m ≥ 1` exactly when `p` and `q` have a common root.

## References

* D. A. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., §3.6,
  Proposition 5 and formula (8), pp. 164 and 167, Proposition 6, p. 167, Corollary 7, p. 168.
* B. Mishra, *Algorithmic Algebra*, Lemma 7.3.1, p. 233.
-/

public section

open MvPolynomial

namespace POLY

namespace MvPolynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- Renaming the variables of `g ∈ F[x₁, …, xₙ]` into `F[x₀, …, xₙ]` and then splitting off
`x₀` gives the constant polynomial `g`. -/
private theorem finSuccEquiv_rename_succ (g : MvPolynomial (Fin n) F) :
    finSuccEquiv F n (rename Fin.succ g) = Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- The **resultant in the variable `x₀`** of `f, g ∈ F[x₀, …, xₙ]`: the resultant of `f` and
`g` regarded as polynomials in `x₀` over `F[x₁, …, xₙ]`, at their degrees in `x₀`. -/
noncomputable def resultantFinSucc (f g : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin n) F :=
  (finSuccEquiv F n f).resultant (finSuccEquiv F n g)

/-- Unfolding `resultantFinSucc`. -/
theorem resultantFinSucc_def (f g : MvPolynomial (Fin (n + 1)) F) :
    resultantFinSucc f g = (finSuccEquiv F n f).resultant (finSuccEquiv F n g) := by
  rw [resultantFinSucc]

/-- **Elimination property.** If `f` or `g` has positive degree in `x₀`, then the resultant
`h = Res_{x₀}(f, g)`, an element of `F[x₁, …, xₙ]`, lies in the ideal `(f, g)` of
`F[x₀, …, xₙ]`. (Cox–Little–O'Shea, §3.6, Proposition 5, p. 164.) -/
theorem rename_resultantFinSucc_mem_span {f g : MvPolynomial (Fin (n + 1)) F}
    (h : 0 < (finSuccEquiv F n f).natDegree ∨ 0 < (finSuccEquiv F n g).natDegree) :
    rename Fin.succ (resultantFinSucc f g) ∈ Ideal.span {f, g} := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (finSuccEquiv F n f) (finSuccEquiv F n g) le_rfl le_rfl (by omega)
  refine Ideal.mem_span_pair.mpr ⟨(finSuccEquiv F n).symm p, (finSuccEquiv F n).symm q, ?_⟩
  apply (finSuccEquiv F n).injective
  rw [resultantFinSucc_def, finSuccEquiv_rename_succ, ← hpq]
  simp [mul_comm]

/-- Over an algebraically closed field, if `deg p = m ≥ 1` and `deg q ≤ k`, then the resultant
`Res_{m,k}(p, q)` vanishes if and only if `p` and `q` have a common root. -/
theorem _root_.POLY.Polynomial.resultant_eq_zero_iff_exists_eval_eq_zero [IsAlgClosed F]
    {p q : Polynomial F} {m k : ℕ} (hp : p.natDegree = m) (hm : 0 < m) (hq : q.natDegree ≤ k) :
    p.resultant q m k = 0 ↔ ∃ a, p.eval a = 0 ∧ q.eval a = 0 := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  subst hp
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, mul_eq_zero,
    Polynomial.coeff_natDegree,
    or_iff_right (pow_ne_zero d (Polynomial.leadingCoeff_ne_zero.mpr hp0)),
    Polynomial.resultant_eq_zero_iff, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F p q]
  simp [hp0]

/-- **Extension property.** Let `F` be algebraically closed and let `f, g ∈ F[x₀, …, xₙ]` have
positive degree in `x₀`, with leading coefficients `c_f, c_g ∈ F[x₁, …, xₙ]` in `x₀`. For
`c ∈ Fⁿ`, the resultant `h = Res_{x₀}(f, g)` vanishes at `c` if and only if
`c_f(c) = c_g(c) = 0` or there is `a ∈ F` with `f(a, c) = g(a, c) = 0`.
(Cox–Little–O'Shea, §3.6, Proposition 6, p. 167, and Corollary 7, p. 168.) -/
theorem eval_resultantFinSucc_eq_zero_iff [IsAlgClosed F] {f g : MvPolynomial (Fin (n + 1)) F}
    (hf : 0 < (finSuccEquiv F n f).natDegree) (hg : 0 < (finSuccEquiv F n g).natDegree)
    (c : Fin n → F) :
    eval c (resultantFinSucc f g) = 0 ↔
      (eval c (finSuccEquiv F n f).leadingCoeff = 0 ∧
          eval c (finSuccEquiv F n g).leadingCoeff = 0) ∨
        ∃ a : F, eval (Fin.cons a c) f = 0 ∧ eval (Fin.cons a c) g = 0 := by
  set P := finSuccEquiv F n f
  set Q := finSuccEquiv F n g
  have hlt : ∀ {R : Polynomial (MvPolynomial (Fin n) F)}, 0 < R.natDegree →
      (R.map (eval c)).coeff R.natDegree = 0 → (R.map (eval c)).natDegree < R.natDegree :=
    fun {R} hR h0 ↦ lt_of_le_of_ne Polynomial.natDegree_map_le fun h ↦ by
      rw [← h, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at h0
      rw [h0, Polynomial.natDegree_zero] at h
      omega
  have heq : ∀ {R : Polynomial (MvPolynomial (Fin n) F)},
      (R.map (eval c)).coeff R.natDegree ≠ 0 → (R.map (eval c)).natDegree = R.natDegree :=
    fun h0 ↦ le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero h0)
  have hlc : ∀ R : Polynomial (MvPolynomial (Fin n) F),
      eval c R.leadingCoeff = (R.map (eval c)).coeff R.natDegree := fun R ↦ by
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]
  rw [resultantFinSucc_def, ← Polynomial.resultant_map_map]
  simp only [eval_eq_eval_mv_eval']
  by_cases hp : eval c P.leadingCoeff = 0
  · by_cases hq : eval c Q.leadingCoeff = 0
    · simp only [hp, hq, and_self, true_or, iff_true]
      exact Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ (hlt hf (hlc P ▸ hp))
        (hlt hg (hlc Q ▸ hq))
    · rw [Polynomial.resultant_comm, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)),
        POLY.Polynomial.resultant_eq_zero_iff_exists_eval_eq_zero (heq (hlc Q ▸ hq)) hg
          Polynomial.natDegree_map_le]
      simp only [hq, and_false, false_or]
      exact exists_congr fun a ↦ and_comm
  · rw [POLY.Polynomial.resultant_eq_zero_iff_exists_eval_eq_zero (heq (hlc P ▸ hp)) hf
      Polynomial.natDegree_map_le]
    simp only [hp, false_and, false_or]
    exact Iff.rfl

end MvPolynomial

end POLY
