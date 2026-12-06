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
theorem finSuccEquiv_rename_succ (g : MvPolynomial (Fin n) F) :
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
  sorry

end MvPolynomial

end POLY
