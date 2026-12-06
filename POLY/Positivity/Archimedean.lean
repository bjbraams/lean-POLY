/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import POLY.Positivity.Basic

/-!
# Archimedean representation theorems: Schmüdgen, Putinar, Pólya

Over `ℝ`, positivity on a compact basic closed semialgebraic set `K_S` has denominator-free
certificates. Schmüdgen's theorem (synopsis item 15.8): if `K_S` is compact, every polynomial
positive on `K_S` lies in the preordering `T_S`; moreover `K_S` is compact if and only if `T_S`
is archimedean (Wörmann). Putinar's theorem (synopsis item 15.9): if the quadratic module
`M_S` is archimedean, every polynomial positive on `K_S` lies in `M_S`; archimedean `M_S`
forces compact `K_S`, but not conversely. Pólya's theorem (synopsis item 15.10): a form
positive on the standard simplex acquires positive coefficients after multiplication by a
power of `x₁ + ⋯ + xₙ`.

## Main results

* `POLY.MvPolynomial.mem_preordering_of_isCompact`: Schmüdgen's theorem.
* `POLY.MvPolynomial.isCompact_basicClosedSet_iff`: `K_S` compact iff `T_S` archimedean.
* `POLY.MvPolynomial.add_C_mem_preordering_of_isCompact`: `f ≥ 0` on `K_S` gives
  `f + ε ∈ T_S`.
* `POLY.MvPolynomial.mem_quadraticModule_of_isArchimedeanSet`: Putinar's theorem.
* `POLY.MvPolynomial.isArchimedeanSet_quadraticModule_iff`,
  `POLY.MvPolynomial.isCompact_basicClosedSet_of_isArchimedeanSet`,
  `POLY.MvPolynomial.exists_isCompact_not_isArchimedeanSet_quadraticModule`.
* `POLY.MvPolynomial.polya`: Pólya's theorem.

## References

* M. Marshall, *Positive Polynomials and Sums of Squares*, Theorem 5.5.1, p. 81,
  Theorem 5.6.1, p. 83, Theorem 6.1.1, p. 87, Corollary 6.1.2 and the following Note, p. 88,
  Example 7.3.1, p. 103.
* A. Prestel, C. N. Delzell, *Positive Polynomials*, Definition 5.1.11, p. 116,
  Corollary 5.1.14, p. 117, Theorem 5.1.17, p. 118, Theorem 5.2.9, p. 123, Theorem 5.3.8,
  p. 129, Exercise 5.5.8, p. 136.
-/

public section

open MvPolynomial

namespace POLY

namespace MvPolynomial

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- **Schmüdgen's theorem.** Let `g` be a finite family in `ℝ[x₁, …, xₙ]` with compact
`K_S = {a : gᵢ(a) ≥ 0}`. Every `f` with `f > 0` on `K_S` lies in the preordering `T_S`
(Marshall, Corollary 6.1.2, p. 88; Prestel–Delzell, Theorem 5.2.9, p. 123). -/
theorem mem_preordering_of_isCompact {g : ι → MvPolynomial (Fin n) ℝ}
    (hK : IsCompact (basicClosedSet g)) {f : MvPolynomial (Fin n) ℝ}
    (hf : ∀ a ∈ basicClosedSet g, 0 < eval a f) : f ∈ preordering g := by
  sorry

/-- **Wörmann's theorem.** For a finite family `g` in `ℝ[x₁, …, xₙ]`, the set `K_S` is compact if
and only if the preordering `T_S` is archimedean (Marshall, Theorem 6.1.1, p. 87;
Prestel–Delzell, Theorem 5.1.17, p. 118). -/
theorem isCompact_basicClosedSet_iff (g : ι → MvPolynomial (Fin n) ℝ) :
    IsCompact (basicClosedSet g) ↔ IsArchimedeanSet (preordering g) := by
  sorry

/-- **Schmüdgen's theorem, nonnegative case.** If `K_S` is compact and `f ≥ 0` on `K_S`, then
`f + ε ∈ T_S` for every real `ε > 0` (Marshall, Note after Corollary 6.1.2, p. 88). -/
theorem add_C_mem_preordering_of_isCompact {g : ι → MvPolynomial (Fin n) ℝ}
    (hK : IsCompact (basicClosedSet g)) {f : MvPolynomial (Fin n) ℝ}
    (hf : ∀ a ∈ basicClosedSet g, 0 ≤ eval a f) {ε : ℝ} (hε : 0 < ε) :
    f + C ε ∈ preordering g := by
  sorry

/-- **Putinar's theorem.** Let `g` be a finite family in `ℝ[x₁, …, xₙ]` whose quadratic module
`M_S` is archimedean. Every `f` with `f > 0` on `K_S` lies in `M_S`, that is,
`f = σ₀ + σ₁g₁ + ⋯ + σₛgₛ` with sums of squares `σⱼ` (Marshall, Theorem 5.6.1, p. 83;
Prestel–Delzell, Theorem 5.3.8, p. 129). -/
theorem mem_quadraticModule_of_isArchimedeanSet {g : ι → MvPolynomial (Fin n) ℝ}
    (hM : IsArchimedeanSet (quadraticModule g)) {f : MvPolynomial (Fin n) ℝ}
    (hf : ∀ a ∈ basicClosedSet g, 0 < eval a f) : f ∈ quadraticModule g := by
  sorry

/-- The quadratic module `M_S` is archimedean if and only if `N - (x₁² + ⋯ + xₙ²) ∈ M_S` for
some natural number `N` (Prestel–Delzell, Corollary 5.1.14, p. 117). -/
theorem isArchimedeanSet_quadraticModule_iff (g : ι → MvPolynomial (Fin n) ℝ) :
    IsArchimedeanSet (quadraticModule g) ↔
      ∃ N : ℕ, (N : MvPolynomial (Fin n) ℝ) - ∑ i, X i ^ 2 ∈ quadraticModule g := by
  sorry

/-- If the quadratic module `M_S` is archimedean, then `K_S` is compact (Prestel–Delzell,
Corollary 5.1.14, p. 117). -/
theorem isCompact_basicClosedSet_of_isArchimedeanSet {g : ι → MvPolynomial (Fin n) ℝ}
    (hM : IsArchimedeanSet (quadraticModule g)) : IsCompact (basicClosedSet g) := by
  sorry

/-- **Compactness does not make the quadratic module archimedean** (Jacobi–Prestel). There is a
finite family `g` in `ℝ[x₁, …, xₙ]` with `K_S` compact and `M_S` not archimedean (Marshall,
Example 7.3.1, p. 103). -/
theorem exists_isCompact_not_isArchimedeanSet_quadraticModule :
    ∃ (n s : ℕ) (g : Fin s → MvPolynomial (Fin n) ℝ),
      IsCompact (basicClosedSet g) ∧ ¬ IsArchimedeanSet (quadraticModule g) := by
  sorry

/-- **Pólya's theorem.** Let `f ∈ ℝ[x₁, …, xₙ]`, `n ≥ 1`, be a form of degree `d` with `f > 0` on
the standard simplex `{a : aᵢ ≥ 0, ∑ aᵢ = 1}`. Then for some `N ≥ 0` every monomial of degree
`d + N` has a positive coefficient in `(x₁ + ⋯ + xₙ)ᴺ f` (Prestel–Delzell, Exercise 5.5.8,
p. 136; Marshall, Theorem 5.5.1, p. 81, states nonnegativity). The hypothesis `n ≥ 1` is
needed: for `n = 0` the simplex is empty. -/
theorem polya {σ : Type*} [Fintype σ] [Nonempty σ] {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.IsHomogeneous d)
    (hpos : ∀ a : σ → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 → 0 < eval a f) :
    ∃ N : ℕ, ∀ m : σ →₀ ℕ, m.degree = d + N → 0 < ((∑ i, X i) ^ N * f).coeff m := by
  sorry

end MvPolynomial

end POLY
