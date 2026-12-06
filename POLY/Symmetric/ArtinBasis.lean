/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The polynomial ring is free over the symmetric polynomials (Artin basis)

Let `R` be a commutative ring. The polynomial ring `R[x₁, …, xₙ]` is a free module of rank `n!`
over the subalgebra `R[x₁, …, xₙ]^{S_n}` of symmetric polynomials, with basis the monomials
`x₁^{v₁} ⋯ xₙ^{vₙ}` with `0 ≤ vᵢ ≤ i - 1` (synopsis item 6.2(d)). With the variables indexed by
`Fin n`, the exponent of `x_i` ranges over `0, …, i`, so the basis is indexed by the dependent
functions `(i : Fin n) → Fin (i + 1)`, a type with `n!` elements.

The proof uses the tower `R[x]^{S_n} ⊂ R[x₁, …, x_{n-1}]^{S_{n-1}}[xₙ]` and the monic relation
`∏_{i=1}^n (xₙ - xᵢ) = 0`, of degree `n` in `xₙ` with coefficients in `R[x]^{S_n}`.

## Main definitions

* `POLY.MvPolynomial.artinMonomial n R v`: the monomial `∏ xᵢ^{vᵢ}` for
  `v : (i : Fin n) → Fin (i + 1)`.
* `POLY.MvPolynomial.artinBasis n R`: the Artin basis of `R[x₁, …, xₙ]` over the symmetric
  polynomials.

## Main results

* `POLY.MvPolynomial.linearIndependent_artinMonomial`,
  `POLY.MvPolynomial.span_artinMonomial_eq_top`: the Artin monomials are linearly independent
  over the symmetric polynomials and span the polynomial ring.
* `POLY.MvPolynomial.finrank_symmetricSubalgebra`: the rank is `n!` (proved from the basis).

## References

* N. Bourbaki, *Algebra II, Chapters 4–7*, Springer (1990), Ch. IV, §6, no. 1, Theorem 1(c),
  p. A.IV.62.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The **Artin monomial** `x₀^{v₀} ⋯ x_{n-1}^{v_{n-1}}` attached to exponents
`v : (i : Fin n) → Fin (i + 1)`, so that the exponent of the variable `i` is at most `i`. -/
noncomputable def artinMonomial (v : (i : Fin n) → Fin (i + 1)) : MvPolynomial (Fin n) R :=
  monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (v i : ℕ)) 1

variable {n R}

/-- The Artin monomial of `v` is the monomial with exponent `i ↦ v i` and coefficient `1`. -/
theorem artinMonomial_def (v : (i : Fin n) → Fin (i + 1)) :
    artinMonomial n R v = monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (v i : ℕ)) 1 :=
  (rfl)

/-- The Artin monomial of `v` is the product `∏ᵢ xᵢ^{vᵢ}`. -/
theorem artinMonomial_eq_prod (v : (i : Fin n) → Fin (i + 1)) :
    artinMonomial n R v = ∏ i, X i ^ (v i : ℕ) := by
  rw [artinMonomial, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp

/-- There are `n!` Artin monomials: `∏_{i < n} (i + 1) = n!`. -/
theorem card_artinIndex : Fintype.card ((i : Fin n) → Fin (i + 1)) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ i + 1) n, Finset.prod_range_add_one_eq_factorial]

variable (n R)

/-- **Linear independence of the Artin monomials**: over the symmetric polynomials, the
monomials `∏ xᵢ^{vᵢ}` with `vᵢ ≤ i` are linearly independent. Bourbaki, IV, §6, no. 1,
Theorem 1(c), p. A.IV.62. -/
theorem linearIndependent_artinMonomial :
    LinearIndependent (symmetricSubalgebra (Fin n) R) (artinMonomial n R) := by
  sorry

/-- **The Artin monomials span**: every polynomial in `x₁, …, xₙ` is a combination with
symmetric coefficients of the monomials `∏ xᵢ^{vᵢ}` with `vᵢ ≤ i`. Bourbaki, IV, §6, no. 1,
Theorem 1(c), p. A.IV.62. -/
theorem span_artinMonomial_eq_top :
    Submodule.span (symmetricSubalgebra (Fin n) R) (Set.range (artinMonomial n R)) = ⊤ := by
  sorry

/-- The **Artin basis**: the monomials `∏ xᵢ^{vᵢ}` with `vᵢ ≤ i` form a basis of
`R[x₁, …, xₙ]` as a module over the symmetric polynomials. -/
noncomputable def artinBasis :
    Module.Basis ((i : Fin n) → Fin (i + 1)) (symmetricSubalgebra (Fin n) R)
      (MvPolynomial (Fin n) R) :=
  .mk (linearIndependent_artinMonomial n R) (span_artinMonomial_eq_top n R).ge

/-- The Artin basis vector of index `v` is the Artin monomial of `v`. -/
@[simp]
theorem artinBasis_apply (v : (i : Fin n) → Fin (i + 1)) :
    artinBasis n R v = artinMonomial n R v := by
  simp [artinBasis]

/-- The polynomial ring `R[x₁, …, xₙ]` is a free module over the symmetric polynomials. -/
instance : Module.Free (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  .of_basis (artinBasis n R)

/-- The polynomial ring `R[x₁, …, xₙ]` is a finite module over the symmetric polynomials. -/
instance : Module.Finite (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  .of_basis (artinBasis n R)

/-- **The rank of the polynomial ring over the symmetric polynomials is `n!`**: over a nontrivial
commutative ring, `R[x₁, …, xₙ]` is free of rank `n!` over `R[x₁, …, xₙ]^{S_n}`. -/
theorem finrank_symmetricSubalgebra [Nontrivial R] :
    Module.finrank (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) = n.factorial := by
  rw [Module.finrank_eq_card_basis (artinBasis n R), card_artinIndex]

end MvPolynomial

end POLY
