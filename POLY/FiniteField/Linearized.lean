/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.FiniteField.PermutationPolynomial
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# Linearized polynomials

Let `K = 𝔽_q` be a finite field and `F` a field containing `K` (in the source `F = 𝔽_{q^m}`).
A `q`-polynomial, or linearized polynomial, over `F` is a polynomial
`L(x) = ∑ aᵢ x^{qⁱ}` with coefficients in `F`. This file defines `q`-polynomials and states
their basic theory (synopsis item 9.8): `𝔽_q`-linearity of the polynomial map, the root
subspace and the multiplicities of roots, the converse for subspaces, and the permutation
criterion. The statements hold for every field `F` containing `𝔽_q`, and the permutation
criterion for every finite such field.

The polynomial `∏_{β ∈ U} (x - β)` of a finite additive subgroup `U` is TauCeti's
`AddSubgroup.additivePolynomial` (see `AddSubgroup.additivePolynomial_eq_prod`), which is shown
there to be additive with root set `U`.

## Main definitions

* `POLY.Polynomial.IsLinearized q L`: every exponent occurring in `L` is a power of `q`.

## Main results

* `POLY.Polynomial.IsLinearized.aeval_add`, `POLY.Polynomial.IsLinearized.aeval_smul`: a
  `q`-polynomial defines an `𝔽_q`-linear map on every extension field.
* `POLY.Polynomial.IsLinearized.exists_submodule_eq_rootSet`: the roots form an
  `𝔽_q`-subspace.
* `POLY.Polynomial.IsLinearized.exists_rootMultiplicity_eq_pow`: all roots have the same
  multiplicity `q^k`, with `k = 0` exactly when the coefficient of `x` is nonzero.
* `POLY.Polynomial.isLinearized_prod_X_sub_C_submodule`: `∏_{β ∈ U} (x - β)` is a
  `q`-polynomial for every `𝔽_q`-subspace `U` of a finite field `F`.
* `POLY.Polynomial.IsLinearized.isPermutationPolynomial_iff`: a `q`-polynomial over a finite
  field `F` is a permutation polynomial of `F` if and only if `0` is its only root in `F`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Definition 3.49 with (3.11) and (3.12),
  p. 108, Theorem 3.50, p. 108, Theorem 3.52, p. 110, and Theorem 7.9, p. 351.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Def

variable {F : Type*} [CommRing F]

/-- A polynomial `L` is a **`q`-polynomial** (linearized polynomial) if it has the form
`L(x) = ∑ aᵢ x^{qⁱ}`: every exponent with a nonzero coefficient is a power of `q`.
See Lidl–Niederreiter, *Finite Fields*, Definition 3.49, p. 108. -/
def IsLinearized (q : ℕ) (L : F[X]) : Prop :=
  ∀ n ∈ L.support, ∃ i : ℕ, n = q ^ i

/-- Unfolding `POLY.Polynomial.IsLinearized`. -/
theorem isLinearized_iff {q : ℕ} {L : F[X]} :
    IsLinearized q L ↔ ∀ n ∈ L.support, ∃ i : ℕ, n = q ^ i := by
  rw [IsLinearized]

/-- The zero polynomial is a `q`-polynomial. -/
theorem isLinearized_zero (q : ℕ) : IsLinearized q (0 : F[X]) := by
  simp [isLinearized_iff]

/-- A monomial `a x^{qⁱ}` is a `q`-polynomial. -/
theorem isLinearized_monomial (q i : ℕ) (a : F) : IsLinearized q (monomial (q ^ i) a) := by
  classical
  rw [isLinearized_iff]
  intro n hn
  exact ⟨i, Finset.mem_singleton.mp (support_monomial_subset _ _ hn)⟩

/-- A sum of `q`-polynomials is a `q`-polynomial. -/
theorem IsLinearized.add {q : ℕ} {L M : F[X]} (hL : IsLinearized q L)
    (hM : IsLinearized q M) : IsLinearized q (L + M) := by
  classical
  rw [isLinearized_iff] at *
  intro n hn
  rcases Finset.mem_union.mp (support_add hn) with h | h
  exacts [hL n h, hM n h]

end Def

variable {K : Type*} [Field K] [Fintype K] {F : Type*} [Field F] [Algebra K F]

/-- **Additivity**: a `q`-polynomial `L` over `F ⊇ 𝔽_q`, `q = |K|`, satisfies
`L(β + γ) = L(β) + L(γ)` on every extension field `E` of `F`. See Lidl–Niederreiter,
*Finite Fields*, (3.11), p. 108. -/
theorem IsLinearized.aeval_add {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    {E : Type*} [Field E] [Algebra F E] (β γ : E) :
    aeval (β + γ) L = aeval β L + aeval γ L := by
  sorry

/-- **Homogeneity**: a `q`-polynomial `L` over `F ⊇ 𝔽_q`, `q = |K|`, satisfies
`L(cβ) = c L(β)` for `c ∈ 𝔽_q` on every extension field `E` of `F`. See Lidl–Niederreiter,
*Finite Fields*, (3.12), p. 108. -/
theorem IsLinearized.aeval_smul {L : F[X]} (hL : IsLinearized (Fintype.card K) L)
    {E : Type*} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E] (c : K) (β : E) :
    aeval (c • β) L = c • aeval β L := by
  sorry

/-- **Roots form a subspace**: the roots in an extension field `E` of a nonzero `q`-polynomial
over `F ⊇ 𝔽_q` form an `𝔽_q`-linear subspace of `E`. See Lidl–Niederreiter, *Finite Fields*,
Theorem 3.50, p. 108. -/
theorem IsLinearized.exists_submodule_eq_rootSet {L : F[X]}
    (hL : IsLinearized (Fintype.card K) L) (hL0 : L ≠ 0)
    (E : Type*) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E] :
    ∃ U : Submodule K E, (U : Set E) = L.rootSet E := by
  sorry

/-- **Multiplicities of the roots**: in a splitting field `E` of a nonzero `q`-polynomial `L`
over `F ⊇ 𝔽_q`, all roots of `L` have the same multiplicity `q^k`, and `k = 0` (all roots are
simple) if and only if the coefficient `a₀` of `x` in `L` is nonzero. See Lidl–Niederreiter,
*Finite Fields*, Theorem 3.50, p. 108. -/
theorem IsLinearized.exists_rootMultiplicity_eq_pow {L : F[X]}
    (hL : IsLinearized (Fintype.card K) L) (hL0 : L ≠ 0)
    (E : Type*) [Field E] [Algebra F E] [IsSplittingField F E L] :
    ∃ k : ℕ, (∀ β ∈ L.rootSet E,
      (L.map (algebraMap F E)).rootMultiplicity β = Fintype.card K ^ k) ∧
      (k = 0 ↔ L.coeff 1 ≠ 0) := by
  sorry

/-- **Subspace polynomials are `q`-polynomials**: for every `𝔽_q`-linear subspace `U` of a
finite field `F ⊇ 𝔽_q`, the polynomial `∏_{β ∈ U} (x - β)` is a `q`-polynomial over `F`.
See Lidl–Niederreiter, *Finite Fields*, Theorem 3.52, p. 110. -/
theorem isLinearized_prod_X_sub_C_submodule [Finite F] (U : Submodule K F) [Fintype U] :
    IsLinearized (Fintype.card K) (∏ β : U, (X - C (β : F))) := by
  sorry

/-- **Permutation criterion**: a `q`-polynomial `L` over a finite field `F ⊇ 𝔽_q` is a
permutation polynomial of `F` if and only if `0` is its only root in `F`. See
Lidl–Niederreiter, *Finite Fields*, Theorem 7.9, p. 351, applied to the field `F`. -/
theorem IsLinearized.isPermutationPolynomial_iff [Finite F] {L : F[X]}
    (hL : IsLinearized (Fintype.card K) L) :
    IsPermutationPolynomial L ↔ ∀ β : F, L.eval β = 0 → β = 0 := by
  sorry

end Polynomial

end POLY
