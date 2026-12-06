/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Power sums

This file states the results of synopsis item 6.4 on the power sums `pₖ = ∑ᵢ xᵢᵏ`:

* (a) if `n!` is invertible in the commutative ring `R`, the symmetric polynomials in `n`
  variables form the polynomial algebra `R[p₁, …, pₙ]`, with `p₁, …, pₙ` algebraically
  independent; over `ℤ` this fails, since `e₂ = ½ (p₁² - p₂)` is not in `ℤ[p₁, p₂]` for `n = 2`;
* (b) over a `ℚ`-algebra, `e_k = ∑_{|λ| = k} ε_λ z_λ⁻¹ p_λ` and `h_k = ∑_{|λ| = k} z_λ⁻¹ p_λ`,
  where `z_λ = ∏ᵢ i^{mᵢ} mᵢ!` with `mᵢ` the number of parts of `λ` equal to `i`, and
  `ε_λ = (-1)^{k - ℓ(λ)}`;
* (c) Waring's formula: over any `R`, for `k ≥ 1`,
  `p_k = ∑ (-1)^{k - |r|} k (|r| - 1)! / (r₁! ⋯ rₙ!) e₁^{r₁} ⋯ eₙ^{rₙ}`, summed over
  `r ∈ ℕⁿ` with `r₁ + 2r₂ + ⋯ + n rₙ = k`, where `|r| = r₁ + ⋯ + rₙ`; the coefficients are
  integers;
* (d) over an integral domain in which `n! ≠ 0`, two `n`-tuples with the same power sums
  `p₁, …, pₙ` are permutations of each other.

Waring's formula is stated as the coefficient formula for TauCeti's Newton polynomial
`TauCeti.newtonMvPolynomial R n k`, the unique polynomial `sₖ` with `sₖ(e₁, …, eₙ) = pₖ`
(`TauCeti.aeval_esymm_newtonMvPolynomial`); the variable `j : Fin n` of `sₖ` stands for
`e_{j+1}`, and `r : Fin n →₀ ℕ` is the exponent vector `(r₁, …, rₙ)`. Generation by
`p₁, …, pₙ` over `ℚ`-algebras is TauCeti's `TauCeti.adjoin_psum_Icc_eq_symmetricSubalgebra`.

## Main definitions

* `POLY.MvPolynomial.psumAlgHom σ R n`: the homomorphism `R[y₁, …, yₙ] → R[x]^{S_N}`,
  `y_{i+1} ↦ p_{i+1}`.
* `POLY.Nat.Partition.zFactor μ`: Macdonald's `z_λ = ∏ᵢ i^{mᵢ} mᵢ!`.
* `POLY.MvPolynomial.waringCoeff k r`: the integer coefficient of Waring's formula.

## Main results

* `POLY.MvPolynomial.psumAlgHom_injective`, `POLY.MvPolynomial.psumAlgHom_surjective`,
  `POLY.MvPolynomial.algebraicIndependent_psum`: item (a).
* `POLY.MvPolynomial.esymm_two_notMem_adjoin_psum`: the counterexample over `ℤ`.
* `POLY.MvPolynomial.esymm_eq_sum_psumPart`, `POLY.MvPolynomial.hsymm_eq_sum_psumPart`:
  item (b).
* `POLY.MvPolynomial.coeff_newtonMvPolynomial`, `POLY.MvPolynomial.prod_factorial_dvd`: item (c).
* `POLY.exists_perm_of_sum_pow_eq`: item (d).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  (2.12), p. 24, (2.14) and (2.14′), pp. 24–25, and (2.10′), p. 23.
* N. Bourbaki, *Algebra II, Chapters 4–7*, Springer (1990), Ch. IV, §6, no. 4, Proposition 3(a),
  p. A.IV.71, and the Corollary, p. A.IV.72.
* D. A. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer
  (2015), §7.1, Theorem 8, p. 352.
-/

public section

namespace POLY

namespace Nat.Partition

/-- Macdonald's **`z_λ`** of a partition `λ`: the product `∏ᵢ i^{mᵢ} mᵢ!` over the distinct
parts `i` of `λ`, where `mᵢ` is the number of parts equal to `i`. It is the order of the
centralizer of a permutation of cycle type `λ`. -/
def zFactor {k : ℕ} (μ : _root_.Nat.Partition k) : ℕ :=
  ∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i * (μ.parts.count i).factorial

/-- `z_λ = ∏ᵢ i^{mᵢ} mᵢ!` over the distinct parts `i` of `λ`. -/
theorem zFactor_def {k : ℕ} (μ : _root_.Nat.Partition k) :
    zFactor μ = ∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i * (μ.parts.count i).factorial :=
  (rfl)

/-- `z_λ` is positive. -/
theorem zFactor_pos {k : ℕ} (μ : _root_.Nat.Partition k) : 0 < zFactor μ := by
  refine Finset.prod_pos fun i hi ↦ ?_
  have := μ.parts_pos (Multiset.mem_toFinset.mp hi)
  positivity

end Nat.Partition

namespace MvPolynomial

open _root_.MvPolynomial

section PsumAlgHom

variable (σ R : Type*) [Fintype σ] [CommSemiring R] (n : ℕ)

/-- The `R`-algebra homomorphism from `R[y₁, …, yₙ]` (variables indexed by `Fin n`) to the
symmetric polynomials in the variables `σ`, sending the variable `i` to the power sum
`p_{i+1}`. -/
noncomputable def psumAlgHom : MvPolynomial (Fin n) R →ₐ[R] symmetricSubalgebra σ R :=
  aeval fun i ↦ ⟨psum σ R (i + 1), psum_isSymmetric σ R _⟩

variable {σ R n}

/-- The underlying polynomial of `psumAlgHom σ R n q` is `q(p₁, …, pₙ)`. -/
theorem psumAlgHom_apply (q : MvPolynomial (Fin n) R) :
    (psumAlgHom σ R n q : MvPolynomial σ R) = aeval (fun i : Fin n ↦ psum σ R (i + 1)) q :=
  (Subalgebra.mvPolynomial_aeval_coe _ _ _).symm

/-- `psumAlgHom σ R n` sends the variable `i` to `p_{i+1}`. -/
@[simp]
theorem psumAlgHom_X (i : Fin n) :
    (psumAlgHom σ R n (X i) : MvPolynomial σ R) = psum σ R (i + 1) := by
  simp [psumAlgHom_apply]

end PsumAlgHom

variable {σ R : Type*} [Fintype σ]

/-- **Algebraic independence of the power sums**: over a commutative ring `R` in which `n!` is
invertible, if `n` is at most the number of variables, the homomorphism `y_{i+1} ↦ p_{i+1}` is
injective. Over `𝔽₂` it is not (`p₂ = p₁²`). Macdonald, I, (2.12), p. 24; Bourbaki, IV, §6,
no. 4, Proposition 3(a), p. A.IV.71. -/
theorem psumAlgHom_injective [CommRing R] {n : ℕ} (hn : n ≤ Fintype.card σ)
    (hR : IsUnit (n.factorial : R)) :
    Function.Injective (psumAlgHom σ R n) := by
  sorry

/-- **The power sums generate the symmetric polynomials**: over a commutative ring `R` in which
`N!` is invertible, `N` the number of variables, every symmetric polynomial is a polynomial in
`p₁, …, pₙ` for every `n ≥ N`. Macdonald, I, (2.12), p. 24; Bourbaki, IV, §6, no. 4,
Proposition 3(a), p. A.IV.71. -/
theorem psumAlgHom_surjective [CommRing R] {n : ℕ} (hn : Fintype.card σ ≤ n)
    (hR : IsUnit ((Fintype.card σ).factorial : R)) :
    Function.Surjective (psumAlgHom σ R n) := by
  sorry

/-- **Algebraic independence of the power sums**: over a commutative ring in which `n!` is
invertible, `p₁, …, pₙ` are algebraically independent whenever `n` is at most the number of
variables. -/
theorem algebraicIndependent_psum [CommRing R] {n : ℕ} (hn : n ≤ Fintype.card σ)
    (hR : IsUnit (n.factorial : R)) :
    AlgebraicIndependent R fun i : Fin n ↦ psum σ R (i + 1) := by
  intro p q hpq
  apply psumAlgHom_injective hn hR
  apply Subtype.ext
  simpa [psumAlgHom_apply] using hpq

/-- **The power sums do not generate over `ℤ`**: in two variables, `e₂ = ½ (p₁² - p₂)` does not
lie in the subring `ℤ[p₁, p₂]`. Macdonald, I, (2.12), p. 24. -/
theorem esymm_two_notMem_adjoin_psum :
    esymm (Fin 2) ℤ 2 ∉ Algebra.adjoin ℤ {psum (Fin 2) ℤ 1, psum (Fin 2) ℤ 2} := by
  sorry

/-- **The elementary symmetric polynomials in the power sums**: over a `ℚ`-algebra,
`e_k = ∑_{|λ| = k} (-1)^{k - ℓ(λ)} z_λ⁻¹ p_λ`, summed over the partitions `λ` of `k`, with
`p_λ = p_{λ₁} p_{λ₂} ⋯` and `ℓ(λ)` the number of parts. For `k = 0` both sides are `1`.
Macdonald, I, (2.14′), p. 25. -/
theorem esymm_eq_sum_psumPart [CommRing R] [Algebra ℚ R] (k : ℕ) :
    esymm σ R k = ∑ μ : _root_.Nat.Partition k,
      ((-1) ^ (k - μ.parts.card) * ((Nat.Partition.zFactor μ : ℚ))⁻¹) • psumPart σ R μ := by
  sorry

/-- **The complete homogeneous symmetric polynomials in the power sums**: over a `ℚ`-algebra,
`h_k = ∑_{|λ| = k} z_λ⁻¹ p_λ`, summed over the partitions `λ` of `k`. For `k = 0` both sides
are `1`. Macdonald, I, (2.14), p. 24. -/
theorem hsymm_eq_sum_psumPart [DecidableEq σ] [CommRing R] [Algebra ℚ R] (k : ℕ) :
    hsymm σ R k = ∑ μ : _root_.Nat.Partition k,
      ((Nat.Partition.zFactor μ : ℚ))⁻¹ • psumPart σ R μ := by
  sorry

/-- The integer coefficient of Waring's formula: for `k ≥ 1` and an exponent vector
`r = (r₁, …, rₙ)` with `|r| = r₁ + ⋯ + rₙ`, it is
`(-1)^{k - |r|} k (|r| - 1)! / (r₁! ⋯ rₙ!)`. The division is exact whenever
`r₁ + 2r₂ + ⋯ + n rₙ = k` (`POLY.MvPolynomial.prod_factorial_dvd`). -/
def waringCoeff {n : ℕ} (k : ℕ) (r : Fin n →₀ ℕ) : ℤ :=
  (-1) ^ (k - r.degree) * ((k * (r.degree - 1).factorial / ∏ j, (r j).factorial : ℕ) : ℤ)

/-- The defining formula of `POLY.MvPolynomial.waringCoeff`. -/
theorem waringCoeff_def {n : ℕ} (k : ℕ) (r : Fin n →₀ ℕ) :
    waringCoeff k r =
      (-1) ^ (k - r.degree) * ((k * (r.degree - 1).factorial / ∏ j, (r j).factorial : ℕ) : ℤ) :=
  (rfl)

/-- **Integrality of Waring's coefficients**: if `k ≥ 1` and `r₁ + 2r₂ + ⋯ + n rₙ = k`, then
`r₁! ⋯ rₙ!` divides `k (|r| - 1)!`. -/
theorem prod_factorial_dvd {n k : ℕ} (hk : 1 ≤ k) {r : Fin n →₀ ℕ}
    (hr : Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k) :
    ∏ j, (r j).factorial ∣ k * (r.degree - 1).factorial := by
  sorry

/-- **Waring's formula**: over any commutative ring, for `k ≥ 1` the coefficient of
`e₁^{r₁} ⋯ eₙ^{rₙ}` in the expression of `p_k` through `e₁, …, eₙ` (TauCeti's Newton polynomial,
whose variable `j` stands for `e_{j+1}`) is `(-1)^{k - |r|} k (|r| - 1)! / (r₁! ⋯ rₙ!)` when
`r₁ + 2r₂ + ⋯ + n rₙ = k`, and `0` otherwise. With `TauCeti.aeval_esymm_newtonMvPolynomial`
this is `p_k = ∑ (-1)^{k - |r|} k (|r| - 1)! / (r₁! ⋯ rₙ!) e₁^{r₁} ⋯ eₙ^{rₙ}`. For `k = 0`
the formula fails, since `p₀ = n`. Derived from Macdonald, I, (2.10′), p. 23. -/
theorem coeff_newtonMvPolynomial [CommRing R] {n k : ℕ} (hk : 1 ≤ k) (r : Fin n →₀ ℕ) :
    (TauCeti.newtonMvPolynomial R n k).coeff r =
      if Finsupp.weight (fun j : Fin n ↦ (j : ℕ) + 1) r = k then (waringCoeff k r : R)
      else 0 := by
  sorry

end MvPolynomial

/-- **Power sums determine a tuple up to order**: over an integral domain `D` in which `n! ≠ 0`,
two `n`-tuples `a, b` with `∑ᵢ aᵢᵏ = ∑ᵢ bᵢᵏ` for `1 ≤ k ≤ n` are permutations of each other.
In characteristic `2` this fails for `(0, 0)` and `(1, 1)`. Bourbaki, IV, §6, no. 4, Corollary to
Proposition 3, p. A.IV.72. -/
theorem exists_perm_of_sum_pow_eq {D : Type*} [CommRing D] [IsDomain D] {n : ℕ}
    (hn : (n.factorial : D) ≠ 0) {a b : Fin n → D}
    (h : ∀ k ∈ Finset.Icc 1 n, ∑ i, a i ^ k = ∑ i, b i ^ k) :
    ∃ τ : Equiv.Perm (Fin n), b = a ∘ τ := by
  sorry

end POLY
