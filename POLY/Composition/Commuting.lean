/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Commuting polynomials

Two polynomials **commute** if `f ∘ g = g ∘ f`. For a linear polynomial `λ` the pair
`(λ⁻¹ ∘ f ∘ λ, λ⁻¹ ∘ g ∘ λ)` is **conjugate** to `(f, g)`; we write this as
`λ ∘ f₀ = f ∘ λ`, which avoids the inverse. This file states the classification of commuting
complex polynomials:

* the polynomials of degree `k` commuting with `xⁿ` (`n ≥ 2`) are the `ε xᵏ` with
  `εⁿ⁻¹ = 1`, and those commuting with the Chebyshev polynomial `Tₙ` are `Tₖ` if `n` is even
  and `±Tₖ` if `n` is odd;
* a sequence `(pⱼ)_{j ≥ 1}` of pairwise commuting polynomials with `deg pⱼ = j` is conjugate to
  `(xʲ)` or to `(Tⱼ)`;
* (**Ritt**) commuting polynomials of degrees `m, n ≥ 2` are conjugate to `(xᵐ, ε xⁿ)` with
  `εᵐ⁻¹ = 1`, to `(σ Tₘ, τ Tₙ)` with `σ, τ = ±1` and `σⁿ⁻¹ = τᵐ⁻¹`, or to
  `(ε₁ R^{∘k}, ε₂ R^{∘l})` with `R = x P(x^q)` and `ε₁^q = ε₂^q = 1`; conversely all such pairs
  commute.

The Chebyshev polynomials are Mathlib's `Polynomial.Chebyshev.T ℂ n`, indexed by integers.

## Main definitions

* `POLY.Polynomial.IsConjugate`: `(f, g)` is conjugate to `(f₀, g₀)` by a linear polynomial.

## Main results

* `POLY.Polynomial.comp_X_pow_eq_iff`, `POLY.Polynomial.comp_chebyshev_T_eq_iff`: polynomials
  commuting with `xⁿ` and with `Tₙ`.
* `POLY.Polynomial.exists_chain_eq`: chains of commuting polynomials.
* `POLY.Polynomial.ritt_commuting`: Ritt's classification.
* `POLY.Polynomial.commute_of_ritt_normalForm`: the converse.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley (1990), Theorem 4.1 (Bertram), p. 193,
  Theorem 4.2, p. 194, and Theorem 4.4, pp. 195–196.
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 3.4.4, p. 103.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- `(f, g)` is **conjugate** to `(f₀, g₀)` by a linear polynomial `λ`: `λ ∘ f = f₀ ∘ λ` and
`λ ∘ g = g₀ ∘ λ`, that is, `f = λ⁻¹ ∘ f₀ ∘ λ` and `g = λ⁻¹ ∘ g₀ ∘ λ`. -/
def IsConjugate (f g f₀ g₀ : ℂ[X]) : Prop :=
  ∃ l : ℂ[X], l.natDegree = 1 ∧ l.comp f = f₀.comp l ∧ l.comp g = g₀.comp l

/-- The defining property of conjugate pairs. -/
theorem isConjugate_iff {f g f₀ g₀ : ℂ[X]} :
    IsConjugate f g f₀ g₀ ↔
      ∃ l : ℂ[X], l.natDegree = 1 ∧ l.comp f = f₀.comp l ∧ l.comp g = g₀.comp l :=
  Iff.rfl

/-- A pair is conjugate to itself, by `λ = X`. -/
theorem isConjugate_refl (f g : ℂ[X]) : IsConjugate f g f g :=
  ⟨X, natDegree_X, by simp, by simp⟩

/-- **Polynomials commuting with `xⁿ`.** For `n ≥ 2`, a complex polynomial `g` of degree
`k ≥ 1` commutes with `xⁿ` exactly when `g = ε xᵏ` with `εⁿ⁻¹ = 1` (Rivlin, Theorem 4.1,
p. 193, stated there for real polynomials). -/
theorem comp_X_pow_eq_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {g : ℂ[X]}
    (hg : g.natDegree = k) :
    g.comp (X ^ n) = (X ^ n).comp g ↔ ∃ ε : ℂ, ε ^ (n - 1) = 1 ∧ g = C ε * X ^ k := by
  sorry

/-- **Polynomials commuting with `Tₙ`.** For `n ≥ 2`, a complex polynomial `g` of degree
`k ≥ 1` commutes with the Chebyshev polynomial `Tₙ` exactly when `g = Tₖ`, or `n` is odd and
`g = -Tₖ` (Rivlin, Theorem 4.2, p. 194, stated there for real polynomials). -/
theorem comp_chebyshev_T_eq_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {g : ℂ[X]}
    (hg : g.natDegree = k) :
    g.comp (Chebyshev.T ℂ n) = (Chebyshev.T ℂ n).comp g ↔
      g = Chebyshev.T ℂ k ∨ (Odd n ∧ g = -Chebyshev.T ℂ k) := by
  sorry

/-- **Chains of commuting polynomials.** If `(pⱼ)_{j ≥ 1}` are pairwise commuting complex
polynomials with `deg pⱼ = j`, then for some linear `λ` either `λ ∘ pⱼ = xʲ ∘ λ` for all
`j ≥ 1` or `λ ∘ pⱼ = Tⱼ ∘ λ` for all `j ≥ 1` (Rivlin, Theorem 4.4, pp. 195–196). The value
`p 0` plays no role. -/
theorem exists_chain_eq {p : ℕ → ℂ[X]} (hdeg : ∀ j, 1 ≤ j → (p j).natDegree = j)
    (hcomm : ∀ i j, 1 ≤ i → 1 ≤ j → (p i).comp (p j) = (p j).comp (p i)) :
    ∃ l : ℂ[X], l.natDegree = 1 ∧
      ((∀ j, 1 ≤ j → l.comp (p j) = (X ^ j).comp l) ∨
        ∀ j, 1 ≤ j → l.comp (p j) = (Chebyshev.T ℂ j).comp l) := by
  sorry

/-- **Ritt's theorem on commuting polynomials.** If complex polynomials `f, g` of degrees
`m ≥ 2` and `n ≥ 2` commute, then `(f, g)` is conjugate to `(xᵐ, ε xⁿ)` with `εᵐ⁻¹ = 1`, to
`(σ Tₘ, τ Tₙ)` with `σ, τ ∈ {1, -1}` and `σⁿ⁻¹ = τᵐ⁻¹`, or to `(ε₁ R^{∘k}, ε₂ R^{∘l})` where
`R = x P(x^q)` for a polynomial `P` and `q ≥ 1`, and `ε₁^q = ε₂^q = 1`
(Prasolov, Theorem 3.4.4, p. 103). -/
theorem ritt_commuting {f g : ℂ[X]} (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree)
    (hfg : f.comp g = g.comp f) :
    (∃ ε : ℂ, ε ^ (f.natDegree - 1) = 1 ∧
        IsConjugate f g (X ^ f.natDegree) (C ε * X ^ g.natDegree)) ∨
      (∃ σ τ : ℂ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
        σ ^ (g.natDegree - 1) = τ ^ (f.natDegree - 1) ∧
        IsConjugate f g (C σ * Chebyshev.T ℂ f.natDegree) (C τ * Chebyshev.T ℂ g.natDegree)) ∨
      ∃ (P : ℂ[X]) (q k l : ℕ) (ε₁ ε₂ : ℂ), 1 ≤ q ∧ ε₁ ^ q = 1 ∧ ε₂ ^ q = 1 ∧
        IsConjugate f g (C ε₁ * (fun h : ℂ[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X)
          (C ε₂ * (fun h : ℂ[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X) := by
  sorry

/-- **The normal forms commute.** The pairs `(xᵐ, ε xⁿ)` with `εᵐ⁻¹ = 1`, `(σ Tₘ, τ Tₙ)` with
`σ, τ ∈ {1, -1}` and `σⁿ⁻¹ = τᵐ⁻¹`, and `(ε₁ R^{∘k}, ε₂ R^{∘l})` with `R = x P(x^q)`, `q ≥ 1` and
`ε₁^q = ε₂^q = 1`, all commute, for `m, n ≥ 1` (Prasolov, Theorem 3.4.4, p. 103). -/
theorem commute_of_ritt_normalForm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ ε : ℂ, ε ^ (m - 1) = 1 →
        (X ^ m : ℂ[X]).comp (C ε * X ^ n) = (C ε * X ^ n).comp (X ^ m)) ∧
      (∀ σ τ : ℂ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → σ ^ (n - 1) = τ ^ (m - 1) →
        (C σ * Chebyshev.T ℂ m).comp (C τ * Chebyshev.T ℂ n) =
          (C τ * Chebyshev.T ℂ n).comp (C σ * Chebyshev.T ℂ m)) ∧
      ∀ (P : ℂ[X]) (q k l : ℕ) (ε₁ ε₂ : ℂ), 1 ≤ q → ε₁ ^ q = 1 → ε₂ ^ q = 1 →
        (C ε₁ * (fun h : ℂ[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X).comp
            (C ε₂ * (fun h : ℂ[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X) =
          (C ε₂ * (fun h : ℂ[X] ↦ h.comp (X * P.comp (X ^ q)))^[l] X).comp
            (C ε₁ * (fun h : ℂ[X] ↦ h.comp (X * P.comp (X ^ q)))^[k] X) := by
  sorry

end Polynomial

end POLY
