/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson

import POLY.Composition.Dickson

/-!
# Ritt's second theorem

Let `F` be a field, `m > n > 1` coprime integers and `G, A, H, B ∈ F[x]` with
`deg G = deg B = m`, `deg A = deg H = n` and `G' ≠ 0 ≠ H'`. **Ritt's second theorem** says that
`G ∘ A = H ∘ B` exactly when, up to linear polynomials `ℓ₁, ℓ₂, μ, ν`,
`G = ℓ₁ ∘ G₀ ∘ μ`, `A = μ⁻¹ ∘ A₀ ∘ ℓ₂`, `H = ℓ₁ ∘ H₀ ∘ ν`, `B = ν⁻¹ ∘ B₀ ∘ ℓ₂`, where either

* `G₀ = xʳ P(x)ⁿ`, `A₀ = xⁿ`, `H₀ = xⁿ`, `B₀ = xʳ P(xⁿ)` with `r = m - n deg P ≥ 0`, or
* `G₀ = D_m(x, aⁿ)`, `A₀ = D_n(x, a)`, `H₀ = D_n(x, aᵐ)`, `B₀ = D_m(x, a)` for some `a ∈ F`,

with `D_k(x, a)` the Dickson polynomials. The conditions `A = μ⁻¹ ∘ A₀ ∘ ℓ₂` and
`B = ν⁻¹ ∘ B₀ ∘ ℓ₂` are written `μ ∘ A = A₀ ∘ ℓ₂` and `ν ∘ B = B₀ ∘ ℓ₂`, which avoids inverses.

The hypothesis `G'H' ≠ 0` cannot be dropped. In characteristic `p ≥ 5`,
`x^p ∘ (x^{p-1} + x) = (x^{p-1} + x) ∘ x^p` with `m = p`, `n = p - 1`, but `x^{p-1} + x` is not of
the form `ℓ₁ ∘ xⁿ ∘ ν` or `ℓ₁ ∘ Dₙ(x, b) ∘ ν`. (The identity `x^p ∘ (xʳ + a) = (xʳ + a^p) ∘ x^p` in
characteristic `p`, which Schinzel's Example 1, p. 50, gives for this purpose, is itself of the
first form, with `P = 1`, `μ = x - a`, `ℓ₁ = x + a^p`.)

## Main definitions

* `POLY.Polynomial.IsRittSolution m n G A H B`: `(G, A, H, B)` has one of the two normal forms.

## Main results

* `POLY.Polynomial.IsRittSolution.comp_eq`: the normal forms solve `G ∘ A = H ∘ B`.
* `POLY.Polynomial.ritt_second`: Ritt's second theorem.
* `POLY.Polynomial.ritt_second_counterexample`: the hypothesis `G'H' ≠ 0` is needed.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 8, p. 24, with Lemma 1, pp. 24–25 (sufficiency), and Definition 2, p. 21.
  The present form is due to U. Zannier (1993).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F]

/-- `(G, A, H, B)` is in **Ritt normal form** for the degrees `m, n`: there are linear
polynomials `ℓ₁, ℓ₂, μ, ν` and `G₀, A₀, H₀, B₀` with `G = ℓ₁ ∘ G₀ ∘ μ`, `μ ∘ A = A₀ ∘ ℓ₂`,
`H = ℓ₁ ∘ H₀ ∘ ν`, `ν ∘ B = B₀ ∘ ℓ₂`, where either `G₀ = xʳ P(x)ⁿ`, `A₀ = xⁿ`, `H₀ = xⁿ`,
`B₀ = xʳ P(xⁿ)` with `r + n deg P = m`, or `G₀ = D_m(x, aⁿ)`, `A₀ = D_n(x, a)`,
`H₀ = D_n(x, aᵐ)`, `B₀ = D_m(x, a)` (Schinzel, Theorem 8, p. 24). -/
def IsRittSolution (m n : ℕ) (G A H B : F[X]) : Prop :=
  ∃ l₁ l₂ μ ν : F[X], l₁.natDegree = 1 ∧ l₂.natDegree = 1 ∧ μ.natDegree = 1 ∧
    ν.natDegree = 1 ∧ ∃ G₀ A₀ H₀ B₀ : F[X],
      G = l₁.comp (G₀.comp μ) ∧ μ.comp A = A₀.comp l₂ ∧ H = l₁.comp (H₀.comp ν) ∧
      ν.comp B = B₀.comp l₂ ∧
      ((∃ (P : F[X]) (r : ℕ), r + n * P.natDegree = m ∧ G₀ = X ^ r * P ^ n ∧ A₀ = X ^ n ∧
          H₀ = X ^ n ∧ B₀ = X ^ r * P.comp (X ^ n)) ∨
        ∃ a : F, G₀ = dickson 1 (a ^ n) m ∧ A₀ = dickson 1 a n ∧ H₀ = dickson 1 (a ^ m) n ∧
          B₀ = dickson 1 a m)

/-- The defining property of the Ritt normal form. -/
theorem isRittSolution_iff {m n : ℕ} {G A H B : F[X]} :
    IsRittSolution m n G A H B ↔
      ∃ l₁ l₂ μ ν : F[X], l₁.natDegree = 1 ∧ l₂.natDegree = 1 ∧ μ.natDegree = 1 ∧
        ν.natDegree = 1 ∧ ∃ G₀ A₀ H₀ B₀ : F[X],
          G = l₁.comp (G₀.comp μ) ∧ μ.comp A = A₀.comp l₂ ∧ H = l₁.comp (H₀.comp ν) ∧
          ν.comp B = B₀.comp l₂ ∧
          ((∃ (P : F[X]) (r : ℕ), r + n * P.natDegree = m ∧ G₀ = X ^ r * P ^ n ∧
              A₀ = X ^ n ∧ H₀ = X ^ n ∧ B₀ = X ^ r * P.comp (X ^ n)) ∨
            ∃ a : F, G₀ = dickson 1 (a ^ n) m ∧ A₀ = dickson 1 a n ∧
              H₀ = dickson 1 (a ^ m) n ∧ B₀ = dickson 1 a m) :=
  Iff.rfl

/-- **The normal forms are solutions.** If `(G, A, H, B)` is in Ritt normal form, then
`G ∘ A = H ∘ B`; this uses `xⁿ ∘ xʳ P(xⁿ) = xʳ P(x)ⁿ ∘ xⁿ` and the composition law of Dickson
polynomials (Schinzel, Lemma 1, pp. 24–25). No hypothesis on the degrees is needed. -/
theorem IsRittSolution.comp_eq {m n : ℕ} {G A H B : F[X]} (h : IsRittSolution m n G A H B) :
    G.comp A = H.comp B := by
  obtain ⟨l₁, l₂, μ, ν, -, -, -, -, G₀, A₀, H₀, B₀, rfl, hA, rfl, hB, h⟩ := h
  have key : G₀.comp A₀ = H₀.comp B₀ := by
    rcases h with ⟨P, r, -, rfl, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
    · simp only [mul_comp, pow_comp, X_comp]
      ring
    · rw [← dickson_one_mul, ← dickson_one_mul, mul_comm]
  calc (l₁.comp (G₀.comp μ)).comp A = l₁.comp (G₀.comp (A₀.comp l₂)) := by
        simp only [comp_assoc, hA]
    _ = l₁.comp (H₀.comp (B₀.comp l₂)) := by simp only [← comp_assoc, key]
    _ = (l₁.comp (H₀.comp ν)).comp B := by simp only [comp_assoc, hB]

/-- **Ritt's second theorem.** Let `m > n > 1` be coprime and `G, A, H, B ∈ F[x]` with
`deg G = deg B = m`, `deg A = deg H = n` and `G' ≠ 0 ≠ H'` (automatic in characteristic `0`).
Then `G ∘ A = H ∘ B` if and only if `(G, A, H, B)` is in Ritt normal form
(Schinzel, Theorem 8, p. 24). -/
theorem ritt_second {m n : ℕ} (hmn : n < m) (hn : 1 < n) (hcop : Nat.Coprime m n)
    {G A H B : F[X]} (hG : G.natDegree = m) (hB : B.natDegree = m) (hA : A.natDegree = n)
    (hH : H.natDegree = n) (hG' : derivative G ≠ 0) (hH' : derivative H ≠ 0) :
    G.comp A = H.comp B ↔ IsRittSolution m n G A H B := by
  sorry

/-- **The hypothesis `G'H' ≠ 0` cannot be dropped.** Let `p ≥ 5` be prime and `F` a field of
characteristic `p`. Then `x^p ∘ (x^{p-1} + x) = (x^{p-1} + x) ∘ x^p`, the degrees `m = p`,
`n = p - 1` are as in Ritt's second theorem, but `(x^p, x^{p-1} + x, x^{p-1} + x, x^p)` is not in
Ritt normal form; here `(x^p)' = 0`. -/
theorem ritt_second_counterexample {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) [CharP F p] :
    (X ^ p : F[X]).comp (X ^ (p - 1) + X) = (X ^ (p - 1) + X).comp (X ^ p) ∧
      derivative (X ^ p : F[X]) = 0 ∧
      ¬ IsRittSolution p (p - 1) (X ^ p : F[X]) (X ^ (p - 1) + X) (X ^ (p - 1) + X) (X ^ p) := by
  sorry

end Polynomial

end POLY
