/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Dickson

import Mathlib.Algebra.CharP.Lemmas
import POLY.Composition.Descent
import POLY.Composition.Dickson
import POLY.Composition.DicksonFactor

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
* `POLY.Polynomial.isRittSolution_of_map_of_X_pow`,
  `POLY.Polynomial.isRittSolution_of_map_of_dickson`: descent of the normal forms along field
  homomorphisms (Schinzel, Lemma 2).
* `POLY.Polynomial.ritt_second_counterexample`: the hypothesis `G'H' ≠ 0` is needed.

Necessity, and with it Ritt's second theorem itself, is in
`POLY.Composition.RittSecondNecessity`.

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

section Descent

variable {L : Type*} [Field L]

/-- A power of a linear polynomial: `xⁿ ∘ (c (x + β)) = cⁿ (x + β)ⁿ`. -/
private theorem X_pow_comp_C_mul_X_comp (c β : L) (n : ℕ) :
    (X ^ n).comp ((C c * X).comp (X + C β)) = C (c ^ n) * (X + C β) ^ n := by
  rw [X_pow_comp, mul_comp, C_comp, X_comp, mul_pow, C_pow]

/-- **Descent of the first normal form** (Schinzel, Lemma 2, pp. 25–26). Let `φ : F → L` be a
homomorphism of fields and `G, A, H, B ∈ F[x]` with `G ∘ A = H ∘ B`, `deg B = m ≥ 1`, `n ≥ 2`
and `H' ≠ 0`. If over `L` there are linear `l₁, l₂, μ, ν` and `P` with `μ ∘ A = xⁿ ∘ l₂`,
`H = l₁ ∘ xⁿ ∘ ν` and `ν ∘ B = xʳ P(xⁿ) ∘ l₂`, then `(G, A, H, B)` is in Ritt normal form over
`F`. -/
theorem isRittSolution_of_map_of_X_pow (φ : F →+* L) {m n r : ℕ} (hm : 0 < m) (hn : 1 < n)
    {G A H B : F[X]} (hB : B.natDegree = m) (hH' : derivative H ≠ 0)
    (hcomp : G.comp A = H.comp B) {l₁ l₂ μ ν P : L[X]} (hl₁ : l₁.natDegree = 1)
    (hl₂ : l₂.natDegree = 1) (hμ : μ.natDegree = 1) (hν : ν.natDegree = 1)
    (hA : μ.comp (A.map φ) = (X ^ n).comp l₂) (hH : H.map φ = l₁.comp ((X ^ n).comp ν))
    (hBφ : ν.comp (B.map φ) = (X ^ r * P.comp (X ^ n)).comp l₂) :
    IsRittSolution m n G A H B := by
  -- `n ≠ 0` in `F`, since `H' ≠ 0`
  have hnF : (n : F) ≠ 0 := by
    intro h0
    have hnL : (n : L) = 0 := by rw [← map_natCast φ, h0, map_zero]
    refine hH' (map_injective φ φ.injective ?_)
    rw [Polynomial.map_zero, ← derivative_map, hH]
    simp [derivative_comp, derivative_pow, hnL]
  -- linear data over `L`
  obtain ⟨hc₂, -⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₂
  obtain ⟨hc₄, -⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hν
  set c₂ := l₂.coeff 1
  set β := l₂.coeff 0 / c₂
  set c₄ := ν.coeff 1
  set δ := ν.coeff 0 / c₄
  have hl₂' : l₂ = (C c₂ * X).comp (X + C β) := eq_C_mul_X_comp_X_add_C hl₂
  have hν' : ν = (C c₄ * X).comp (X + C δ) := eq_C_mul_X_comp_X_add_C hν
  have hlin : ∀ c : L, c ≠ 0 → ∀ p : L[X], p.natDegree = 1 → (p.comp (C c * X)).natDegree = 1 :=
    fun c hc p hp ↦ by rw [natDegree_comp, hp, natDegree_C_mul_X c hc]
  -- descent of `A`
  obtain ⟨μi, hμi, -, hμiμ⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ
  have hAφ : A.map φ = (μi.comp (C (c₂ ^ n) * X)).comp ((X + C β) ^ n) := by
    calc A.map φ = (μi.comp μ).comp (A.map φ) := by rw [hμiμ, X_comp]
      _ = μi.comp ((X ^ n).comp l₂) := by rw [comp_assoc, hA]
      _ = _ := by rw [hl₂', X_pow_comp_C_mul_X_comp, comp_assoc, mul_comp, C_comp, X_comp]
  have hΛA := hlin _ (pow_ne_zero n hc₂) μi hμi
  obtain ⟨β', hβ'⟩ := exists_eq_of_map_eq_comp_X_add_C_pow φ hn hnF hΛA hAφ
  have hRA : ((X + C β') ^ n : F[X]).map φ = (X + C β) ^ n := by
    rw [Polynomial.map_pow, Polynomial.map_add, map_X, map_C, hβ']
  obtain ⟨κA, hκA, -, hAκ⟩ := exists_linear_of_map_eq_comp φ
    (by rw [natDegree_pow, natDegree_X_add_C]; omega) hΛA (hRA ▸ hAφ)
  obtain ⟨μ', hμ', hκμ', hμ'κ⟩ := exists_comp_eq_X_of_natDegree_eq_one hκA
  have hA' : μ'.comp A = (X ^ n).comp (X + C β') := by
    rw [hAκ, ← comp_assoc, hμ'κ, X_comp, X_pow_comp]
  -- descent of `H`
  have hHφ : H.map φ = (l₁.comp (C (c₄ ^ n) * X)).comp ((X + C δ) ^ n) := by
    rw [hH, hν', X_pow_comp_C_mul_X_comp, comp_assoc, mul_comp, C_comp, X_comp]
  have hΛH := hlin _ (pow_ne_zero n hc₄) l₁ hl₁
  obtain ⟨δ', hδ'⟩ := exists_eq_of_map_eq_comp_X_add_C_pow φ hn hnF hΛH hHφ
  have hRH : ((X + C δ') ^ n : F[X]).map φ = (X + C δ) ^ n := by
    rw [Polynomial.map_pow, Polynomial.map_add, map_X, map_C, hδ']
  obtain ⟨ℓ₁, hℓ₁, -, hHℓ⟩ := exists_linear_of_map_eq_comp φ
    (by rw [natDegree_pow, natDegree_X_add_C]; omega) hΛH (hRH ▸ hHφ)
  -- descent of `B`
  set Bt := ((X + C δ').comp B).comp (X - C β')
  have hδν : (X + C δ : L[X]) = (C c₄⁻¹ * X).comp ν := by
    rw [hν', ← comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc₄,
      C_1, one_mul, X_comp]
  have hBtφ : Bt.map φ =
      X ^ r * expand L n (C (c₄⁻¹ * c₂ ^ r) * P.comp (C (c₂ ^ n) * X)) := by
    calc Bt.map φ = ((X + C δ).comp (B.map φ)).comp (X - C β) := by
          simp only [Bt, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_sub, map_X,
            map_C, hδ', hβ']
      _ = ((C c₄⁻¹ * X).comp ((X ^ r * P.comp (X ^ n)).comp
            ((C c₂ * X).comp ((X + C β).comp (X - C β))))) := by
          rw [hδν, comp_assoc (C c₄⁻¹ * X) ν (B.map φ), hBφ, hl₂']
          simp only [comp_assoc]
      _ = _ := by
          rw [add_comp, X_comp, C_comp, sub_add_cancel, comp_X, expand_eq_comp_X_pow]
          simp only [mul_comp, pow_comp, X_comp, C_comp, comp_assoc, mul_pow, C_pow, map_mul]
          ring
  obtain ⟨S, -, hS⟩ := exists_X_pow_mul_expand_of_map_eq φ (by omega : n ≠ 0) hBtφ
  have hB' : (X + C δ').comp B = (X ^ r * S.comp (X ^ n)).comp (X + C β') := by
    rw [← expand_eq_comp_X_pow, ← hS, comp_assoc, sub_comp, X_comp, C_comp,
      add_sub_cancel_right, comp_X]
  -- descent of `G`
  obtain ⟨ℓi, -, hℓℓi, hℓiℓ⟩ := exists_comp_eq_X_of_natDegree_eq_one hℓ₁
  have hGt : (ℓi.comp (G.comp κA)).comp (X ^ n) = (X ^ r * S ^ n).comp (X ^ n) := by
    refine comp_right_cancel (h := X + C β') ?_ (by rw [natDegree_X_add_C]; omega)
    calc ((ℓi.comp (G.comp κA)).comp (X ^ n)).comp (X + C β')
        = ℓi.comp (H.comp B) := by
          rw [← hcomp, hAκ]
          simp only [comp_assoc, X_pow_comp]
      _ = (X ^ n).comp ((X + C δ').comp B) := by
          rw [hHℓ, ← comp_assoc, ← comp_assoc, hℓiℓ, X_comp, X_pow_comp, pow_comp]
      _ = _ := by
          rw [hB']
          simp only [comp_assoc, mul_comp, pow_comp, X_comp]
          ring
  have hGt' := comp_right_cancel hGt (by rw [natDegree_X_pow]; omega)
  -- the degree condition
  have hBt : Bt.natDegree = m := by
    simp only [Bt, natDegree_comp, natDegree_X_add_C, natDegree_X_sub_C, hB, one_mul, mul_one]
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at hS
    rw [hS, natDegree_zero] at hBt
    omega
  have hdeg : r + n * S.natDegree = m := by
    rw [← hBt, hS, natDegree_mul (pow_ne_zero r X_ne_zero)
      ((expand_ne_zero (by omega)).2 hS0), natDegree_X_pow, natDegree_expand, mul_comm]
  rw [isRittSolution_iff]
  refine ⟨ℓ₁, X + C β', μ', X + C δ', hℓ₁, natDegree_X_add_C β', hμ', natDegree_X_add_C δ',
    X ^ r * S ^ n, X ^ n, X ^ n, X ^ r * S.comp (X ^ n), ?_, hA', ?_, hB',
    Or.inl ⟨S, r, hdeg, rfl, rfl, rfl, rfl⟩⟩
  · rw [← hGt', ← comp_assoc, ← comp_assoc ℓ₁ ℓi, hℓℓi, X_comp, comp_assoc, hκμ', comp_X]
  · rw [hHℓ, X_pow_comp]

/-- **Descent of the second normal form** (Schinzel, Lemma 2, pp. 26–27). Let `φ : F → L` be a
homomorphism of fields and `G, A, H, B ∈ F[x]` with `G ∘ A = H ∘ B`, `m ≥ 3`, `n ≥ 1` and
`G' ≠ 0`. If over `L` there are linear `l₁, l₂, μ, ν` and `a ∈ L` with
`G = l₁ ∘ D_m(x, aⁿ) ∘ μ`, `μ ∘ A = Dₙ(x, a) ∘ l₂` and `ν ∘ B = D_m(x, a) ∘ l₂`, then
`(G, A, H, B)` is in Ritt normal form over `F`. -/
theorem isRittSolution_of_map_of_dickson (φ : F →+* L) {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {G A H B : F[X]} (hG' : derivative G ≠ 0) (hcomp : G.comp A = H.comp B)
    {l₁ l₂ μ ν : L[X]} {a : L} (hl₁ : l₁.natDegree = 1) (hl₂ : l₂.natDegree = 1)
    (hμ : μ.natDegree = 1) (hν : ν.natDegree = 1)
    (hGφ : G.map φ = l₁.comp ((dickson 1 (a ^ n) m).comp μ))
    (hAφ : μ.comp (A.map φ) = (dickson 1 a n).comp l₂)
    (hBφ : ν.comp (B.map φ) = (dickson 1 a m).comp l₂) :
    IsRittSolution m n G A H B := by
  -- `m ≠ 0` in `F`, since `G' ≠ 0`
  have hmF : (m : F) ≠ 0 := by
    intro h0
    have hmL : (m : L) = 0 := by rw [← map_natCast φ, h0, map_zero]
    refine hG' (map_injective φ φ.injective ?_)
    rw [Polynomial.map_zero, ← derivative_map, hGφ]
    simp [derivative_comp, derivative_dickson_one_eq_zero _ hmL]
  -- linear data over `L`
  obtain ⟨hc₂, -⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₂
  set c₂ := l₂.coeff 1
  set β := l₂.coeff 0 / c₂
  have hl₂' : l₂ = (C c₂ * X).comp (X + C β) := eq_C_mul_X_comp_X_add_C hl₂
  set a₁ := a / c₂ ^ 2
  have ha : c₂ ^ 2 * a₁ = a := mul_div_cancel₀ _ (pow_ne_zero 2 hc₂)
  have hscale : ∀ k, (dickson 1 a k).comp l₂ = C (c₂ ^ k) * (dickson 1 a₁ k).comp (X + C β) := by
    intro k
    rw [hl₂', ← comp_assoc, ← ha, dickson_one_comp_C_mul_X, mul_comp, C_comp]
  -- descent of `B`
  obtain ⟨νi, hνi, -, hνiν⟩ := exists_comp_eq_X_of_natDegree_eq_one hν
  obtain ⟨hp, hνi'⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hνi
  set p₁ := νi.coeff 1
  set p₀ := νi.coeff 0
  have hBφ' : B.map φ =
      C (p₁ * c₂ ^ m) * (dickson 1 a₁ m).comp (X + C β) + C p₀ := by
    calc B.map φ = (νi.comp ν).comp (B.map φ) := by rw [hνiν, X_comp]
      _ = _ := by
          rw [comp_assoc, hBφ, hscale, hνi']
          simp only [add_comp, mul_comp, C_comp, X_comp, map_mul]
          ring
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 3 := ⟨m - 3, by omega⟩
  obtain ⟨α', a', b', c', hα', -, ha', hb', -, hB⟩ :=
    exists_dickson_of_map_eq φ hmF (mul_ne_zero hp (pow_ne_zero _ hc₂)) hBφ'
  set κB : F[X] := C α' * X + C c'
  have hκB : κB.natDegree = 1 := natDegree_linear hα'
  have hBκ : B = κB.comp ((dickson 1 a' (q + 3)).comp (X + C b')) := by
    rw [hB, add_comp, mul_comp, C_comp, X_comp, C_comp]
  obtain ⟨ν', hν', hκν', hν'κ⟩ := exists_comp_eq_X_of_natDegree_eq_one hκB
  have hB' : ν'.comp B = (dickson 1 a' (q + 3)).comp (X + C b') := by
    rw [hBκ, ← comp_assoc, hν'κ, X_comp]
  -- descent of `A`
  obtain ⟨μi, hμi, hμμi, hμiμ⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ
  have hRA : ((dickson 1 a' n).comp (X + C b')).map φ = (dickson 1 a₁ n).comp (X + C β) := by
    rw [Polynomial.map_comp, map_dickson, Polynomial.map_add, map_X, map_C, ha', hb']
  have hAφ' : A.map φ = (μi.comp (C (c₂ ^ n) * X)).comp
      (((dickson 1 a' n).comp (X + C b')).map φ) := by
    calc A.map φ = (μi.comp μ).comp (A.map φ) := by rw [hμiμ, X_comp]
      _ = _ := by rw [comp_assoc, hAφ, hscale, hRA, comp_assoc, mul_comp, C_comp, X_comp]
  have hΛA : (μi.comp (C (c₂ ^ n) * X)).natDegree = 1 := by
    rw [natDegree_comp, hμi, natDegree_C_mul_X _ (pow_ne_zero n hc₂)]
  have hRAdeg : 0 < ((dickson 1 a' n).comp (X + C b')).natDegree := by
    rw [natDegree_comp, (isMonicOfDegree_dickson_one a' (by omega)).natDegree_eq,
      natDegree_X_add_C]
    omega
  obtain ⟨κA, hκA, hκAφ, hAκ⟩ := exists_linear_of_map_eq_comp φ hRAdeg hΛA hAφ'
  obtain ⟨μ', hμ', hκμ', hμ'κ⟩ := exists_comp_eq_X_of_natDegree_eq_one hκA
  have hA' : μ'.comp A = (dickson 1 a' n).comp (X + C b') := by
    rw [hAκ, ← comp_assoc, hμ'κ, X_comp]
  -- descent of `G`
  have hGt : (G.comp κA).map φ = (l₁.comp (C ((c₂ ^ n) ^ (q + 3)) * X)).comp
      ((dickson 1 (a' ^ n) (q + 3)).map φ) := by
    rw [Polynomial.map_comp, hGφ, hκAφ, map_dickson, map_pow φ a' n, ha', comp_assoc, comp_assoc,
      ← comp_assoc μ μi, hμμi, X_comp, ← ha, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul,
      dickson_one_comp_C_mul_X, comp_assoc, mul_comp, C_comp, X_comp]
  have hΛG : (l₁.comp (C ((c₂ ^ n) ^ (q + 3)) * X)).natDegree = 1 := by
    rw [natDegree_comp, hl₁, natDegree_C_mul_X _ (pow_ne_zero _ (pow_ne_zero n hc₂))]
  obtain ⟨ℓ₁, hℓ₁, -, hGℓ⟩ := exists_linear_of_map_eq_comp φ
    (by rw [(isMonicOfDegree_dickson_one _ (by omega)).natDegree_eq]; omega) hΛG hGt
  have hG : G = ℓ₁.comp ((dickson 1 (a' ^ n) (q + 3)).comp μ') := by
    rw [← comp_assoc, ← hGℓ, comp_assoc, hκμ', comp_X]
  -- descent of `H`
  have hHt : H.comp κB = ℓ₁.comp (dickson 1 (a' ^ (q + 3)) n) := by
    refine comp_right_cancel (h := (dickson 1 a' (q + 3)).comp (X + C b')) ?_ ?_
    · rw [comp_assoc, ← hBκ, ← hcomp, hG, comp_assoc, comp_assoc, comp_assoc, hA',
        ← comp_assoc (dickson 1 (a' ^ n) (q + 3)), ← dickson_one_mul,
        ← comp_assoc (dickson 1 (a' ^ (q + 3)) n), ← dickson_one_mul, mul_comm]
    · rw [natDegree_comp, (isMonicOfDegree_dickson_one a' (by omega)).natDegree_eq,
        natDegree_X_add_C]
      omega
  have hH : H = ℓ₁.comp ((dickson 1 (a' ^ (q + 3)) n).comp ν') := by
    rw [← comp_assoc, ← hHt, comp_assoc, hκν', comp_X]
  rw [isRittSolution_iff]
  exact ⟨ℓ₁, X + C b', μ', ν', hℓ₁, natDegree_X_add_C b', hμ', hν',
    dickson 1 (a' ^ n) (q + 3), dickson 1 a' n, dickson 1 (a' ^ (q + 3)) n, dickson 1 a' (q + 3),
    hG, hA', hH, hB', Or.inr ⟨a', rfl, rfl, rfl, rfl⟩⟩

end Descent

/-- For even `n ≥ 4` with `n ≠ 0` in `F`, `μ ∘ (xⁿ + x)` is never `Dₙ(x, a) ∘ ℓ` for linear `μ, ℓ`:
the coefficient of `x^{n-1}` forces `ℓ = βx`, and then the coefficient of `x` vanishes on the right
by parity but not on the left. -/
theorem comp_X_pow_add_X_ne_dickson_comp {n : ℕ} (hn : 4 ≤ n) (he : Even n) (hn0 : (n : F) ≠ 0)
    (a : F) {μ l : F[X]} (hμ : μ.natDegree = 1) (hl : l.natDegree = 1) :
    μ.comp (X ^ n + X) ≠ (dickson 1 a n).comp l := by
  intro h
  obtain ⟨hα, hμ'⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hμ
  obtain ⟨hβ, hl'⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl
  set α := μ.coeff 1
  set β := l.coeff 1
  set γ := l.coeff 0
  have hl'' : l = C β * (X + C (γ / β)) := by
    rw [hl', mul_add, ← C_mul, mul_div_cancel₀ _ hβ]
  have hR := natDegree_dickson_one_sub_X_pow_le a (n := n) (by omega)
  set R := dickson 1 a n - X ^ n with hRdef
  have hD : dickson 1 a n = X ^ n + R := by rw [hRdef]; ring
  have hRl : (R.comp l).natDegree ≤ n - 2 := by
    rw [natDegree_comp, hl, mul_one]; exact hR
  have hLeq : μ.comp (X ^ n + X) = C α * (X ^ n + X) + C (μ.coeff 0) := by
    conv_lhs => rw [hμ']
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp]
  have hL1 : (μ.comp (X ^ n + X)).coeff (n - 1) = 0 := by
    rw [hLeq]
    simp [coeff_X, coeff_C, coeff_X_pow, show n - 1 ≠ n by omega, show 1 ≠ n - 1 by omega,
      show n - 1 ≠ 0 by omega]
  have hL2 : (μ.comp (X ^ n + X)).coeff 1 = α := by
    rw [hLeq]
    simp [coeff_X, coeff_X_pow, show 1 ≠ n by omega]
  have hRHS : (dickson 1 a n).comp l = C (β ^ n) * (X + C (γ / β)) ^ n + R.comp l := by
    rw [hD, add_comp, X_pow_comp, hl'', mul_pow, C_pow]
  have e := congrArg (fun p ↦ p.coeff (n - 1)) h
  rw [hL1, hRHS, coeff_add, coeff_C_mul, coeff_X_add_C_pow,
    coeff_eq_zero_of_natDegree_lt (by omega : (R.comp l).natDegree < n - 1), add_zero,
    show n - (n - 1) = 1 by omega, pow_one, Nat.choose_symm_of_eq_add (show n = n - 1 + 1 by omega),
    Nat.choose_one_right] at e
  have hγ : γ = 0 := by
    have : β ^ n * (γ / β * n) = 0 := e.symm
    simpa [hβ, hn0] using this
  have e1 : (μ.comp (X ^ n + X)).coeff 1 = ((dickson 1 a n).comp l).coeff 1 := by rw [h]
  rw [hL2, hl'', hγ, zero_div, C_0, add_zero, comp_C_mul_X_coeff,
    coeff_dickson_one_eq_zero_of_odd a (by rw [Nat.odd_add_one]; exact Nat.not_odd_iff_even.mpr he),
    zero_mul] at e1
  exact hα e1

/-- **The hypothesis `G'H' ≠ 0` cannot be dropped.** Let `F` be a field of characteristic `p ≥ 5`
(so that `p` is prime). Then `x^p ∘ (x^{p-1} + x) = (x^{p-1} + x) ∘ x^p`, the degrees `m = p`,
`n = p - 1` are as in Ritt's second theorem, but `(x^p, x^{p-1} + x, x^{p-1} + x, x^p)` is not in
Ritt normal form; here `(x^p)' = 0`. -/
theorem ritt_second_counterexample {p : ℕ} (h5 : 5 ≤ p) [CharP F p] :
    (X ^ p : F[X]).comp (X ^ (p - 1) + X) = (X ^ (p - 1) + X).comp (X ^ p) ∧
      derivative (X ^ p : F[X]) = 0 ∧
      ¬ IsRittSolution p (p - 1) (X ^ p : F[X]) (X ^ (p - 1) + X) (X ^ (p - 1) + X) (X ^ p) := by
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right (by omega)
  have := Fact.mk hp
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  refine ⟨?_, ?_, ?_⟩
  · rw [X_pow_comp, add_comp, pow_comp, X_comp, add_pow_char, ← pow_mul, ← pow_mul, mul_comm]
  · rw [derivative_X_pow, hpF, C_0, zero_mul]
  · rw [isRittSolution_iff]
    rintro ⟨l₁, l₂, μ, ν, -, hl₂, hμ, -, G₀, A₀, H₀, B₀, -, hA, -, -, hcase⟩
    have hn0 : p - 1 ≠ 0 := by omega
    obtain ⟨a, ha⟩ : ∃ a : F, A₀ = dickson 1 a (p - 1) := by
      rcases hcase with ⟨P, r, -, -, hA₀, -, -⟩ | ⟨a, -, hA₀, -, -⟩
      · exact ⟨0, by rw [hA₀, dickson_one_zero hn0]⟩
      · exact ⟨a, hA₀⟩
    rw [ha] at hA
    have he : Even (p - 1) := hp.even_sub_one (by omega)
    have hcast : ((p - 1 : ℕ) : F) ≠ 0 := by
      rw [Nat.cast_sub hp.one_le, hpF, Nat.cast_one, zero_sub, neg_ne_zero]
      exact one_ne_zero
    exact comp_X_pow_add_X_ne_dickson_comp (by omega) he hcast a hμ hl₂ hA

end Polynomial

end POLY
