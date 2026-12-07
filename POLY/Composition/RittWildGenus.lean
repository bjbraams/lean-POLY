/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildSingle
public import POLY.Composition.RittWildGenusOne
public import POLY.Composition.RittWildExceptional

/-!
# Ritt's second theorem: the genus count without power fibres

Let `L` be algebraically closed of arbitrary characteristic `π`, and `G ∘ A = H ∘ B` with
`deg G = deg B = m > 1`, `deg A = deg H = n > 1` coprime and `G' ≠ 0 ≠ H'`, so that the curve
`G(y) = H(x)` has genus `0`. Suppose that no `G - c` and no `H - c` is a constant times a `q`-th
power for a prime `q`. Schinzel's Lemma 11 compares the Riemann–Hurwitz formula for the
function `x` on this curve with the local contributions of the points over each `(x₀, y₀)`, and
finds that either `G` and `H` are Dickson polynomials `D_m(x, 1)`, `D_n(x, 1)` up to linear maps
(with the same outer linear map), or `G = (y - η) Q^r + λ`, `H = (x - ξ) P^r + λ` with `π ∣ r`
and `P`, `Q` separable. Lemmas 12–19 show that the second shape is again a Dickson shape: by
Lemma 12 (`POLY.Polynomial.RittEquation.eq_two_of_eq_mul_pow`, the one admitted step) `r = 2`
and `π = 2`, and `(y - η)³ Q'(y)² = (x - ξ)³ P'(x)² = λ` at all roots of `Q` and `P`
(`POLY.Polynomial.RittEquation.exists_forall_cube_mul_sq_eq`); by Lemma 18
(`POLY.Polynomial.X_sub_C_mul_sq_eq_dickson`) both `(y - η) Q²` and `(x - ξ) P²` are `λ` times
Dickson polynomials of odd degree after a linear change of variable.

## Main results

* `POLY.Polynomial.eq_dickson_or_eq_mul_pow_of_forall_ne_pow`: Schinzel's Lemma 11.
* `POLY.Polynomial.eq_dickson_of_eq_mul_pow`: Schinzel's Lemmas 12–19.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemmas 7–19, pp. 30–45.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- **Schinzel, Lemma 11** (pp. 35–39). Let `L` be algebraically closed, `G ∘ A = H ∘ B` with
`deg G = deg B = m > 1`, `deg A = deg H = n > 1` coprime and `G' ≠ 0 ≠ H'`. If no `G - c` and no
`H - c` is a constant times a `q`-th power for a prime `q`, then either
`G = ℓ₁ ∘ D_m(x, 1) ∘ μ₁` and `H = ℓ₁ ∘ D_n(x, 1) ∘ μ₂` for linear `ℓ₁, μ₁, μ₂`, or
`G = (x - η) Q^r + c` and `H = (x - ξ) P^r + c` with `r > 1` divisible by the characteristic,
`Q(η) ≠ 0 ≠ P(ξ)` and `P`, `Q` separable. -/
theorem eq_dickson_or_eq_mul_pow_of_forall_ne_pow [IsAlgClosed L] {m n : ℕ} (hm : 1 < m)
    (hn : 1 < n) (hcop : Nat.Coprime m n) {G A H B : L[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hG' : derivative G ≠ 0) (hH' : derivative H ≠ 0) (hcomp : G.comp A = H.comp B)
    (hGp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → G - C c ≠ C κ * W ^ q)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) :
    (∃ l₁ μ₁ μ₂ : L[X], l₁.natDegree = 1 ∧ μ₁.natDegree = 1 ∧ μ₂.natDegree = 1 ∧
        G = l₁.comp ((dickson 1 1 m).comp μ₁) ∧ H = l₁.comp ((dickson 1 1 n).comp μ₂)) ∨
      ∃ (r : ℕ) (η ξ c : L) (Q P : L[X]), 1 < r ∧ ringChar L ∣ r ∧ ¬ Q.IsRoot η ∧
        ¬ P.IsRoot ξ ∧ Q.Separable ∧ P.Separable ∧ G = (X - C η) * Q ^ r + C c ∧
        H = (X - C ξ) * P ^ r + C c := by
  classical
  have h : RittEquation m n G A H B :=
    ⟨by omega, by omega, hcop, hG, hB, hA, hH, hG', hH', hcomp⟩
  -- two distinct critical values of `G` or of `H` give the Dickson shape
  by_cases hG2 : ∃ y₁ y₂, 2 ≤ (G - C (G.eval y₁)).rootMultiplicity y₁ ∧
      2 ≤ (G - C (G.eval y₂)).rootMultiplicity y₂ ∧ G.eval y₁ ≠ G.eval y₂
  · obtain ⟨y₁, y₂, h₁, h₂, hne⟩ := hG2
    exact Or.inl (h.eq_dickson_of_two_critical_values hm hn hGp hHp h₁ h₂ hne)
  by_cases hH2 : ∃ x₁ x₂, 2 ≤ (H - C (H.eval x₁)).rootMultiplicity x₁ ∧
      2 ≤ (H - C (H.eval x₂)).rootMultiplicity x₂ ∧ H.eval x₁ ≠ H.eval x₂
  · obtain ⟨x₁, x₂, h₁, h₂, hne⟩ := hH2
    obtain ⟨l₁, μ₂, μ₁, hl₁, hμ₂, hμ₁, hHe, hGe⟩ :=
      h.symm.eq_dickson_of_two_critical_values hn hm hHp hGp h₁ h₂ hne
    exact Or.inl ⟨l₁, μ₁, μ₂, hl₁, hμ₁, hμ₂, hGe, hHe⟩
  push Not at hG2 hH2
  right
  -- one critical value on each side
  have hone : ∀ {P : L[X]}, (∀ y₁ y₂, 2 ≤ (P - C (P.eval y₁)).rootMultiplicity y₁ →
      2 ≤ (P - C (P.eval y₂)).rootMultiplicity y₂ → P.eval y₁ = P.eval y₂) →
      ∃ c, ∀ y, 2 ≤ (P - C (P.eval y)).rootMultiplicity y → P.eval y = c := fun {P} hP ↦ by
    by_cases hex : ∃ y, 2 ≤ (P - C (P.eval y)).rootMultiplicity y
    · obtain ⟨y₁, hy₁⟩ := hex
      exact ⟨P.eval y₁, fun y hy ↦ hP y y₁ hy hy₁⟩
    · push Not at hex
      exact ⟨0, fun y hy ↦ absurd hy (by have := hex y; omega)⟩
  obtain ⟨c₁, hc₁⟩ := hone hG2
  obtain ⟨c₂, hc₂⟩ := hone hH2
  obtain ⟨hp, ξ, Z, hZ, hZξ, hZ0, hHe⟩ := h.exists_sub_C_eq_mul_pow_ringChar hm hn hGp hHp hc₁
  obtain ⟨-, η, V, hV, hVη, hV0, hGe⟩ :=
    h.symm.exists_sub_C_eq_mul_pow_ringChar hn hm hHp hGp hc₂
  -- the two critical values agree
  obtain ⟨x', hx'⟩ := IsAlgClosed.exists_root Z (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hZ0)]
    exact_mod_cast hZ0.ne')
  have hHx' : H.eval x' = c₁ := by
    have := congrArg (eval x') hHe
    rwa [eval_sub, eval_C, eval_mul, eval_pow, hx'.eq_zero, zero_pow hp.ne_zero, mul_zero,
      sub_eq_zero] at this
  have hs' : 2 ≤ (H - C (H.eval x')).rootMultiplicity x' := by
    rw [hHx', le_rootMultiplicity_iff (sub_C_ne_zero_of_natDegree_pos h.natDegree_H_pos c₁), hHe]
    exact (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 hx') 2).trans (pow_dvd_pow _ hp.two_le)
      |>.mul_left _
  have hc : c₂ = c₁ := (hc₂ x' hs').symm.trans hHx'
  rw [hc] at hGe
  have hlc : ∀ {P : L[X]}, 0 < P.natDegree → P.leadingCoeff ≠ 0 := fun hP ↦
    leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hP)
  obtain ⟨r, Q, P, hr, hpr, hQη, hPξ, hQ, hP, hGQ, hHP⟩ :=
    h.exists_eq_mul_pow_of_eq_mul_pow hGp hHp hp.two_le (hlc h.natDegree_G_pos)
      (hlc h.natDegree_H_pos) hV hZ hVη hZξ hV0 hZ0 hGe hHe
  exact ⟨r, η, ξ, c₁, Q, P, hr, hpr, hQη, hPξ, hQ, hP, hGQ, hHP⟩

/-- **Schinzel, Lemmas 12–19** (pp. 39–45). In the situation of
`POLY.Polynomial.eq_dickson_or_eq_mul_pow_of_forall_ne_pow`, the second alternative is again a
Dickson shape: if `G = (x - η) Q^r + c` and `H = (x - ξ) P^r + c` with `r > 1` divisible by the
characteristic, `Q(η) ≠ 0 ≠ P(ξ)` and `P`, `Q` separable, then
`G = ℓ₁ ∘ D_m(x, 1) ∘ μ₁`, `H = ℓ₁ ∘ D_n(x, 1) ∘ μ₂` for linear `ℓ₁, μ₁, μ₂`. -/
theorem eq_dickson_of_eq_mul_pow [IsAlgClosed L] {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) {G A H B : L[X]} (hG : G.natDegree = m) (hB : B.natDegree = m)
    (hA : A.natDegree = n) (hH : H.natDegree = n) (hG' : derivative G ≠ 0)
    (hH' : derivative H ≠ 0) (hcomp : G.comp A = H.comp B)
    (hGp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → G - C c ≠ C κ * W ^ q)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {r : ℕ}
    {η ξ c : L} {Q P : L[X]} (hr : 1 < r) (hchar : ringChar L ∣ r) (hQη : ¬ Q.IsRoot η)
    (hPξ : ¬ P.IsRoot ξ) (hQ : Q.Separable) (hP : P.Separable) (hGe : G = (X - C η) * Q ^ r + C c)
    (hHe : H = (X - C ξ) * P ^ r + C c) :
    ∃ l₁ μ₁ μ₂ : L[X], l₁.natDegree = 1 ∧ μ₁.natDegree = 1 ∧ μ₂.natDegree = 1 ∧
      G = l₁.comp ((dickson 1 1 m).comp μ₁) ∧ H = l₁.comp ((dickson 1 1 n).comp μ₂) := by
  have h : RittEquation m n G A H B :=
    ⟨by omega, by omega, hcop, hG, hB, hA, hH, hG', hH', hcomp⟩
  -- Lemma 12: `r = 2`, hence characteristic `2`
  obtain rfl := h.eq_two_of_eq_mul_pow hm hn hGp hHp hr hchar hQη hPξ hQ hP hGe hHe
  have hch : ringChar L = 2 :=
    ((Nat.dvd_prime Nat.prime_two).1 hchar).resolve_left CharP.ringChar_ne_one
  have : CharP L 2 := ringChar.of_eq hch
  have hdeg : ∀ {R : L[X]} {z : L}, R ≠ 0 →
      ((X - C z) * R ^ 2 + C c).natDegree = 2 * R.natDegree + 1 := fun hR ↦ by
    rw [natDegree_add_C, natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero 2 hR), natDegree_X_sub_C,
      natDegree_pow]
    ring
  have hmQ : m = 2 * Q.natDegree + 1 := by rw [← hG, hGe, hdeg hQ.ne_zero]
  have hnP : n = 2 * P.natDegree + 1 := by rw [← hH, hHe, hdeg hP.ne_zero]
  -- Lemma 12 for `r = 2`, then Lemma 18 on both sides (Lemma 19)
  obtain ⟨l, hlQ, hlP⟩ := h.exists_forall_cube_mul_sq_eq hHp hQη hPξ hQ hP hGe hHe (by omega)
    (by omega)
  obtain ⟨hl0, γ, hγ, hQe⟩ := X_sub_C_mul_sq_eq_dickson hQ hQη (by omega) hlQ
  obtain ⟨-, β, hβ, hPe⟩ := X_sub_C_mul_sq_eq_dickson hP hPξ (by omega) hlP
  refine ⟨C l * X + C c, C γ⁻¹ * (X - C η), C β⁻¹ * (X - C ξ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_add_C, natDegree_C_mul_X l hl0]
  · rw [natDegree_C_mul (inv_ne_zero hγ), natDegree_X_sub_C]
  · rw [natDegree_C_mul (inv_ne_zero hβ), natDegree_X_sub_C]
  · rw [hGe, hQe, hmQ, add_comp, mul_comp, C_comp, X_comp, C_comp]
  · rw [hHe, hPe, hnP, add_comp, mul_comp, C_comp, X_comp, C_comp]

end Polynomial

end POLY
