/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.CommutingShape
public import POLY.Composition.CommutingRatio

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Commuting polynomials of nearby degrees are conjugate to monomials or Chebyshev polynomials

Let `F, G` commute with `deg F = dp`, `deg G = dq`, where `p, q` are coprime and
`3 ≤ q < p < 2q`. Two centred decompositions `F = f₀ ∘ h₀`, `h₀ ∘ f₀ = f₁ ∘ h₁`,
`h₁ ∘ f₁ = f₂ ∘ h₂` (and likewise for `G`) give two levels `f₀ ∘ g₁ = g₀ ∘ f₁` and
`f₁ ∘ g₂ = g₁ ∘ f₂` of solutions of Ritt's second theorem, whose shapes are computed in
`POLY.Composition.CommutingShape`: for `Sₙ = xⁿ` or `Sₙ = Dₙ(x, 1)`,
`f₀ = A ∘ Sₚ ∘ bx`, `g₀ = A ∘ S_q ∘ cx`, `bx ∘ g₁ = S_q ∘ ex`, `cx ∘ f₁ = Sₚ ∘ ex`. Comparing with
the left shape of the second level gives `b = κc`, and then `V = cx ∘ h₀ ∘ A` satisfies
`V ∘ Sₚ(bx) = Sₚ ∘ K` and `κ V ∘ S_q(cx) = S_q ∘ K`. The ratio arguments of
`POLY.Composition.CommutingRatio` show that `V` is a monomial or `±D_d`, and then
`F ∘ A = A ∘ Sₚ ∘ κV` is conjugate to `a x^{dp}` or to `±T_{dp}` (Dorfer–Woracek, Theorem 5.1,
Steps 4–7; the Böttcher functions of the original proof are replaced by the ratio arguments).

## Main results

* `POLY.Polynomial.exists_conj_of_comp_comm_of_lt`: the conjugacy of `F`.

## References

* G. Dorfer and H. Woracek, *Formal power series and some theorems of J. F. Ritt in arbitrary
  characteristic*, Monatsh. Math. 127 (1999), 277–293, proof of Theorem 5.1.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- `ax ∘ bx = (ab) x`. -/
theorem C_mul_X_comp_C_mul_X (a b : ℂ) : (C a * X).comp (C b * X) = C (a * b) * X := by
  simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]

/-- `a W = ax ∘ W`. -/
theorem C_mul_eq_C_mul_X_comp (a : ℂ) (W : ℂ[X]) : C a * W = (C a * X).comp W := by
  rw [mul_comp, C_comp, X_comp]

/-- **Comparing the two levels.** From the level shape of `(f₀, g₀, f₁, g₁)` and the left shape
`f₁ = A' ∘ Sₚ ∘ b'x`, `g₁ = A' ∘ S_q ∘ c'x` one gets `(bx ∘ A') ∘ S_q = S_q ∘ (e/c')x` and
`(cx ∘ A') ∘ Sₚ = Sₚ ∘ (e/b')x`. -/
theorem comp_eq_comp_of_rittShapes {S : ℕ → ℂ[X]} {p q : ℕ} {f₁ g₁ A' : ℂ[X]}
    {b c e b' c' : ℂ} (hb' : b' ≠ 0) (hc' : c' ≠ 0)
    (hbg : (C b * X).comp g₁ = (S q).comp (C e * X))
    (hcf : (C c * X).comp f₁ = (S p).comp (C e * X))
    (hf₁ : f₁ = A'.comp ((S p).comp (C b' * X))) (hg₁ : g₁ = A'.comp ((S q).comp (C c' * X))) :
    ((C b * X).comp A').comp (S q) = (S q).comp (C (e / c') * X) ∧
      ((C c * X).comp A').comp (S p) = (S p).comp (C (e / b') * X) := by
  constructor
  · have h := congrArg (·.comp (C c'⁻¹ * X)) hbg
    simp only [hg₁, comp_assoc, C_mul_X_comp_C_mul_X, mul_inv_cancel₀ hc', C_1, one_mul,
      comp_X] at h
    rw [comp_assoc, h, div_eq_mul_inv]
  · have h := congrArg (·.comp (C b'⁻¹ * X)) hcf
    simp only [hf₁, comp_assoc, C_mul_X_comp_C_mul_X, mul_inv_cancel₀ hb', C_1, one_mul,
      comp_X] at h
    rw [comp_assoc, h, div_eq_mul_inv]

/-- If `bx ∘ A' = l_g x` and `cx ∘ A' = l_f x`, then `b l_f = c l_g`. -/
theorem mul_eq_mul_of_comp_eq {A' : ℂ[X]} {b c lg lf : ℂ}
    (hg : (C b * X).comp A' = C lg * X) (hf : (C c * X).comp A' = C lf * X) :
    b * lf = c * lg := by
  rw [← C_mul_eq_C_mul_X_comp] at hg hf
  have h := congrArg (fun P : ℂ[X] ↦ P.coeff 1) (show C c * (C b * A') = C b * (C c * A') by ring)
  rw [hg, hf, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, coeff_C_mul_X, coeff_C_mul_X] at h
  simp only [↓reduceIte] at h
  linear_combination -h

/-- **The semiconjugacies.** In the level shape with `b = κc`, the polynomial
`V = cx ∘ h₀ ∘ A` satisfies `V ∘ Sₚ(bx) = Sₚ(e h₁)`, `κ V ∘ S_q(cx) = S_q(e h₁)` and
`f₀ ∘ h₀ ∘ A = A ∘ Sₚ ∘ κV`. -/
theorem comp_eq_of_rittLevelShape {S : ℕ → ℂ[X]} {p q : ℕ} {f₀ g₀ f₁ g₁ h₀ h₁ A : ℂ[X]}
    {b c e κ : ℂ} (hbκ : b = κ * c) (hf₀ : f₀ = A.comp ((S p).comp (C b * X)))
    (hg₀ : g₀ = A.comp ((S q).comp (C c * X))) (hbg : (C b * X).comp g₁ = (S q).comp (C e * X))
    (hcf : (C c * X).comp f₁ = (S p).comp (C e * X)) (hf : h₀.comp f₀ = f₁.comp h₁)
    (hg : h₀.comp g₀ = g₁.comp h₁) :
    ((C c * X).comp (h₀.comp A)).comp ((S p).comp (C b * X)) = (S p).comp (C e * h₁) ∧
      C κ * ((C c * X).comp (h₀.comp A)).comp ((S q).comp (C c * X)) =
        (S q).comp (C e * h₁) ∧
      (f₀.comp h₀).comp A = A.comp ((S p).comp (C κ * (C c * X).comp (h₀.comp A))) := by
  have hκc : (C κ * X).comp (C c * X) = C b * X := by rw [C_mul_X_comp_C_mul_X, hbκ]
  have hK : (C e * X).comp h₁ = C e * h₁ := by rw [mul_comp, C_comp, X_comp]
  refine ⟨?_, ?_, ?_⟩
  · simp only [comp_assoc]
    rw [← hf₀, hf, ← comp_assoc, hcf, comp_assoc, hK]
  · have e1 : C κ * ((C c * X).comp (h₀.comp A)).comp ((S q).comp (C c * X)) =
        (C κ * X).comp (((C c * X).comp (h₀.comp A)).comp ((S q).comp (C c * X))) :=
      C_mul_eq_C_mul_X_comp _ _
    rw [e1]
    simp only [comp_assoc]
    rw [← hg₀, hg, ← comp_assoc (C κ * X), hκc, ← comp_assoc, hbg, comp_assoc, hK]
  · have e1 : C κ * (C c * X).comp (h₀.comp A) = (C b * X).comp (h₀.comp A) := by
      rw [← hκc, comp_assoc]
      exact C_mul_eq_C_mul_X_comp _ _
    rw [e1, hf₀]
    simp only [comp_assoc]

/-- A conjugacy `F ∘ A = A ∘ M` with linear `A` gives `l ∘ F = M ∘ l` with linear `l`. -/
theorem exists_comp_eq_of_comp_eq {F A M : ℂ[X]} (hA : A.natDegree = 1)
    (h : F.comp A = A.comp M) : ∃ l : ℂ[X], l.natDegree = 1 ∧ l.comp F = M.comp l := by
  obtain ⟨l, hl, hAl, hlA⟩ := exists_comp_eq_X_of_natDegree_eq_one hA
  refine ⟨l, hl, ?_⟩
  calc l.comp F = l.comp ((F.comp A).comp l) := by rw [comp_assoc, hAl, comp_X]
    _ = M.comp l := by rw [h, ← comp_assoc, ← comp_assoc, hlA, X_comp]

/-- The degree of `M` in a conjugacy `l ∘ F = M ∘ l` with linear `l`. -/
theorem natDegree_eq_of_comp_eq_comp_of_natDegree_eq_one {F M l : ℂ[X]} (hl : l.natDegree = 1)
    (h : l.comp F = M.comp l) : M.natDegree = F.natDegree := by
  have := congrArg natDegree h
  rwa [natDegree_comp, natDegree_comp, hl, one_mul, mul_one, eq_comm] at this

/-- **The monomial case.** If the levels have the shapes for `xⁿ`, then `F = f₀ ∘ h₀` is
conjugate to `a x^{deg F}` with `a ≠ 0`. -/
theorem exists_conj_monomial_of_rittShapes {F f₀ g₀ f₁ g₁ h₀ h₁ : ℂ[X]} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ q) (hh₁ : 1 ≤ h₁.natDegree) (hF : F = f₀.comp h₀)
    (hF1 : 1 ≤ F.natDegree) (hS : RittLevelShape (fun n ↦ X ^ n) p q f₀ g₀ f₁ g₁)
    (hL : RittLeftShape (fun n ↦ X ^ n) p q f₁ g₁) (hf : h₀.comp f₀ = f₁.comp h₁)
    (hg : h₀.comp g₀ = g₁.comp h₁) :
    ∃ (l : ℂ[X]) (a : ℂ), l.natDegree = 1 ∧ a ≠ 0 ∧ l.comp F = (C a * X ^ F.natDegree).comp l := by
  obtain ⟨A, b, c, e, hA, hb, hc, he, hf₀, hg₀, hbg, hcf⟩ := rittLevelShape_iff.mp hS
  obtain ⟨A', b', c', hA', hb', hc', hf₁, hg₁⟩ := rittLeftShape_iff.mp hL
  obtain ⟨h1, h2⟩ := comp_eq_comp_of_rittShapes (S := fun n ↦ X ^ n) hb' hc' hbg hcf hf₁ hg₁
  have hlin : ∀ a : ℂ, a ≠ 0 → ((C a * X).comp A').natDegree = 1 := fun a ha ↦ by
    rw [natDegree_comp, natDegree_C_mul_X _ ha, hA']
  have hg' := eq_C_mul_X_of_comp_X_pow_eq (hlin b hb) hq h1
  have hf' := eq_C_mul_X_of_comp_X_pow_eq (hlin c hc) hp h2
  have hrel := mul_eq_mul_of_comp_eq hg' hf'
  set lg := (e / c') ^ q
  set lf := (e / b') ^ p
  have hlf : lf ≠ 0 := pow_ne_zero _ (div_ne_zero he hb')
  have hlg : lg ≠ 0 := pow_ne_zero _ (div_ne_zero he hc')
  set κ := lg / lf
  have hκ : κ ≠ 0 := div_ne_zero hlg hlf
  have hbκ : b = κ * c := by
    simp only [κ]; field_simp; linear_combination hrel
  obtain ⟨e1, e2, e3⟩ := comp_eq_of_rittLevelShape hbκ hf₀ hg₀ hbg hcf hf hg
  set V := (C c * X).comp (h₀.comp A)
  have hK : C e * h₁ ≠ 0 := mul_ne_zero (C_ne_zero.mpr he) (by rintro rfl; simp at hh₁)
  have e1' : V.comp (C (b ^ p) * X ^ p) = C 1 * (C e * h₁) ^ p := by
    rw [X_pow_comp, X_pow_comp, mul_pow, ← C_pow] at e1
    rw [C_1, one_mul, e1]
  have e2' : V.comp (C (c ^ q) * X ^ q) = C κ⁻¹ * (C e * h₁) ^ q := by
    rw [X_pow_comp, X_pow_comp, mul_pow, ← C_pow] at e2
    rw [← e2, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  have hV := eq_C_mul_X_pow_of_comp_C_mul_X_pow_eq hp hq hpq (pow_ne_zero _ hb)
    (pow_ne_zero _ hc) hK e1' e2'
  rw [hV] at e3
  obtain ⟨l, hl, hlF⟩ := exists_comp_eq_of_comp_eq hA (hF ▸ e3)
  have hM : (X ^ p).comp (C κ * (C V.leadingCoeff * X ^ V.natDegree)) =
      C ((κ * V.leadingCoeff) ^ p) * X ^ (V.natDegree * p) := by
    rw [X_pow_comp, ← mul_assoc, ← C_mul, mul_pow, ← C_pow, ← pow_mul]
  rw [hM] at hlF
  have hdeg := natDegree_eq_of_comp_eq_comp_of_natDegree_eq_one hl hlF
  have ha : (κ * V.leadingCoeff) ^ p ≠ 0 := by
    intro h0
    rw [h0, C_0, zero_mul, natDegree_zero] at hdeg
    omega
  rw [natDegree_C_mul_X_pow _ _ ha] at hdeg
  exact ⟨l, _, hl, ha, by rw [← hdeg]; exact hlF⟩

/-- `Dₙ(x, 1) = 2 Tₙ(x / 2)`. -/
theorem dickson_one_one_eq_comp_chebyshev_T (n : ℕ) :
    dickson 1 (1 : ℂ) n = (C (2 : ℂ) * X).comp ((Chebyshev.T ℂ n).comp (C 2⁻¹ * X)) := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  rw [dickson_one_one_eq_chebyshev_T, mul_comp, C_comp, X_comp, invOf_eq_inv, C_ofNat]

/-- `ax ∘ (b W) = (ab) W`. -/
theorem C_mul_X_comp_C_mul (a b : ℂ) (W : ℂ[X]) : (C a * X).comp (C b * W) = C (a * b) * W := by
  rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]

/-- `Dₚ(σ W) = σᵖ Dₚ(W)` for `σ² = 1`. -/
theorem dickson_one_one_comp_C_mul {σ : ℂ} (hσ : σ ^ 2 = 1) (p : ℕ) (W : ℂ[X]) :
    (dickson 1 (1 : ℂ) p).comp (C σ * W) = C (σ ^ p) * (dickson 1 1 p).comp W := by
  have h := dickson_one_comp_C_mul_X σ (1 : ℂ) p
  rw [mul_one, hσ] at h
  rw [show C σ * W = (C σ * X).comp W by rw [mul_comp, C_comp, X_comp], ← comp_assoc, h,
    mul_comp, C_comp]

/-- **The Chebyshev case.** If the levels have the shapes for `Dₙ(x, 1)` and `p, q ≥ 3`, then
`F = f₀ ∘ h₀` is conjugate to `σ T_{deg F}` with `σ² = 1`. -/
theorem exists_conj_chebyshev_of_rittShapes {F f₀ g₀ f₁ g₁ h₀ h₁ : ℂ[X]} {p q : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hpq : p ≠ q) (hh₁ : 1 ≤ h₁.natDegree) (hF : F = f₀.comp h₀)
    (hS : RittLevelShape (fun n ↦ dickson 1 1 n) p q f₀ g₀ f₁ g₁)
    (hL : RittLeftShape (fun n ↦ dickson 1 1 n) p q f₁ g₁) (hf : h₀.comp f₀ = f₁.comp h₁)
    (hg : h₀.comp g₀ = g₁.comp h₁) :
    ∃ (l : ℂ[X]) (σ : ℂ), l.natDegree = 1 ∧ σ ^ 2 = 1 ∧
      l.comp F = (C σ * Chebyshev.T ℂ F.natDegree).comp l := by
  obtain ⟨A, b, c, e, hA, hb, hc, he, hf₀, hg₀, hbg, hcf⟩ := rittLevelShape_iff.mp hS
  obtain ⟨A', b', c', hA', hb', hc', hf₁, hg₁⟩ := rittLeftShape_iff.mp hL
  obtain ⟨h1, h2⟩ :=
    comp_eq_comp_of_rittShapes (S := fun n ↦ dickson 1 1 n) hb' hc' hbg hcf hf₁ hg₁
  have hlin : ∀ a : ℂ, a ≠ 0 → ((C a * X).comp A').natDegree = 1 := fun a ha ↦ by
    rw [natDegree_comp, natDegree_C_mul_X _ ha, hA']
  obtain ⟨hw₁, hg'⟩ := eq_C_mul_X_of_comp_dickson_eq (hlin b hb) hq (div_ne_zero he hc') h1
  obtain ⟨hw₂, hf'⟩ := eq_C_mul_X_of_comp_dickson_eq (hlin c hc) hp (div_ne_zero he hb') h2
  have hrel := mul_eq_mul_of_comp_eq hg' hf'
  set lg := (e / c') ^ q
  set lf := (e / b') ^ p
  have hlg2 : lg ^ 2 = 1 := by simp only [lg]; rw [← pow_mul, mul_comm, pow_mul, hw₁, one_pow]
  have hlf2 : lf ^ 2 = 1 := by simp only [lf]; rw [← pow_mul, mul_comm, pow_mul, hw₂, one_pow]
  set κ := lg * lf
  have hκ2 : κ ^ 2 = 1 := by rw [mul_pow, hlg2, hlf2, one_mul]
  have hκ : κ ≠ 0 := by rintro h0; rw [h0, zero_pow two_ne_zero] at hκ2; exact zero_ne_one hκ2
  have hbκ : b = κ * c := by linear_combination lf * hrel - b * hlf2
  obtain ⟨e1, e2, e3⟩ := comp_eq_of_rittLevelShape hbκ hf₀ hg₀ hbg hcf hf hg
  set V := (C c * X).comp (h₀.comp A)
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hD := dickson_one_one_eq_comp_chebyshev_T
  set V' := (C (2 : ℂ)⁻¹ * X).comp (V.comp (C (2 : ℂ) * X))
  set K' := C ((2 : ℂ)⁻¹ * e) * h₁
  -- the semiconjugacies for Chebyshev polynomials
  have h1T : V'.comp (C 1 * (Chebyshev.T ℂ p).comp (C ((2 : ℂ)⁻¹ * b) * X)) =
      C 1 * (Chebyshev.T ℂ p).comp K' := by
    have := congrArg ((C (2 : ℂ)⁻¹ * X).comp ·) e1
    simp only [hD, comp_assoc, C_mul_X_comp_C_mul,
      C_inv_mul_X_comp_C_mul_X_comp h2ne] at this
    simp only [C_1, one_mul, V', K', comp_assoc]
    exact this
  have e2' : V.comp ((dickson 1 1 q).comp (C c * X)) =
      (C κ * X).comp ((dickson 1 1 q).comp (C e * h₁)) := by
    rw [← e2, C_mul_X_comp_C_mul, ← pow_two, hκ2, C_1, one_mul]
  have hDq : (dickson 1 1 q).comp (C c * X) =
      (C (2 : ℂ) * X).comp ((Chebyshev.T ℂ q).comp (C ((2 : ℂ)⁻¹ * c) * X)) := by
    rw [hD, comp_assoc, comp_assoc, C_mul_X_comp_C_mul_X]
  have hDq' : (dickson 1 1 q).comp (C e * h₁) = C 2 * (Chebyshev.T ℂ q).comp K' := by
    rw [hD, comp_assoc, comp_assoc, C_mul_X_comp_C_mul, mul_comp, C_comp, X_comp]
  have h2T : V'.comp (C 1 * (Chebyshev.T ℂ q).comp (C ((2 : ℂ)⁻¹ * c) * X)) =
      C κ * (Chebyshev.T ℂ q).comp K' := by
    rw [C_1, one_mul]
    simp only [V', comp_assoc]
    rw [← hDq, e2', hDq', ← C_mul_eq_C_mul_X_comp, ← C_mul_eq_C_mul_X_comp, ← mul_assoc,
      ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    field_simp
  -- `V` is `±D_d`
  have hdegV : V.natDegree = h₁.natDegree := by
    have := congrArg natDegree e1
    have h3 : ((dickson 1 1 p).comp (C b * X)).natDegree = p := by
      rw [natDegree_comp, natDegree_C_mul_X _ hb, natDegree_dickson_one_one (by omega), mul_one]
    have h4 : ((dickson 1 1 p).comp (C e * h₁)).natDegree = p * h₁.natDegree := by
      rw [natDegree_comp, natDegree_C_mul he, natDegree_dickson_one_one (by omega)]
    rw [natDegree_comp, h3, h4, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hV' : V'.natDegree = V.natDegree := by
    rw [natDegree_comp, natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero h2ne),
      natDegree_C_mul_X _ h2ne, one_mul, mul_one]
  have hK' : derivative K' ≠ 0 := by
    rw [derivative_ne_zero, natDegree_C_mul (mul_ne_zero (inv_ne_zero h2ne) he)]
    omega
  have hβγ : ((2 : ℂ)⁻¹ * b) ^ 2 = ((2 : ℂ)⁻¹ * c) ^ 2 := by
    linear_combination ((2 : ℂ)⁻¹) ^ 2 * (b + κ * c) * hbκ + ((2 : ℂ)⁻¹) ^ 2 * c ^ 2 * hκ2
  have hT := eq_chebyshev_T_or_eq_neg_of_comp_eq (by omega) (by omega) hpq
    (mul_ne_zero (inv_ne_zero h2ne) hb) hβγ (one_pow 2) (one_pow 2) (one_pow 2) hκ2
    (by omega) hK' h1T h2T
  have hVV : V = (C (2 : ℂ) * X).comp (V'.comp (C (2 : ℂ)⁻¹ * X)) := by
    simp only [V', comp_assoc, C_mul_X_comp_C_mul_X, mul_inv_cancel₀ h2ne, C_1, one_mul, comp_X]
    rw [← comp_assoc, C_mul_X_comp_C_mul_X, mul_inv_cancel₀ h2ne, C_1, one_mul, X_comp]
  set m := V'.natDegree
  obtain ⟨σ₁, hσ₁, hVσ⟩ : ∃ σ₁ : ℂ, σ₁ ^ 2 = 1 ∧ V = C σ₁ * dickson 1 1 m := by
    rcases hT with hT | hT
    · refine ⟨1, one_pow 2, ?_⟩
      rw [hVV, hT, hD m, C_1, one_mul]
    · refine ⟨-1, by norm_num, ?_⟩
      rw [hVV, hT, hD m, neg_comp, ← C_mul_eq_C_mul_X_comp, ← C_mul_eq_C_mul_X_comp, C_neg, C_1]
      ring
  have hκσ : (κ * σ₁) ^ 2 = 1 := by rw [mul_pow, hκ2, hσ₁, one_mul]
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℂ, σ = (κ * σ₁) ^ p := ⟨_, rfl⟩
  have hσ : σ ^ 2 = 1 := by rw [hσdef, ← pow_mul, mul_comm p 2, pow_mul, hκσ, one_pow]
  have hσ0 : σ ≠ 0 := by rintro h0; rw [h0, zero_pow two_ne_zero] at hσ; exact zero_ne_one hσ
  have hpm : (dickson 1 (1 : ℂ) p).comp (dickson 1 1 m) = dickson 1 1 (p * m) := by
    rw [dickson_one_mul, one_pow]
  rw [hVσ, ← mul_assoc, ← C_mul, dickson_one_one_comp_C_mul hκσ, hpm, ← hσdef] at e3
  -- conjugating `Dₙ` to `Tₙ`
  set N := p * m
  set Â := A.comp (C (2 : ℂ) * X)
  have hÂ : Â.natDegree = 1 := by rw [natDegree_comp, natDegree_C_mul_X _ h2ne, hA, mul_one]
  have hFÂ : F.comp Â = Â.comp (C σ * Chebyshev.T ℂ N) := by
    have hDN : (C σ * dickson 1 1 N).comp (C (2 : ℂ) * X) =
        (C (2 : ℂ) * X).comp (C σ * Chebyshev.T ℂ N) := by
      rw [mul_comp, C_comp, hD, comp_assoc, comp_assoc, C_mul_X_comp_C_mul_X,
        inv_mul_cancel₀ h2ne, C_1, one_mul, comp_X, ← C_mul_eq_C_mul_X_comp,
        ← C_mul_eq_C_mul_X_comp, mul_left_comm]
    rw [hF, ← comp_assoc, e3, comp_assoc, hDN, ← comp_assoc]
  obtain ⟨l, hl, hlF⟩ := exists_comp_eq_of_comp_eq hÂ hFÂ
  have hdeg := natDegree_eq_of_comp_eq_comp_of_natDegree_eq_one hl hlF
  rw [natDegree_C_mul hσ0, Chebyshev.natDegree_T, Int.natAbs_natCast] at hdeg
  exact ⟨l, σ, hl, hσ, by rw [← hdeg]; exact hlF⟩

/-- Commuting `f ∘ h, g ∘ h` give commuting `h ∘ f, h ∘ g`. -/
theorem comp_comm_swap {f g h : ℂ[X]} (hh : 0 < h.natDegree)
    (hfg : (f.comp h).comp (g.comp h) = (g.comp h).comp (f.comp h)) :
    (h.comp f).comp (h.comp g) = (h.comp g).comp (h.comp f) := by
  have hc := comp_comp_comm_of_comp_comm hh hfg
  calc (h.comp f).comp (h.comp g) = h.comp (f.comp (h.comp g)) := comp_assoc _ _ _
    _ = h.comp (g.comp (h.comp f)) := by rw [hc]
    _ = (h.comp g).comp (h.comp f) := (comp_assoc _ _ _).symm

/-- **Commuting polynomials of nearby degrees** (Dorfer–Woracek, Theorem 5.1, Steps 4–7). Let
`F, G` commute with `deg F = dp`, `deg G = dq`, `p, q` coprime and `3 ≤ q < p < 2q`. Then `F` is
conjugate by a linear polynomial to `a x^{deg F}` with `a ≠ 0` or to `σ T_{deg F}` with
`σ² = 1`. -/
theorem exists_conj_of_comp_comm_of_lt {F G : ℂ[X]} {d p q : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q)
    (hqp : q < p) (hp2 : p < 2 * q) (hpq : Nat.Coprime p q) (hF : F.natDegree = d * p)
    (hG : G.natDegree = d * q) (hFG : F.comp G = G.comp F) :
    ∃ l : ℂ[X], l.natDegree = 1 ∧
      ((∃ a : ℂ, a ≠ 0 ∧ l.comp F = (C a * X ^ F.natDegree).comp l) ∨
        ∃ σ : ℂ, σ ^ 2 = 1 ∧ l.comp F = (C σ * Chebyshev.T ℂ F.natDegree).comp l) := by
  obtain ⟨h₀, f₀, g₀, hh₀, hf₀p, hg₀q, hF₀, hG₀, hf₀0, hg₀0⟩ :=
    exists_centred_comp_eq_comp hd (by omega) (by omega) hpq hF hG hFG
  rw [hF₀, hG₀] at hFG
  have hc₁ := comp_comm_swap (by omega) hFG
  obtain ⟨h₁, f₁, g₁, hh₁, hf₁p, hg₁q, hF₁, hG₁, hf₁0, hg₁0⟩ :=
    exists_centred_comp_eq_comp hd (by omega) (by omega) hpq
      (by rw [natDegree_comp, hh₀, hf₀p, mul_comm]) (by rw [natDegree_comp, hh₀, hg₀q, mul_comm])
      hc₁
  rw [hF₁, hG₁] at hc₁
  have hc₂ := comp_comm_swap (by omega) hc₁
  obtain ⟨h₂, f₂, g₂, hh₂, hf₂p, hg₂q, hF₂, hG₂, -, -⟩ :=
    exists_centred_comp_eq_comp hd (by omega) (by omega) hpq
      (by rw [natDegree_comp, hh₁, hf₁p, mul_comm]) (by rw [natDegree_comp, hh₁, hg₁q, mul_comm])
      hc₂
  have e₀ := comp_eq_comp_of_level (by omega) (by omega) hFG hF₁ hG₁
  have e₁ := comp_eq_comp_of_level (by omega) (by omega) hc₁ hF₂ hG₂
  have hchar : ringChar ℂ = 0 ∨ p * q < ringChar ℂ := Or.inl (ringChar.eq_zero)
  have R₀ := IsRittSolution.of_comp_eq_of_isAlgClosed_of_ringChar hqp (by omega) hpq hf₀p hf₁p
    hg₁q (by omega) hchar e₀
  have R₁ := IsRittSolution.of_comp_eq_of_isAlgClosed_of_ringChar hqp (by omega) hpq hf₁p hf₂p
    hg₂q hg₁q hchar e₁
  have hF1 : 1 ≤ F.natDegree := by rw [hF]; nlinarith
  rcases rittLevelShape_of_isRittSolution hq hqp hp2 hf₀p hf₁p hg₁q hf₀0 hg₀0 hf₁0 hg₁0 R₀ R₁
    with ⟨hS, hL⟩ | ⟨hS, hL⟩
  · obtain ⟨l, a, hl, ha, hlF⟩ := exists_conj_monomial_of_rittShapes (by omega) (by omega)
      (by omega) (by omega) hF₀ hF1 hS hL hF₁ hG₁
    exact ⟨l, hl, Or.inl ⟨a, ha, hlF⟩⟩
  · obtain ⟨l, σ, hl, hσ, hlF⟩ := exists_conj_chebyshev_of_rittShapes (by omega) hq (by omega)
      (by omega) hF₀ hS hL hF₁ hG₁
    exact ⟨l, hl, Or.inr ⟨σ, hσ, hlF⟩⟩

end Polynomial

end POLY
