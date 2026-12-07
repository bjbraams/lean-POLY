/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittSecond
public import POLY.Composition.RittSecondTame
public import POLY.Composition.FriedMonodromy
public import POLY.Composition.Decomposition
public import POLY.Composition.DicksonPell

import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The cases of Ritt's second theorem

This file reconstructs the Ritt normal form of a solution of `G ∘ A = H ∘ B` in the cases of
the trichotomy `POLY.RittCountData.trichotomy` (Zieve–Müller, proof of Ritt's second theorem).
If `H - c` has a single root, and `G - c` one root of multiplicity prime to `n` and all other
roots of multiplicity divisible by `n`, then `(G, A, H, B)` has the first normal form. If
`G ∘ A` has two critical values over which all multiplicities are at most `2`, then `G ∘ A` is a
Dickson polynomial up to linear maps (by `POLY.Polynomial.exists_dickson_of_sq_sub_C_eq`), and
the uniqueness of right composition factors gives the second normal form.

## Main results

* `POLY.Polynomial.exists_eq_C_mul_of_pow_eq`: `Uⁿ = k Vⁿ` with `k ≠ 0` forces `U = β V`.
* `POLY.Polynomial.isRittSolution_of_card_roots_eq_one`: the first normal form from the shape of
  one fibre.
* `POLY.Polynomial.exists_linear_of_comp_eq_comp`: if `g ∘ h = g' ∘ h'` with `deg h = deg h'`
  and `deg g ≠ 0` in the field, then `h' = ℓ ∘ h` with `ℓ` linear.
* `POLY.Polynomial.exists_dickson_of_card_critical_eq_two`,
  `POLY.Polynomial.isRittSolution_of_comp_eq_dickson`: the second normal form.

## References

* M. E. Zieve and P. Müller, *On Ritt's polynomial decomposition theorems*, arXiv:0807.3578
  (2008), Appendix.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- **Equal powers.** If `Uⁿ = k Vⁿ` with `k ≠ 0` and `n ≠ 0`, then `U = β V` with `β ≠ 0`. -/
theorem exists_eq_C_mul_of_pow_eq {U V : L[X]} {n : ℕ} (hn : n ≠ 0) {k : L} (hk : k ≠ 0)
    (h : U ^ n = C k * V ^ n) : ∃ β : L, β ≠ 0 ∧ U = C β * V := by
  classical
  have h1 : U ^ n ∣ V ^ n := ⟨C k⁻¹, by
    rw [h, mul_comm (C k), mul_assoc, ← C_mul, mul_inv_cancel₀ hk, C_1, mul_one]⟩
  have h2 : V ^ n ∣ U ^ n := ⟨C k, by rw [h, mul_comm]⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn).1 h2)
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn).1 h1)
  obtain ⟨β, hβ, hβu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  refine ⟨β, hβ.ne_zero, ?_⟩
  rw [hβu, mul_comm, hu]

/-- Over an algebraically closed field, if every root of `F ≠ 0` other than `y₀` has
multiplicity divisible by `n`, then `F = α (x - y₀)^r Sⁿ` with `S` monic, where `r` is the
multiplicity of `y₀` and `α` the leading coefficient of `F`. -/
theorem exists_eq_C_mul_X_sub_C_pow_mul_pow [IsAlgClosed L] [DecidableEq L] {F : L[X]}
    {n : ℕ} {y₀ : L} (hdiv : ∀ y ∈ F.roots.toFinset, y ≠ y₀ → n ∣ F.rootMultiplicity y) :
    ∃ S : L[X], S.Monic ∧
      F = C F.leadingCoeff * (X - C y₀) ^ F.rootMultiplicity y₀ * S ^ n := by
  set T := F.roots.toFinset.erase y₀
  refine ⟨∏ y ∈ T, (X - C y) ^ (F.rootMultiplicity y / n),
    monic_prod_of_monic _ _ fun y _ ↦ (monic_X_sub_C y).pow _, ?_⟩
  have hT : ∏ y ∈ T, (X - C y) ^ F.rootMultiplicity y =
      (∏ y ∈ T, (X - C y) ^ (F.rootMultiplicity y / n)) ^ n := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    obtain ⟨hne, hy⟩ := Finset.mem_erase.1 hy
    rw [← pow_mul, Nat.div_mul_cancel (hdiv y hy hne)]
  have hF : F = C F.leadingCoeff * ∏ y ∈ F.roots.toFinset, (X - C y) ^ F.rootMultiplicity y := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (k := L) (p := F))]
    rw [prod_multiset_root_eq_finset_root]
  rw [mul_assoc, ← hT]
  by_cases hy₀ : y₀ ∈ F.roots.toFinset
  · rw [Finset.mul_prod_erase _ (fun y ↦ (X - C y) ^ F.rootMultiplicity y) hy₀]
    exact hF
  · have h0 : F.rootMultiplicity y₀ = 0 := by
      rw [← count_roots, Multiset.count_eq_zero]
      exact fun h ↦ hy₀ (Multiset.mem_toFinset.2 h)
    rw [h0, pow_zero, one_mul, show T = F.roots.toFinset from Finset.erase_eq_of_notMem hy₀]
    exact hF

/-- **The first normal form from explicit factorizations.** Let `G ∘ A = H ∘ B` with
`deg G = m` and `A` nonconstant. If `H - c = α_H (x - x₀)ⁿ`, `A - y₀ = α_A (x - ξ₀)ⁿ` and
`G - c = α_G (x - y₀)^r Sⁿ` with `S` monic and `n > 0`, then `(G, A, H, B)` is in Ritt normal
form (with `P = β S(α_A x + y₀)`). No hypothesis on the characteristic is needed. -/
theorem isRittSolution_of_eq_C_mul_pow {m n r : ℕ} (hn : 0 < n) {G A H B S : L[X]}
    (hG : G.natDegree = m) (hA0 : 0 < A.natDegree) (hcomp : G.comp A = H.comp B)
    {c x₀ y₀ ξ₀ αH αA αG : L} (hαH : αH ≠ 0) (hαA : αA ≠ 0) (hαG : αG ≠ 0) (hSm : S.Monic)
    (hHe : H - C c = C αH * (X - C x₀) ^ n) (hAe : A - C y₀ = C αA * (X - C ξ₀) ^ n)
    (hGe : G - C c = C αG * (X - C y₀) ^ r * S ^ n) : IsRittSolution m n G A H B := by
  -- `B - x₀ = β (x - ξ₀)^r S(A)`
  have hkey : (B - C x₀) ^ n = C (αH⁻¹ * (αG * αA ^ r)) * ((X - C ξ₀) ^ r * S.comp A) ^ n := by
    have e : C αH * (B - C x₀) ^ n = C (αG * αA ^ r) * ((X - C ξ₀) ^ r * S.comp A) ^ n := by
      calc C αH * (B - C x₀) ^ n = (H - C c).comp B := by
            rw [hHe, mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp]
        _ = (G - C c).comp A := by rw [sub_comp, sub_comp, hcomp, C_comp, C_comp]
        _ = C αG * (A - C y₀) ^ r * (S.comp A) ^ n := by
            conv_lhs => rw [hGe]
            rw [mul_comp, mul_comp, C_comp, pow_comp, pow_comp, sub_comp, X_comp, C_comp]
        _ = _ := by rw [hAe, mul_pow, C_mul, C_pow, ← pow_mul]; ring
    rw [C_mul, mul_assoc, ← e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hαH, C_1, one_mul]
  obtain ⟨β, hβ, hBe⟩ := exists_eq_C_mul_of_pow_eq (by omega) (mul_ne_zero (inv_ne_zero hαH)
    (mul_ne_zero hαG (pow_ne_zero r hαA))) hkey
  -- the normal form
  set P := C β * S.comp (C αA * X + C y₀)
  have hA' : A = C αA * (X - C ξ₀) ^ n + C y₀ := by rw [← hAe, sub_add_cancel]
  have hμA : (C αA⁻¹ * (X - C y₀)).comp A = (X ^ n).comp (X - C ξ₀) := by
    rw [mul_comp, C_comp, sub_comp, X_comp, C_comp, hAe, X_pow_comp, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hαA, C_1, one_mul]
  have hνB : (X - C x₀).comp B = (X ^ r * P.comp (X ^ n)).comp (X - C ξ₀) := by
    rw [sub_comp, X_comp, C_comp, hBe]
    simp only [P, mul_comp, pow_comp, X_comp, C_comp, add_comp, comp_assoc]
    rw [← hA']
    ring
  have hH' : H = (C αH * X + C c).comp ((X ^ n).comp (X - C x₀)) := by
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp, X_pow_comp, ← hHe, sub_add_cancel]
  have hlin : ∀ (a b : L), a ≠ 0 → (C a * (X - C b)).natDegree = 1 := fun a b ha ↦ by
    rw [natDegree_C_mul ha, natDegree_X_sub_C]
  have hG' : G = (C αH * X + C c).comp ((X ^ r * P ^ n).comp (C αA⁻¹ * (X - C y₀))) := by
    refine comp_right_cancel (h := A) ?_ hA0
    rw [hcomp, hH', comp_assoc, comp_assoc, hνB, comp_assoc, comp_assoc, hμA]
    rw [← comp_assoc (X ^ n), ← comp_assoc (X ^ r * P ^ n)]
    congr 2
    simp only [mul_comp, pow_comp, X_comp]
    ring
  have hdeg : r + n * P.natDegree = m := by
    have hS0 : S ≠ 0 := hSm.ne_zero
    have hd := congrArg natDegree hGe
    rw [natDegree_sub_C, hG, natDegree_mul (mul_ne_zero (C_ne_zero.2 hαG)
      (pow_ne_zero _ (X_sub_C_ne_zero y₀))) (pow_ne_zero _ hS0), natDegree_C_mul hαG,
      natDegree_pow, natDegree_X_sub_C, mul_one, natDegree_pow] at hd
    have hP : P.natDegree = S.natDegree := by
      rw [natDegree_C_mul hβ, natDegree_comp, natDegree_linear hαA, mul_one]
    rw [hP, hd]
  rw [isRittSolution_iff]
  exact ⟨C αH * X + C c, X - C ξ₀, C αA⁻¹ * (X - C y₀), X - C x₀, natDegree_linear hαH,
    natDegree_X_sub_C ξ₀, hlin _ _ (inv_ne_zero hαA), natDegree_X_sub_C x₀, _, _, _, _, hG', hμA,
    hH', hνB, Or.inl ⟨P, r, hdeg, rfl, rfl, rfl, rfl⟩⟩

/-- **The first normal form from one fibre** (Zieve–Müller, proof of Ritt's second theorem).
Over an algebraically closed field with `char L = 0` or `char L > mn`, let `G ∘ A = H ∘ B` with
`deg G = deg B = m`, `deg A = deg H = n` coprime and `> 1`. If for some `c` the polynomial
`H - c` has a single root, and `G - c` has a root `y₀` of multiplicity prime to `n` while all its
other roots have multiplicity divisible by `n`, then `(G, A, H, B)` is in Ritt normal form. -/
theorem isRittSolution_of_card_roots_eq_one [IsAlgClosed L] [DecidableEq L] {m n : ℕ}
    (hn : 1 < n) (hm : 1 < m) (hcop : Nat.Coprime n m) {G A H B : L[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hcomp : G.comp A = H.comp B) (hchar : ringChar L = 0 ∨ m * n < ringChar L) {c : L}
    (hX : (H - C c).roots.toFinset.card = 1) {y₀ : L} (hy₀ : y₀ ∈ (G - C c).roots.toFinset)
    (hcop₀ : Nat.Coprime ((G - C c).rootMultiplicity y₀) n)
    (hdiv : ∀ y ∈ (G - C c).roots.toFinset, y ≠ y₀ → n ∣ (G - C c).rootMultiplicity y) :
    IsRittSolution m n G A H B := by
  have hG0 : 0 < G.natDegree := by omega
  have hA0 : 0 < A.natDegree := by omega
  have hB0 : 0 < B.natDegree := by omega
  have hH0 : 0 < H.natDegree := by omega
  have hfd : (G.comp A).natDegree = m * n := by rw [natDegree_comp, hG, hA]
  have hfact : ((G.comp A).natDegree.factorial : L) ≠ 0 :=
    factorial_ne_zero_of_ringChar (hfd ▸ hchar)
  obtain ⟨hlcm, hgcd⟩ := lcm_and_gcd_of_comp_eq hA0 hB0 hG0 (by rw [hA, hH])
    (by rw [hA, hB]; exact hcop) hcomp hfact c
  -- `H - c = α_H (x - x₀)ⁿ`
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1 hX
  have hHx : (H - C c).rootMultiplicity x₀ = n := by
    have := sum_rootMultiplicity_eq_natDegree (H - C c)
    rwa [hx₀, Finset.sum_singleton, natDegree_sub_C, hH] at this
  obtain ⟨αH, hαH, hHe⟩ := exists_eq_C_mul_X_sub_C_pow (sub_C_ne_zero_of_natDegree_pos hH0 c)
    (by rw [hHx, natDegree_sub_C, hH])
  rw [natDegree_sub_C, hH] at hHe
  -- `A - y₀ = α_A (x - ξ₀)ⁿ`
  set r := (G - C c).rootMultiplicity y₀
  have hy₀r : (G - C c).IsRoot y₀ := isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy₀)
  have hx₀r : (H - C c).IsRoot x₀ :=
    isRoot_of_mem_roots (Multiset.mem_toFinset.1 (hx₀ ▸ Finset.mem_singleton_self x₀))
  have hr : 0 < r := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hG0 c)).2 hy₀r
  have h1 := hgcd y₀ x₀ hy₀r hx₀r
  rw [hHx, hcop₀] at h1
  obtain ⟨ξ₀, hξ₀⟩ := Finset.card_eq_one.1 h1
  obtain ⟨hξ₀f, hAξ, hBξ⟩ := Finset.mem_filter.1 (hξ₀ ▸ Finset.mem_singleton_self ξ₀)
  have he := hlcm ξ₀ (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hξ₀f))
  rw [rootMultiplicity_comp_sub_C (sub_C_ne_zero_of_natDegree_pos hG0 c) hA0, hAξ, hBξ, hHx,
    hcop₀.lcm_eq_mul] at he
  have heA : (A - C y₀).rootMultiplicity ξ₀ = n := Nat.eq_of_mul_eq_mul_left hr he
  obtain ⟨αA, hαA, hAe⟩ := exists_eq_C_mul_X_sub_C_pow (sub_C_ne_zero_of_natDegree_pos hA0 y₀)
    (by rw [heA, natDegree_sub_C, hA])
  rw [natDegree_sub_C, hA] at hAe
  obtain ⟨S, hSm, hGe⟩ := exists_eq_C_mul_X_sub_C_pow_mul_pow hdiv
  exact isRittSolution_of_eq_C_mul_pow (by omega) hG hA0 hcomp hαH hαA
    (leadingCoeff_ne_zero.2 (sub_C_ne_zero_of_natDegree_pos hG0 c)) hSm hHe hAe hGe

/-- Over an algebraically closed field, a polynomial whose roots have multiplicity at most `2`
is `α · ∏_{simple} (x - ξ) · (∏_{double} (x - ξ))²`. -/
theorem eq_C_mul_prod_mul_prod_sq [IsAlgClosed L] [DecidableEq L] {F : L[X]}
    (h : ∀ ξ ∈ F.roots.toFinset, F.rootMultiplicity ξ ≤ 2) :
    F = C F.leadingCoeff * (∏ ξ ∈ F.roots.toFinset.filter (F.rootMultiplicity · = 1), (X - C ξ)) *
      (∏ ξ ∈ F.roots.toFinset.filter (¬ F.rootMultiplicity · = 1), (X - C ξ)) ^ 2 := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := L) (p := F))]
  rw [prod_multiset_root_eq_finset_root, mul_assoc, ← Finset.prod_pow,
    ← Finset.prod_filter_mul_prod_filter_not F.roots.toFinset (F.rootMultiplicity · = 1)]
  congr 2
  · exact Finset.prod_congr rfl fun ξ hξ ↦ by rw [(Finset.mem_filter.1 hξ).2, pow_one]
  · refine Finset.prod_congr rfl fun ξ hξ ↦ ?_
    obtain ⟨hξ, h1⟩ := Finset.mem_filter.1 hξ
    have hpos : 0 < F.rootMultiplicity ξ := by
      rw [← count_roots]
      exact Multiset.count_pos.2 (Multiset.mem_toFinset.1 hξ)
    have := h ξ hξ
    rw [show F.rootMultiplicity ξ = 2 by omega]

/-- Over an algebraically closed field, if the roots of `F` have multiplicity at most `2`, then
`deg F + #simple roots = 2 · #roots`. -/
theorem natDegree_add_card_filter_eq [IsAlgClosed L] [DecidableEq L] {F : L[X]}
    (h : ∀ ξ ∈ F.roots.toFinset, F.rootMultiplicity ξ ≤ 2) :
    F.natDegree + (F.roots.toFinset.filter (F.rootMultiplicity · = 1)).card =
      2 * F.roots.toFinset.card := by
  rw [← sum_rootMultiplicity_eq_natDegree,
    ← Finset.sum_filter_add_sum_filter_not F.roots.toFinset (F.rootMultiplicity · = 1),
    ← Finset.card_filter_add_card_filter_not (s := F.roots.toFinset) (F.rootMultiplicity · = 1),
    Finset.sum_congr rfl fun ξ hξ ↦ (Finset.mem_filter.1 hξ).2,
    Finset.sum_congr rfl fun ξ hξ ↦ (show F.rootMultiplicity ξ = 2 by
      obtain ⟨hξ, h1⟩ := Finset.mem_filter.1 hξ
      have hpos : 0 < F.rootMultiplicity ξ := by
        rw [← count_roots]
        exact Multiset.count_pos.2 (Multiset.mem_toFinset.1 hξ)
      have := h ξ hξ
      omega)]
  simp only [Finset.sum_const, smul_eq_mul]
  ring

/-- A polynomial `h` of positive degree is `ℓ ∘ h₀` with `ℓ` linear, `h₀` monic and
`h₀(0) = 0`, namely `h₀ = c⁻¹ (h - h(0))` for the leading coefficient `c` of `h`. -/
theorem normalize_comp_eq {h : L[X]} (hh : 0 < h.natDegree) :
    (C h.leadingCoeff⁻¹ * (h - C (h.coeff 0))).Monic ∧
      (C h.leadingCoeff⁻¹ * (h - C (h.coeff 0))).coeff 0 = 0 ∧
      (C h.leadingCoeff⁻¹ * (h - C (h.coeff 0))).natDegree = h.natDegree ∧
      (C h.leadingCoeff * X + C (h.coeff 0)).comp
        (C h.leadingCoeff⁻¹ * (h - C (h.coeff 0))) = h := by
  have hc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hh)
  refine ⟨?_, by simp, by rw [natDegree_C_mul (inv_ne_zero hc), natDegree_sub_C], ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sub_C_of_pos hh,
      inv_mul_cancel₀ hc]
  · rw [add_comp, mul_comp, C_comp, X_comp, C_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc,
      C_1, one_mul, sub_add_cancel]

/-- **Uniqueness of the right factor up to a linear map.** If `g ∘ h = g' ∘ h'` with
`deg h = deg h' > 0` and `deg g ≠ 0` in `L`, then `h' = ℓ ∘ h` for a linear `ℓ`. -/
theorem exists_linear_of_comp_eq_comp {g h g' h' : L[X]} (hg : (g.natDegree : L) ≠ 0)
    (hh : 0 < h.natDegree) (hdeg : h'.natDegree = h.natDegree) (heq : g.comp h = g'.comp h') :
    ∃ ℓ : L[X], ℓ.natDegree = 1 ∧ h' = ℓ.comp h := by
  have hh' : 0 < h'.natDegree := hdeg ▸ hh
  have hgd : g.natDegree ≠ 0 := fun h0 ↦ hg (by rw [h0, Nat.cast_zero])
  have hgd' : g'.natDegree = g.natDegree := by
    have := congrArg natDegree heq
    rw [natDegree_comp, natDegree_comp, hdeg] at this
    exact (Nat.eq_of_mul_eq_mul_right hh this).symm
  set f := g.comp h
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [natDegree_comp]; exact Nat.mul_pos (Nat.pos_of_ne_zero hgd) hh)
  obtain ⟨m₀, c₀, d₀, e₀⟩ := normalize_comp_eq hh
  obtain ⟨m₀', c₀', d₀', e₀'⟩ := normalize_comp_eq hh'
  set ℓh := C h.leadingCoeff * X + C (h.coeff 0)
  set ℓh' := C h'.leadingCoeff * X + C (h'.coeff 0)
  set h₀ := C h.leadingCoeff⁻¹ * (h - C (h.coeff 0))
  set h₀' := C h'.leadingCoeff⁻¹ * (h' - C (h'.coeff 0))
  have hnd : ∀ {q k : L[X]} {k₀ : L[X]}, k₀.Monic → 0 < k₀.natDegree → (C f.leadingCoeff⁻¹ * f =
      (C f.leadingCoeff⁻¹ * q).comp k₀) → (C f.leadingCoeff⁻¹ * q).Monic := by
    intro q k k₀ hk₀ hk₀d e
    have := congrArg leadingCoeff e
    rwa [leadingCoeff_comp hk₀d.ne', hk₀.leadingCoeff, one_pow, mul_one, leadingCoeff_mul,
      leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hf0), eq_comm] at this
  have e1 : C f.leadingCoeff⁻¹ * f = (C f.leadingCoeff⁻¹ * g.comp ℓh).comp h₀ := by
    rw [mul_comp, C_comp, comp_assoc, e₀]
  have e2 : C f.leadingCoeff⁻¹ * f = (C f.leadingCoeff⁻¹ * g'.comp ℓh').comp h₀' := by
    rw [mul_comp, C_comp, comp_assoc, e₀', heq]
  have hlin : ∀ k : L[X], 0 < k.natDegree → (C k.leadingCoeff * X + C (k.coeff 0)).natDegree = 1 :=
    fun k hk ↦ natDegree_linear (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hk))
  have N1 : IsNormalDecomposition (C f.leadingCoeff⁻¹ * f) g.natDegree
      (C f.leadingCoeff⁻¹ * g.comp ℓh) h₀ := isNormalDecomposition_iff.2
    ⟨hnd (k := h) m₀ (d₀ ▸ hh) e1, m₀, by
      rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hf0)), natDegree_comp, hlin h hh,
        mul_one], c₀, e1⟩
  have N2 : IsNormalDecomposition (C f.leadingCoeff⁻¹ * f) g.natDegree
      (C f.leadingCoeff⁻¹ * g'.comp ℓh') h₀' := isNormalDecomposition_iff.2
    ⟨hnd (k := h') m₀' (d₀' ▸ hh') e2, m₀', by
      rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hf0)), natDegree_comp,
        hlin h' hh', mul_one, hgd'], c₀', e2⟩
  have hh₀ := (N1.unique (isUnit_iff_ne_zero.2 hg) N2).2
  have hc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hh)
  refine ⟨ℓh'.comp (C h.leadingCoeff⁻¹ * (X - C (h.coeff 0))), ?_, ?_⟩
  · rw [natDegree_comp, hlin h' hh', natDegree_C_mul (inv_ne_zero hc), natDegree_X_sub_C]
  · rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp]
    exact (e₀'.symm.trans (congrArg ℓh'.comp hh₀.symm))

/-- **The second normal form from a Dickson composite.** Let `G ∘ A = H ∘ B` with
`deg G = deg B = m`, `deg A = deg H = n`, `m, n ≠ 0` in `L`. If
`G ∘ A = α D_{mn}(x + b, a) + e` with `α ≠ 0`, then `(G, A, H, B)` is in Ritt normal form. -/
theorem isRittSolution_of_comp_eq_dickson {m n : ℕ} (hn : 1 < n) (hm : 1 < m)
    {G A H B : L[X]} (hG : G.natDegree = m) (hB : B.natDegree = m) (hA : A.natDegree = n)
    (hH : H.natDegree = n) (hcomp : G.comp A = H.comp B) (hmL : (m : L) ≠ 0) (hnL : (n : L) ≠ 0)
    {α e a b : L} (hα : α ≠ 0)
    (hf : G.comp A = C α * (dickson 1 a (m * n)).comp (X + C b) + C e) :
    IsRittSolution m n G A H B := by
  set Λ : L[X] := C α * X + C e
  have hΛ : Λ.natDegree = 1 := natDegree_linear hα
  have hDn : (dickson 1 a n).natDegree = n :=
    (isMonicOfDegree_dickson_one a (by omega)).natDegree_eq
  have hDm : (dickson 1 a m).natDegree = m :=
    (isMonicOfDegree_dickson_one a (by omega)).natDegree_eq
  have hDmn : (dickson 1 (a ^ n) m).natDegree = m :=
    (isMonicOfDegree_dickson_one _ (by omega)).natDegree_eq
  have hDnm : (dickson 1 (a ^ m) n).natDegree = n :=
    (isMonicOfDegree_dickson_one _ (by omega)).natDegree_eq
  have hΛc : ∀ p : L[X], Λ.comp p = C α * p + C e := fun p ↦ by
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp]
  have hf₁ : G.comp A = (Λ.comp (dickson 1 (a ^ n) m)).comp ((dickson 1 a n).comp (X + C b)) := by
    rw [hf, comp_assoc, ← comp_assoc (dickson 1 (a ^ n) m), ← dickson_one_mul, hΛc]
  have hf₂ : H.comp B = (Λ.comp (dickson 1 (a ^ m) n)).comp ((dickson 1 a m).comp (X + C b)) := by
    rw [← hcomp, hf, comp_assoc, ← comp_assoc (dickson 1 (a ^ m) n), ← dickson_one_mul,
      Nat.mul_comm n m, hΛc]
  have hdeg : ∀ (k : ℕ) (q : L[X]), q.natDegree = k → (q.comp (X + C b)).natDegree = k :=
    fun k q hq ↦ by rw [natDegree_comp, natDegree_X_add_C, mul_one, hq]
  obtain ⟨ℓA, hℓA, hAe⟩ := exists_linear_of_comp_eq_comp
    (by rwa [natDegree_comp, hΛ, one_mul, hDmn]) (by rw [hdeg n _ hDn]; omega)
    (by rw [hdeg n _ hDn, hA]) hf₁.symm
  obtain ⟨ℓB, hℓB, hBe⟩ := exists_linear_of_comp_eq_comp
    (by rwa [natDegree_comp, hΛ, one_mul, hDnm]) (by rw [hdeg m _ hDm]; omega)
    (by rw [hdeg m _ hDm, hB]) hf₂.symm
  obtain ⟨μ, hμ, -, hμℓ⟩ := exists_comp_eq_X_of_natDegree_eq_one hℓA
  obtain ⟨ν, hν, -, hνℓ⟩ := exists_comp_eq_X_of_natDegree_eq_one hℓB
  have hμA : μ.comp A = (dickson 1 a n).comp (X + C b) := by
    rw [hAe, ← comp_assoc, hμℓ, X_comp]
  have hνB : ν.comp B = (dickson 1 a m).comp (X + C b) := by
    rw [hBe, ← comp_assoc, hνℓ, X_comp]
  have hG' : G = Λ.comp ((dickson 1 (a ^ n) m).comp μ) :=
    comp_right_cancel (by rw [hf₁, comp_assoc, comp_assoc, comp_assoc, hμA]) (by omega)
  have hH' : H = Λ.comp ((dickson 1 (a ^ m) n).comp ν) :=
    comp_right_cancel (by rw [hf₂, comp_assoc, comp_assoc, comp_assoc, hνB]) (by omega)
  rw [isRittSolution_iff]
  exact ⟨Λ, X + C b, μ, ν, hΛ, natDegree_X_add_C b, hμ, hν, _, _, _, _, hG', hμA, hH', hνB,
    Or.inr ⟨a, rfl, rfl, rfl, rfl⟩⟩

/-- **Two critical values with multiplicities at most `2` give a Dickson polynomial**
(Zieve–Müller, proof of Ritt's second theorem, third case). Over an algebraically closed field
with `char L = 0` or `char L > mn`, let `G ∘ A = H ∘ B` with `deg G = deg B = m`,
`deg A = deg H = n` coprime and `> 1`. If `G ∘ A` has exactly two critical values and over each
of them the roots of `G - c` and `H - c` have multiplicity at most `2`, then
`G ∘ A = α D_{mn}(x + b, a) + e` with `α ≠ 0`. -/
theorem exists_dickson_of_card_critical_eq_two [IsAlgClosed L] [DecidableEq L] {m n : ℕ}
    (hn : 1 < n) (hm : 1 < m) (hcop : Nat.Coprime n m) {G A H B : L[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hcomp : G.comp A = H.comp B) (hchar : ringChar L = 0 ∨ m * n < ringChar L)
    (h2 : ((derivative (G.comp A)).roots.toFinset.image (G.comp A).eval).card = 2)
    (hle : ∀ c ∈ (derivative (G.comp A)).roots.toFinset.image (G.comp A).eval,
      (∀ x ∈ (H - C c).roots.toFinset, (H - C (H.eval x)).rootMultiplicity x ≤ 2) ∧
        ∀ y ∈ (G - C c).roots.toFinset, (G - C (G.eval y)).rootMultiplicity y ≤ 2) :
    ∃ α e a b : L, α ≠ 0 ∧ G.comp A = C α * (dickson 1 a (m * n)).comp (X + C b) + C e := by
  have hG0 : 0 < G.natDegree := by omega
  have hA0 : 0 < A.natDegree := by omega
  have hB0 : 0 < B.natDegree := by omega
  have hH0 : 0 < H.natDegree := by omega
  set f := G.comp A with hf_def
  set S := (derivative f).roots.toFinset.image f.eval
  have hfd : f.natDegree = m * n := by rw [hf_def, natDegree_comp, hG, hA]
  have hmn : 1 < m * n := one_lt_mul_of_le_of_lt hm.le hn
  have hf0 : 0 < f.natDegree := by omega
  have hchf : ringChar L = 0 ∨ f.natDegree < ringChar L := hfd ▸ hchar
  have hd : derivative f ≠ 0 := fun h0 ↦ by
    have := natDegree_derivative_of_ringChar hf0 hchf
    rw [h0, natDegree_zero] at this
    omega
  have hfact : (f.natDegree.factorial : L) ≠ 0 := factorial_ne_zero_of_ringChar hchf
  have h2L : (2 : L) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_ringChar hchar (k := 2) (by omega) (by omega)
  -- multiplicities at most `2` over the critical values
  have hdvd2 : ∀ k : ℕ, 0 < k → k ≤ 2 → k ∣ 2 := fun k h0 h2 ↦ by
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · exact one_dvd 2
    · exact dvd_rfl
  have hmult : ∀ c ∈ S, ∀ ξ ∈ (f - C c).roots.toFinset, (f - C c).rootMultiplicity ξ ≤ 2 := by
    intro c hc ξ hξ
    have hfξ := (mem_roots_sub_C_iff hf0).1 hξ
    rw [(lcm_and_gcd_of_comp_eq hA0 hB0 hG0 (by rw [hA, hH]) (by rw [hA, hB]; exact hcop) hcomp
      hfact c).1 ξ (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hξ))]
    have hy : A.eval ξ ∈ (G - C c).roots.toFinset := by
      rwa [mem_roots_sub_C_iff hG0, ← eval_comp]
    have hx : B.eval ξ ∈ (H - C c).roots.toFinset := by
      rwa [mem_roots_sub_C_iff hH0, ← eval_comp, ← hcomp]
    have h1 := (hle c hc).2 _ hy
    have h1' := (hle c hc).1 _ hx
    rw [(mem_roots_sub_C_iff hG0).1 hy] at h1
    rw [(mem_roots_sub_C_iff hH0).1 hx] at h1'
    have p1 := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hG0 c)).2
      (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy))
    have p1' := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hH0 c)).2
      (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))
    exact Nat.le_of_dvd two_pos (Nat.lcm_dvd (hdvd2 _ p1 h1) (hdvd2 _ p1' h1'))
  -- exactly two simple points over the two critical values
  obtain ⟨c₁, c₂, hne, hS⟩ := Finset.card_eq_two.1 h2
  have hc₁ : c₁ ∈ S := hS ▸ Finset.mem_insert_self c₁ {c₂}
  have hc₂ : c₂ ∈ S := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
  have hRH := sum_natDegree_sub_card_roots hf0 hchf (S := S) fun t ht ↦
    Finset.mem_image.2 ⟨t, Multiset.mem_toFinset.2 ((mem_roots hd).2 ht), rfl⟩
  rw [hS, Finset.sum_pair hne] at hRH
  have hN₁ := natDegree_add_card_filter_eq (hmult c₁ hc₁)
  have hN₂ := natDegree_add_card_filter_eq (hmult c₂ hc₂)
  rw [natDegree_sub_C] at hN₁ hN₂
  set T₁ := (f - C c₁).roots.toFinset.filter ((f - C c₁).rootMultiplicity · = 1)
  set T₂ := (f - C c₂).roots.toFinset.filter ((f - C c₂).rootMultiplicity · = 1)
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.2 fun ξ h₁ h₂ ↦ hne
    (((mem_roots_sub_C_iff hf0).1 (Finset.mem_filter.1 h₁).1).symm.trans
      ((mem_roots_sub_C_iff hf0).1 (Finset.mem_filter.1 h₂).1))
  have hcard : (T₁ ∪ T₂).card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  obtain ⟨η₁, η₂, hη, hU⟩ := Finset.card_eq_two.1 hcard
  -- the Pell-type equation
  set Q := (∏ ξ ∈ (f - C c₁).roots.toFinset.filter (¬ (f - C c₁).rootMultiplicity · = 1),
      (X - C ξ)) * ∏ ξ ∈ (f - C c₂).roots.toFinset.filter (¬ (f - C c₂).rootMultiplicity · = 1),
      (X - C ξ)
  have hQm : Q.Monic := (monic_prod_of_monic _ _ fun ξ _ ↦ monic_X_sub_C ξ).mul
    (monic_prod_of_monic _ _ fun ξ _ ↦ monic_X_sub_C ξ)
  have key : (f - C c₁) * (f - C c₂) =
      C (f.leadingCoeff ^ 2) * ((X - C η₁) * (X - C η₂)) * Q ^ 2 := by
    rw [eq_C_mul_prod_mul_prod_sq (hmult c₁ hc₁), eq_C_mul_prod_mul_prod_sq (hmult c₂ hc₂),
      leadingCoeff_sub_C_of_pos hf0, leadingCoeff_sub_C_of_pos hf0,
      show (X - C η₁) * (X - C η₂) = ∏ ξ ∈ T₁ ∪ T₂, (X - C ξ) by rw [hU, Finset.prod_pair hη],
      Finset.prod_union hdisj, C_pow]
    ring
  set e := (c₁ + c₂) / 2
  have he : 2 * e = c₁ + c₂ := mul_div_cancel₀ _ h2L
  obtain ⟨d, hd⟩ : ∃ d, d = c₁ - e := ⟨_, rfl⟩
  have hc₁' : c₁ = e + d := by rw [hd]; ring
  have hc₂' : c₂ = e - d := by rw [hd]; linear_combination -he
  have hd0 : d ≠ 0 := fun h0 ↦ hne (by rw [hc₁', hc₂', h0, add_zero, sub_zero])
  have hu : (f - C e) ^ 2 - C (d ^ 2) = (f - C c₁) * (f - C c₂) := by
    rw [hc₁', hc₂', C_add, C_sub, C_pow]
    ring
  have hud : (f - C e).natDegree = m * n := by rw [natDegree_sub_C, hfd]
  have hQd : Q.natDegree ≤ (f - C e).natDegree - 1 := by
    have h := congrArg natDegree key
    rw [natDegree_mul (sub_C_ne_zero_of_natDegree_pos hf0 _)
      (sub_C_ne_zero_of_natDegree_pos hf0 _), natDegree_sub_C, natDegree_sub_C, mul_assoc,
      natDegree_C_mul (pow_ne_zero 2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hf0))),
      ((monic_X_sub_C η₁).mul (monic_X_sub_C η₂)).natDegree_mul (hQm.pow 2), natDegree_pow,
      (monic_X_sub_C η₁).natDegree_mul (monic_X_sub_C η₂), natDegree_X_sub_C,
      natDegree_X_sub_C] at h
    rw [natDegree_sub_C]
    omega
  obtain ⟨α, a, b, hα, hue⟩ := exists_dickson_of_sq_sub_C_eq h2L (by rw [hud]; omega) hd0 hη hQd
    (by rw [hu, key])
  rw [hud] at hue
  exact ⟨α, e, a, b, hα, by rw [← hue, sub_add_cancel]⟩

end Polynomial

end POLY
