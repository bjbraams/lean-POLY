/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittSecondCases
public import POLY.Composition.RittWildBasic

/-!
# Ritt's second theorem: a totally ramified fibre

Let `L` be algebraically closed of arbitrary characteristic and `G ∘ A = H ∘ B` with
`deg G = deg B = m`, `deg A = deg H = n` coprime and `A' ≠ 0`. If for some `c` the polynomial
`H - c` has a single root, so `H - c = α (x - x₀)ⁿ`, then `(G, A, H, B)` has the first Ritt normal
form. Over `c` every multiplicity of `(H - c) ∘ B` is divisible by `n`, so for each root `y` of
`G - c` of multiplicity `r` the multiplicities of `A - y` are divisible by `n / gcd(n, r)`. By
`POLY.Polynomial.eq_of_dvd_rootMultiplicity` this happens with `n ∤ r` for at most one `y₀`; then
`gcd(r(y₀), n) = gcd(m, n) = 1`, so `A - y₀ = α' (x - ξ₀)ⁿ` and `G - c = α'' (x - y₀)^r Sⁿ`.

## Main results

* `POLY.Polynomial.dvd_rootMultiplicity_mul_of_sub_C_eq`: multiplicities over a fibre of the
  form `H - c = α Wⁿ`.
* `POLY.Polynomial.isRittSolution_of_card_roots_sub_C_eq_one`: the first normal form.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, proof of Lemma 20, pp. 45–49.
* M. E. Zieve and P. Müller, *On Ritt's polynomial decomposition theorems*, arXiv:0807.3578
  (2008), Appendix.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- **Multiplicities over a power fibre.** Let `G ∘ A = H ∘ B` with `G`, `A` nonconstant. If
`H - c = α Wⁿ` with `α ≠ 0`, then for every `ξ`, `n` divides `r · e`, where `r` is the
multiplicity of `A(ξ)` as a root of `G - c` and `e` that of `ξ` as a root of `A - A(ξ)`. -/
theorem dvd_rootMultiplicity_mul_of_sub_C_eq {n : ℕ} {G A H B W : L[X]}
    (hA0 : 0 < A.natDegree) (hG0 : 0 < G.natDegree) (hcomp : G.comp A = H.comp B) {c α : L}
    (hα : α ≠ 0) (hHe : H - C c = C α * W ^ n) (ξ : L) :
    n ∣ (G - C c).rootMultiplicity (A.eval ξ) * (A - C (A.eval ξ)).rootMultiplicity ξ := by
  rw [← rootMultiplicity_comp_sub_C (sub_C_ne_zero_of_natDegree_pos hG0 c) hA0 ξ]
  have e : G.comp A - C c = C α * (W.comp B) ^ n := by
    rw [hcomp, ← C_comp (a := c) (p := B), ← sub_comp, hHe, mul_comp, C_comp, pow_comp]
  classical
  rw [e, ← count_roots, roots_C_mul _ hα, roots_pow, Multiset.count_nsmul]
  exact dvd_mul_right _ _

/-- A nonconstant polynomial over an algebraically closed field has a root. -/
theorem roots_toFinset_nonempty [IsAlgClosed L] [DecidableEq L] {F : L[X]}
    (hF : 0 < F.natDegree) : F.roots.toFinset.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have := sum_rootMultiplicity_eq_natDegree F
  rw [h, Finset.sum_empty] at this
  omega

/-- **The first normal form from a totally ramified fibre**, in arbitrary characteristic. Let
`L` be algebraically closed, `G ∘ A = H ∘ B` with `deg G = deg B = m > 0`, `deg A = deg H = n > 0`
coprime and `A' ≠ 0`. If `H - c` has a single root for some `c`, then `(G, A, H, B)` is in Ritt
normal form. -/
theorem isRittSolution_of_card_roots_sub_C_eq_one [IsAlgClosed L] [DecidableEq L] {m n : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hcop : Nat.Coprime n m) {G A H B : L[X]} (hG : G.natDegree = m)
    (hA : A.natDegree = n) (hH : H.natDegree = n) (hA' : derivative A ≠ 0)
    (hcomp : G.comp A = H.comp B) {c : L} (hX : (H - C c).roots.toFinset.card = 1) :
    IsRittSolution m n G A H B := by
  have hG0 : 0 < G.natDegree := by omega
  have hA0 : 0 < A.natDegree := by omega
  have hH0 : 0 < H.natDegree := by omega
  -- `H - c = α_H (x - x₀)ⁿ`
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1 hX
  have hHx : (H - C c).rootMultiplicity x₀ = n := by
    have := sum_rootMultiplicity_eq_natDegree (H - C c)
    rwa [hx₀, Finset.sum_singleton, natDegree_sub_C, hH] at this
  obtain ⟨αH, hαH, hHe⟩ := exists_eq_C_mul_X_sub_C_pow (sub_C_ne_zero_of_natDegree_pos hH0 c)
    (by rw [hHx, natDegree_sub_C, hH])
  rw [natDegree_sub_C, hH] at hHe
  have hdvd : ∀ y, ∀ ξ ∈ (A - C y).roots.toFinset,
      n ∣ (G - C c).rootMultiplicity y * (A - C y).rootMultiplicity ξ := fun y ξ hξ ↦ by
    have := dvd_rootMultiplicity_mul_of_sub_C_eq hA0 hG0 hcomp hαH hHe ξ
    rwa [(mem_roots_sub_C_iff hA0).1 hξ] at this
  -- at most one root of `G - c` has multiplicity not divisible by `n`
  have hk : ∀ y, ¬ n ∣ (G - C c).rootMultiplicity y →
      2 ≤ n / Nat.gcd n ((G - C c).rootMultiplicity y) ∧ ∀ ξ ∈ (A - C y).roots.toFinset,
        n / Nat.gcd n ((G - C c).rootMultiplicity y) ∣ (A - C y).rootMultiplicity ξ := by
    intro y hy
    refine ⟨?_, fun ξ hξ ↦ div_gcd_dvd_of_dvd_mul hn (hdvd y ξ hξ)⟩
    have hg : 0 < Nat.gcd n ((G - C c).rootMultiplicity y) := Nat.gcd_pos_of_pos_left _ hn
    have h1 : n / Nat.gcd n ((G - C c).rootMultiplicity y) ≠ 1 := fun h ↦ hy (by
      have : n = Nat.gcd n ((G - C c).rootMultiplicity y) :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left n _)).symm.trans (by rw [h, one_mul])
      exact Nat.dvd_trans (dvd_of_eq this) (Nat.gcd_dvd_right _ _))
    have h0 : n / Nat.gcd n ((G - C c).rootMultiplicity y) ≠ 0 :=
      (Nat.div_pos (Nat.gcd_le_left _ hn) hg).ne'
    exact (Nat.two_le_iff _).2 ⟨h0, h1⟩
  have huniq : ∀ y₁ y₂, ¬ n ∣ (G - C c).rootMultiplicity y₁ →
      ¬ n ∣ (G - C c).rootMultiplicity y₂ → y₁ = y₂ := fun y₁ y₂ h₁ h₂ ↦
    eq_of_dvd_rootMultiplicity hA' (hk y₁ h₁).1 (hk y₂ h₂).1 (hk y₁ h₁).2 (hk y₂ h₂).2
  obtain ⟨y₀, hy₀, hdiv⟩ : ∃ y₀ ∈ (G - C c).roots.toFinset, ∀ y ∈ (G - C c).roots.toFinset,
      y ≠ y₀ → n ∣ (G - C c).rootMultiplicity y := by
    by_cases hex : ∃ y₀ ∈ (G - C c).roots.toFinset, ¬ n ∣ (G - C c).rootMultiplicity y₀
    · obtain ⟨y₀, hy₀, hnd⟩ := hex
      exact ⟨y₀, hy₀, fun y _ hne ↦ by_contra fun h ↦ hne (huniq y y₀ h hnd)⟩
    · push Not at hex
      obtain ⟨y₀, hy₀⟩ := roots_toFinset_nonempty (F := G - C c) (by rwa [natDegree_sub_C])
      exact ⟨y₀, hy₀, fun y hy _ ↦ hex y hy⟩
  -- `gcd(r(y₀), n) = gcd(m, n) = 1`
  have hcop₀ : Nat.Coprime ((G - C c).rootMultiplicity y₀) n := by
    have hsum := sum_rootMultiplicity_eq_natDegree (G - C c)
    rw [← Finset.add_sum_erase _ _ hy₀, natDegree_sub_C, hG] at hsum
    obtain ⟨q, hq⟩ : n ∣ ∑ y ∈ (G - C c).roots.toFinset.erase y₀, (G - C c).rootMultiplicity y :=
      Finset.dvd_sum fun y hy ↦ hdiv y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
    rw [hq] at hsum
    rw [← Nat.coprime_add_mul_left_left _ n q, hsum]
    exact hcop.symm
  -- `A - y₀ = α_A (x - ξ₀)ⁿ`
  have hcard := mul_card_roots_le_of_dvd fun ξ hξ ↦ hcop₀.symm.dvd_of_dvd_mul_left (hdvd y₀ ξ hξ)
  rw [natDegree_sub_C, hA] at hcard
  have hne := roots_toFinset_nonempty (F := A - C y₀) (by rwa [natDegree_sub_C])
  obtain ⟨ξ₀, hξ₀⟩ := Finset.card_eq_one.1 (le_antisymm
    (Nat.le_of_mul_le_mul_left (by rwa [mul_one]) hn) hne.card_pos)
  have hAx : (A - C y₀).rootMultiplicity ξ₀ = n := by
    have := sum_rootMultiplicity_eq_natDegree (A - C y₀)
    rwa [hξ₀, Finset.sum_singleton, natDegree_sub_C, hA] at this
  obtain ⟨αA, hαA, hAe⟩ := exists_eq_C_mul_X_sub_C_pow (sub_C_ne_zero_of_natDegree_pos hA0 y₀)
    (by rw [hAx, natDegree_sub_C, hA])
  rw [natDegree_sub_C, hA] at hAe
  obtain ⟨S, hSm, hGe⟩ := exists_eq_C_mul_X_sub_C_pow_mul_pow hdiv
  exact isRittSolution_of_eq_C_mul_pow hn hG hA0 hcomp hαH hαA
    (leadingCoeff_ne_zero.2 (sub_C_ne_zero_of_natDegree_pos hG0 c)) hSm hHe hAe hGe

end Polynomial

end POLY
