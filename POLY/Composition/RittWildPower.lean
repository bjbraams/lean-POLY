/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildLiftFirst

import POLY.Composition.Descent

/-!
# Ritt's second theorem: reduction of a power fibre

Let `L` be algebraically closed of arbitrary characteristic, `G ∘ A = H ∘ B` with
`deg G = deg B = m`, `deg A = deg H = n` coprime and `G' ≠ 0 ≠ H'`, and suppose
`H - c = κ W^q` for a prime `q` (Schinzel, proof of Lemma 20, pp. 45–49). Then `q ≠ 0` in `L`,
and over `c` every multiplicity of `(H - c) ∘ B` is divisible by `q`. For a root `y` of `G - c`
of multiplicity prime to `q`, all multiplicities of `A - y` are divisible by `q`; by
`POLY.Polynomial.eq_of_dvd_rootMultiplicity` there is exactly one such `y₀` (there is one since
`q ∤ m`). Hence

* `G - c = α_G (y - y₀)^s S^q` and `A - y₀ = α V^q`;
* `(W ∘ B)^q = κ⁻¹ α_G α^s (V^s S(A))^q`, so `W ∘ B = Ĝ ∘ V` with
  `Ĝ(u) = β u^s S(α u^q + y₀)`, and `G(α u^q + y₀) = κ Ĝ(u)^q + c`.

This is an equation of the same kind with degrees `m` and `n / q`.

## Main results

* `POLY.Polynomial.exists_eq_C_mul_pow_of_dvd_rootMultiplicity`: a polynomial whose root
  multiplicities are all divisible by `q` is a constant times a `q`-th power.
* `POLY.Polynomial.exists_reduction_of_sub_C_eq_pow`: the reduced equation.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, proof of Lemma 20, pp. 45–49.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- Over an algebraically closed field, if all roots of `F` have multiplicity divisible by `q`,
then `F = α V^q` with `V` monic and `α` the leading coefficient of `F`. -/
theorem exists_eq_C_mul_pow_of_dvd_rootMultiplicity [IsAlgClosed L] [DecidableEq L] {F : L[X]}
    {q : ℕ} (h : ∀ t ∈ F.roots.toFinset, q ∣ F.rootMultiplicity t) :
    ∃ V : L[X], V.Monic ∧ F = C F.leadingCoeff * V ^ q := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset F.roots.toFinset
  obtain ⟨V, hV, hFe⟩ := exists_eq_C_mul_X_sub_C_pow_mul_pow (n := q) (y₀ := y)
    fun t ht _ ↦ h t ht
  have h0 : F.rootMultiplicity y = 0 := by
    rw [← count_roots, Multiset.count_eq_zero]
    exact fun h ↦ hy (Multiset.mem_toFinset.2 h)
  rw [h0, pow_zero, mul_one] at hFe
  exact ⟨V, hV, hFe⟩

/-- The degree of a power fibre: if `H - c = κ W^q` with `deg H = n > 0`, then `κ ≠ 0` and
`n = q deg W`. -/
theorem natDegree_eq_mul_of_sub_C_eq {H W : L[X]} {n q : ℕ} (hH : H.natDegree = n) (hn : 0 < n)
    {c κ : L} (hW : H - C c = C κ * W ^ q) : κ ≠ 0 ∧ n = q * W.natDegree := by
  have hκ : κ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, sub_eq_zero] at hW
    rw [hW, natDegree_C] at hH
    omega
  refine ⟨hκ, ?_⟩
  have := congrArg natDegree hW
  rwa [natDegree_sub_C, hH, natDegree_C_mul hκ, natDegree_pow] at this

/-- The derivative of a power fibre: if `H - c = κ W^q`, then `H' = κ q W^{q-1} W'`. -/
theorem derivative_eq_of_sub_C_eq {H W : L[X]} {q : ℕ} {c κ : L}
    (hW : H - C c = C κ * W ^ q) :
    derivative H = C κ * (C (q : L) * W ^ (q - 1) * derivative W) := by
  have : derivative (H - C c) = derivative H := by rw [derivative_sub, derivative_C, sub_zero]
  rw [← this, hW, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow]

/-- If `P ≠ 0` and `Q` is nonconstant, then `P ∘ Q ≠ 0`. -/
theorem comp_ne_zero_of_natDegree_pos {P Q : L[X]} (hP : P ≠ 0) (hQ : 0 < Q.natDegree) :
    P.comp Q ≠ 0 := by
  rw [Ne, comp_eq_zero_iff, not_or, not_and_or]
  exact ⟨hP, Or.inr fun h ↦ by rw [h, natDegree_C] at hQ; exact lt_irrefl 0 hQ⟩

/-- **The reduced equation of a power fibre** (Schinzel, proof of Lemma 20, pp. 45–46). Let `L`
be algebraically closed, `G ∘ A = H ∘ B` with `deg G = deg B = m`, `deg A = deg H = n` coprime and
`G' ≠ 0 ≠ H'`, and `H - c = κ W^q` with `q` prime. Then `q ≠ 0` in `L`, `κ ≠ 0`, and there are
`α ≠ 0`, `y₀` and `Ĝ`, `V` with `deg Ĝ = m`, `deg V = deg W = n / q`, `Ĝ' ≠ 0 ≠ W'`,
`A = α V^q + y₀`, `G(α u^q + y₀) = κ Ĝ(u)^q + c` and `Ĝ ∘ V = W ∘ B`. -/
theorem exists_reduction_of_sub_C_eq_pow [IsAlgClosed L] {m n q : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {G A H B : L[X]} (hG : G.natDegree = m) (hB : B.natDegree = m)
    (hA : A.natDegree = n) (hH : H.natDegree = n) (hG' : derivative G ≠ 0)
    (hH' : derivative H ≠ 0) (hcomp : G.comp A = H.comp B) (hq : q.Prime) {c κ : L}
    {W : L[X]} (hW : H - C c = C κ * W ^ q) :
    (q : L) ≠ 0 ∧ κ ≠ 0 ∧ ∃ (α y₀ : L) (Ĝ V : L[X]), α ≠ 0 ∧ Ĝ.natDegree = m ∧
      V.natDegree = n / q ∧ W.natDegree = n / q ∧ derivative Ĝ ≠ 0 ∧ derivative W ≠ 0 ∧
      A = (C α * X ^ q + C y₀).comp V ∧
      G.comp (C α * X ^ q + C y₀) = (C κ * X ^ q + C c).comp Ĝ ∧ Ĝ.comp V = W.comp B := by
  classical
  have hG0 : 0 < G.natDegree := by omega
  have hA0 : 0 < A.natDegree := by omega
  have hB0 : 0 < B.natDegree := by omega
  obtain ⟨hκ, hnq⟩ := natDegree_eq_mul_of_sub_C_eq hH hn hW
  have hq2 := hq.two_le
  have hWd : W.natDegree = n / q := by rw [hnq, Nat.mul_div_cancel_left _ hq.pos]
  -- `q ≠ 0` in `L` and `W' ≠ 0`
  have hHd := derivative_eq_of_sub_C_eq hW
  have hqL : (q : L) ≠ 0 := fun h0 ↦ hH' (by rw [hHd, h0, C_0, zero_mul, zero_mul, mul_zero])
  have hW' : derivative W ≠ 0 := fun h0 ↦ hH' (by rw [hHd, h0, mul_zero, mul_zero])
  have hA' : derivative A ≠ 0 :=
    derivative_ne_zero_of_comp_eq hB0 (by rw [hA, hB]; exact hcop.symm) hH' hcomp
  have hB' : derivative B ≠ 0 :=
    derivative_ne_zero_of_comp_eq hA0 (by rw [hA, hB]; exact hcop) hG' hcomp.symm
  -- the multiplicities over `c`
  have hdvd : ∀ y, ¬ q ∣ (G - C c).rootMultiplicity y →
      ∀ ξ ∈ (A - C y).roots.toFinset, q ∣ (A - C y).rootMultiplicity ξ := fun y hy ξ hξ ↦ by
    have := dvd_rootMultiplicity_mul_of_sub_C_eq hA0 hG0 hcomp hκ hW ξ
    rw [(mem_roots_sub_C_iff hA0).1 hξ] at this
    exact ((Nat.Prime.dvd_mul hq).1 this).resolve_left hy
  obtain ⟨y₀, hy₀, hnd, hdiv⟩ : ∃ y₀ ∈ (G - C c).roots.toFinset,
      ¬ q ∣ (G - C c).rootMultiplicity y₀ ∧
        ∀ y ∈ (G - C c).roots.toFinset, y ≠ y₀ → q ∣ (G - C c).rootMultiplicity y := by
    by_cases hex : ∃ y₀ ∈ (G - C c).roots.toFinset, ¬ q ∣ (G - C c).rootMultiplicity y₀
    · obtain ⟨y₀, hy₀, hnd⟩ := hex
      exact ⟨y₀, hy₀, hnd, fun y _ hne ↦ by_contra fun h ↦
        hne (eq_of_dvd_rootMultiplicity hA' hq2 hq2 (hdvd y h) (hdvd y₀ hnd))⟩
    · push Not at hex
      have hqm : q ∣ m := by
        rw [← hG, ← natDegree_sub_C (a := c), ← sum_rootMultiplicity_eq_natDegree]
        exact Finset.dvd_sum hex
      have := Nat.dvd_gcd hqm ⟨_, hnq⟩
      rw [hcop.gcd_eq_one, Nat.dvd_one] at this
      omega
  -- the factorizations of `G - c` and `A - y₀`
  obtain ⟨S, hSm, hGe⟩ := exists_eq_C_mul_X_sub_C_pow_mul_pow hdiv
  obtain ⟨V, hVm, hAe⟩ := exists_eq_C_mul_pow_of_dvd_rootMultiplicity (hdvd y₀ hnd)
  set s := (G - C c).rootMultiplicity y₀
  set αG := (G - C c).leadingCoeff
  set α := (A - C y₀).leadingCoeff
  have hαG : αG ≠ 0 := leadingCoeff_ne_zero.2 (sub_C_ne_zero_of_natDegree_pos hG0 c)
  have hα : α ≠ 0 := leadingCoeff_ne_zero.2 (sub_C_ne_zero_of_natDegree_pos hA0 y₀)
  set ℓ : L[X] := C α * X ^ q + C y₀
  have hAV : A = ℓ.comp V := by
    rw [add_comp, mul_comp, C_comp, C_comp, X_pow_comp, ← hAe, sub_add_cancel]
  -- `(W ∘ B)^q = κ⁻¹ α_G α^s (V^s S(A))^q`
  set U := V ^ s * S.comp A
  have hU : U ≠ 0 := mul_ne_zero (pow_ne_zero _ hVm.ne_zero)
    (comp_ne_zero_of_natDegree_pos hSm.ne_zero hA0)
  have hkey : (W.comp B) ^ q = C (κ⁻¹ * (αG * α ^ s)) * U ^ q := by
    have e : C κ * (W.comp B) ^ q = C (αG * α ^ s) * U ^ q := by
      calc C κ * (W.comp B) ^ q = (H - C c).comp B := by rw [hW, mul_comp, C_comp, pow_comp]
        _ = (G - C c).comp A := by rw [sub_comp, sub_comp, hcomp, C_comp, C_comp]
        _ = C αG * (A - C y₀) ^ s * (S.comp A) ^ q := by
            conv_lhs => rw [hGe]
            rw [mul_comp, mul_comp, C_comp, pow_comp, pow_comp, sub_comp, X_comp, C_comp]
        _ = _ := by rw [hAe, mul_pow, C_mul, C_pow, ← pow_mul, mul_comm q s, pow_mul]; ring
    rw [C_mul, mul_assoc, ← e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  obtain ⟨β, hβ, hWB⟩ := exists_eq_C_mul_of_pow_eq hq.ne_zero
    (mul_ne_zero (inv_ne_zero hκ) (mul_ne_zero hαG (pow_ne_zero s hα))) hkey
  have hβq : κ * β ^ q = αG * α ^ s := by
    have h1 : C (β ^ q) * U ^ q = C (κ⁻¹ * (αG * α ^ s)) * U ^ q := by
      rw [← hkey, hWB, mul_pow (C β) U, C_pow]
    have h2 := C_injective (mul_right_cancel₀ (pow_ne_zero q hU) h1)
    rw [h2, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  -- the reduced equation
  set Ĝ : L[X] := C β * (X ^ s * S.comp ℓ)
  have hred : Ĝ.comp V = W.comp B := by
    rw [hWB, mul_comp, C_comp, mul_comp, X_pow_comp, comp_assoc, ← hAV]
  have hℓ : ℓ.natDegree = q := by
    rw [natDegree_add_C, natDegree_C_mul hα, natDegree_X_pow]
  have hGd : (G - C c).natDegree = s + q * S.natDegree := by
    conv_lhs => rw [hGe]
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.2 hαG) (pow_ne_zero _ (X_sub_C_ne_zero y₀)))
      (pow_ne_zero _ hSm.ne_zero), natDegree_C_mul hαG, natDegree_pow, natDegree_X_sub_C,
      mul_one, natDegree_pow]
  have hĜd : Ĝ.natDegree = m := by
    rw [natDegree_C_mul hβ, natDegree_mul (pow_ne_zero _ X_ne_zero)
      (comp_ne_zero_of_natDegree_pos hSm.ne_zero (by omega)), natDegree_X_pow, natDegree_comp,
      hℓ, ← hG, ← natDegree_sub_C (p := G) (a := c), hGd, mul_comm]
  have hVd : V.natDegree = n / q := by
    have := congrArg natDegree hAe
    rw [natDegree_sub_C, hA, natDegree_C_mul hα, natDegree_pow] at this
    rw [this, Nat.mul_div_cancel_left _ hq.pos]
  have hĜ' : derivative Ĝ ≠ 0 := by
    intro h0
    have h1 : derivative (W.comp B) = 0 := by rw [← hred, derivative_comp, h0, zero_comp, mul_zero]
    rw [derivative_comp] at h1
    exact mul_ne_zero hB' (comp_ne_zero_of_natDegree_pos hW' hB0) h1
  have hGℓ : G.comp ℓ = (C κ * X ^ q + C c).comp Ĝ := by
    have e : G = (G - C c) + C c := by rw [sub_add_cancel]
    rw [e, add_comp, hGe]
    simp only [add_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp]
    have hℓy : ℓ - C y₀ = C α * X ^ q := by rw [add_sub_cancel_right]
    have hC : C κ * C β ^ q = C αG * C α ^ s := by rw [← C_pow, ← C_pow, ← C_mul, ← C_mul, hβq]
    rw [hℓy]
    simp only [Ĝ]
    linear_combination (-(X ^ (q * s) * (S.comp ℓ) ^ q)) * hC
  exact ⟨hqL, hκ, α, y₀, Ĝ, V, hα, hĜd, hVd, hWd, hĜ', hW', hAV, hGℓ, hred⟩

/-- **Transfer of the normal form from the reduced equation** (Schinzel, proof of Lemma 20,
pp. 46–49). In the situation of `POLY.Polynomial.exists_reduction_of_sub_C_eq_pow`, where
`H = κ W^q + c`, `A = α V^q + y₀`, `G(α u^q + y₀) = κ Ĝ(u)^q + c` and `Ĝ ∘ V = W ∘ B`, if
`(Ĝ, V, W, B)` or `(W, B, Ĝ, V)` is in Ritt normal form, then `(G, A, H, B)` or `(H, B, G, A)`
is. In the first normal form for `(Ĝ, V, W, B)` with `W = ℓ ∘ x^N ∘ ν`, a translation part of
`ℓ` forces `q = N = 2` and Dickson polynomials of degree `4`; in the Dickson case a nonzero
translation forces `q = 2` (Schinzel, Lemma 5). -/
theorem isRittSolution_or_of_reduction [IsAlgClosed L] {m n q : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {G A H B Ĝ V W : L[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hG' : derivative G ≠ 0) (hH' : derivative H ≠ 0) (hcomp : G.comp A = H.comp B)
    (hq : q.Prime) (hqL : (q : L) ≠ 0) {c κ α y₀ : L} (hκ : κ ≠ 0) (hα : α ≠ 0)
    (hĜd : Ĝ.natDegree = m) (hVd : V.natDegree = n / q) (hWd : W.natDegree = n / q)
    (hĜ' : derivative Ĝ ≠ 0) (hW' : derivative W ≠ 0) (hHW : H = (C κ * X ^ q + C c).comp W)
    (hAV : A = (C α * X ^ q + C y₀).comp V)
    (hGĜ : G.comp (C α * X ^ q + C y₀) = (C κ * X ^ q + C c).comp Ĝ)
    (hred : Ĝ.comp V = W.comp B)
    (hR : IsRittSolution m (n / q) Ĝ V W B ∨ IsRittSolution (n / q) m W B Ĝ V) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
  have h : RittReduction m n q G A H B Ĝ V W c κ α y₀ := ⟨hm, hn, hcop, hG, hB, hA, hH, hG', hH',
    hcomp, hq, hqL, hκ, hα, hĜd, hVd, hWd, hĜ', hW', hHW, hAV, hGĜ, hred⟩
  rcases hR with hR | hR
  · obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, hĜe, hVe, hWe, -, hcase⟩ :=
      isRittSolution_iff.1 hR
    rcases hcase with ⟨P, r, hr, rfl, rfl, rfl, -⟩ | ⟨a, rfl, rfl, rfl, -⟩
    · exact h.of_first hl₁ hμ hl₂ hν hr hĜe hVe hWe
    · exact h.of_dickson hl₁ hμ hl₂ hĜe hVe hWe
  · obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, hWe, -, hĜe, hVe, hcase⟩ :=
      isRittSolution_iff.1 hR
    rcases hcase with ⟨P, r, -, -, -, rfl, -⟩ | ⟨a, rfl, -, rfl, rfl⟩
    · obtain ⟨hc₁, hl₁e⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₁
      set c₁ := l₁.coeff 1
      set d := l₁.coeff 0
      refine h.of_sub_C_eq hν hc₁ (w := d) ?_
      rw [hĜe, hl₁e, add_comp, mul_comp, C_comp, X_comp, C_comp, add_sub_cancel_right,
        X_pow_comp]
    · exact h.of_dickson hl₁ hν hl₂ hĜe hVe hWe

/-- **The reduction step for a power fibre** (Schinzel, proof of Lemma 20, pp. 45–49). Let `L`
be algebraically closed, `G ∘ A = H ∘ B` with `deg G = deg B = m`, `deg A = deg H = n` coprime and
`G' ≠ 0 ≠ H'`, and suppose `H - c = κ W^q` for a prime `q`. If the conclusion of Ritt's second
theorem (`POLY.Polynomial.isRittSolution_or_of_comp_eq`) holds for the degrees `m` and `n / q`,
then it holds for `(G, A, H, B)`. -/
theorem isRittSolution_or_of_sub_C_eq_pow [IsAlgClosed L] {m n q : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hcop : Nat.Coprime m n) {G A H B : L[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hG' : derivative G ≠ 0) (hH' : derivative H ≠ 0) (hcomp : G.comp A = H.comp B)
    (hq : q.Prime) {c κ : L} {W : L[X]} (hW : H - C c = C κ * W ^ q)
    (ih : ∀ G₁ A₁ H₁ B₁ : L[X], G₁.natDegree = m → B₁.natDegree = m → A₁.natDegree = n / q →
      H₁.natDegree = n / q → derivative G₁ ≠ 0 → derivative H₁ ≠ 0 → G₁.comp A₁ = H₁.comp B₁ →
      IsRittSolution m (n / q) G₁ A₁ H₁ B₁ ∨ IsRittSolution (n / q) m H₁ B₁ G₁ A₁) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
  obtain ⟨hqL, hκ, α, y₀, Ĝ, V, hα, hĜd, hVd, hWd, hĜ', hW', hAV, hGĜ, hred⟩ :=
    exists_reduction_of_sub_C_eq_pow hm hn hcop hG hB hA hH hG' hH' hcomp hq hW
  have hHW : H = (C κ * X ^ q + C c).comp W := by
    rw [add_comp, mul_comp, C_comp, C_comp, X_pow_comp, ← hW, sub_add_cancel]
  exact isRittSolution_or_of_reduction hm hn hcop hG hB hA hH hG' hH' hcomp hq hqL hκ hα hĜd hVd
    hWd hĜ' hW' hHW hAV hGĜ hred (ih Ĝ V W B hĜd hB hVd hWd hĜ' hW' hred)

end Polynomial

end POLY
