/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildDickson
public import POLY.Composition.RittWildGenus
public import POLY.Composition.RittWildPower

/-!
# Ritt's second theorem in arbitrary characteristic

Let `L` be algebraically closed of arbitrary characteristic, `m, n > 0` coprime, and
`G ∘ A = H ∘ B` with `deg G = deg B = m`, `deg A = deg H = n` and `G' ≠ 0 ≠ H'`. Then
`(G, A, H, B)` or `(H, B, G, A)` is in Ritt normal form. The proof follows Zannier's argument as
presented by Schinzel (§1.4, Lemmas 3–20), by strong induction on `m + n`:

* if `H - c` has a single root for some `c`, the first normal form follows directly
  (`POLY.Polynomial.isRittSolution_of_card_roots_sub_C_eq_one`), and similarly for `G`;
* if `H - λ = κ W^q` for a prime `q`, the problem reduces to one with degrees `m` and `n / q`
  (Schinzel, proof of Lemma 20), and similarly for `G`;
* otherwise the genus count for the curve `G(y) = H(x)` (Schinzel, Lemmas 7–19) shows that
  `G` and `H` are Dickson polynomials up to linear maps.

## Main results

* `POLY.Polynomial.IsRittSolution.of_swap`: for `n < m`, the normal form of `(H, B, G, A)` gives
  that of `(G, A, H, B)`.
* `POLY.Polynomial.isRittSolution_or_of_comp_eq`: Ritt's second theorem in arbitrary
  characteristic, in symmetric form.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 8, p. 24, and Lemmas 3–20, pp. 27–49.
* U. Zannier, *Ritt's second theorem in arbitrary characteristic*, J. reine angew. Math. 445
  (1993), 175–203.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- **Exchanging the two sides of a Ritt normal form.** Over an algebraically closed field, if
`(H, B, G, A)` is in Ritt normal form for the degrees `n < m` and `deg H = n > 0`, then
`(G, A, H, B)` is in Ritt normal form for the degrees `m, n`. In the first normal form the
polynomial `P` is then a constant `p`, and a choice of `c` with `cⁿ = p` absorbs it. -/
theorem IsRittSolution.of_swap [IsAlgClosed L] {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    {G A H B : L[X]} (hH : H.natDegree = n) (h : IsRittSolution n m H B G A) :
    IsRittSolution m n G A H B := by
  obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, hHe, hBe, hGe, hAe, hcase⟩ :=
    isRittSolution_iff.1 h
  rw [isRittSolution_iff]
  rcases hcase with ⟨P, r, hr, rfl, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
  · -- `P` is a nonzero constant
    have hP0 : P.natDegree = 0 := by
      by_contra h0
      have : m ≤ m * P.natDegree := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero h0)
      omega
    have hr' : r = n := by rw [hP0, mul_zero, add_zero] at hr; exact hr
    subst r
    rw [eq_C_of_natDegree_eq_zero hP0] at hHe hAe
    set p := P.coeff 0
    have hp : p ≠ 0 := by
      rintro hp0
      rw [hp0, map_zero, zero_pow (by omega), mul_zero, zero_comp, ← C_0, comp_C] at hHe
      rw [hHe, natDegree_C] at hH
      omega
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq p hn
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hc; exact hp hc.symm
    refine ⟨l₁, C c * l₂, ν, C (c ^ m) * μ, hl₁, by rw [natDegree_C_mul hc0, hl₂], hν,
      by rw [natDegree_C_mul (pow_ne_zero _ hc0), hμ], X ^ m * 1 ^ n, X ^ n, X ^ n,
      X ^ m * (1 : L[X]).comp (X ^ n), by rw [one_pow, mul_one]; exact hGe, ?_, ?_, ?_,
      Or.inl ⟨1, m, by rw [natDegree_one, mul_zero, add_zero], rfl, rfl, rfl, rfl⟩⟩
    · rw [hAe, mul_comp, X_pow_comp, X_pow_comp, C_comp, C_comp, mul_pow, ← C_pow, hc,
        mul_comm]
    · rw [hHe, ← C_pow, mul_comp, X_pow_comp, X_pow_comp, C_comp, mul_pow, ← C_pow, ← pow_mul,
        mul_comm m n, pow_mul, hc, mul_comm]
    · rw [mul_comp, C_comp, hBe, one_comp, mul_one, X_pow_comp, X_pow_comp, mul_pow, ← C_pow]
  · exact ⟨l₁, l₂, ν, μ, hl₁, hl₂, hν, hμ, _, _, _, _, hGe, hAe, hHe, hBe,
      Or.inr ⟨a, rfl, rfl, rfl, rfl⟩⟩

/-- **No power fibres: the genus count** (Schinzel, Lemmas 7–19, pp. 30–45). Let `L` be
algebraically closed, `G ∘ A = H ∘ B` with `deg G = deg B = m > 1`, `deg A = deg H = n > 1`
coprime and `G' ≠ 0 ≠ H'`. If no `G - c` and no `H - c` is a constant times a `q`-th power for a
prime `q`, then `G` and `H` are Dickson polynomials up to linear maps, and `(G, A, H, B)` is in
the second Ritt normal form. -/
theorem isRittSolution_or_of_forall_ne_pow [IsAlgClosed L] {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) {G A H B : L[X]} (hG : G.natDegree = m) (hB : B.natDegree = m)
    (hA : A.natDegree = n) (hH : H.natDegree = n) (hG' : derivative G ≠ 0)
    (hH' : derivative H ≠ 0) (hcomp : G.comp A = H.comp B)
    (hGp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → G - C c ≠ C κ * W ^ q)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
  obtain ⟨l₁, μ₁, μ₂, hl₁, hμ₁, hμ₂, hGe, hHe⟩ :
      ∃ l₁ μ₁ μ₂ : L[X], l₁.natDegree = 1 ∧ μ₁.natDegree = 1 ∧ μ₂.natDegree = 1 ∧
        G = l₁.comp ((dickson 1 1 m).comp μ₁) ∧ H = l₁.comp ((dickson 1 1 n).comp μ₂) := by
    rcases eq_dickson_or_eq_mul_pow_of_forall_ne_pow hm hn hcop hG hB hA hH hG' hH' hcomp hGp
      hHp with h | ⟨r, η, ξ, c, Q, P, hr, hchar, hQη, hPξ, hQ, hP, hGe, hHe⟩
    · exact h
    · exact eq_dickson_of_eq_mul_pow hm hn hcop hG hB hA hH hG' hH' hcomp hGp hHp hr hchar hQη
        hPξ hQ hP hGe hHe
  exact Or.inl (isRittSolution_of_eq_dickson hm hn hcop hB hA hG' hcomp hl₁ hμ₁ hμ₂ hGe hHe)

/-- The induction behind `POLY.Polynomial.isRittSolution_or_of_comp_eq`, on `N = m + n`. -/
private theorem isRittSolution_or_of_comp_eq_aux [IsAlgClosed L] (N : ℕ) :
    ∀ {m n : ℕ}, m + n = N → 0 < m → 0 < n → Nat.Coprime m n → ∀ {G A H B : L[X]},
      G.natDegree = m → B.natDegree = m → A.natDegree = n → H.natDegree = n →
      derivative G ≠ 0 → derivative H ≠ 0 → G.comp A = H.comp B →
      IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  -- the reduction step for a power fibre of `H`, for either orientation
  have hpow : ∀ {m n : ℕ}, m + n = N → 0 < m → 0 < n → Nat.Coprime m n → ∀ {G A H B : L[X]},
      G.natDegree = m → B.natDegree = m → A.natDegree = n → H.natDegree = n →
      derivative G ≠ 0 → derivative H ≠ 0 → G.comp A = H.comp B →
      (∃ (c κ : L) (W : L[X]) (q : ℕ), q.Prime ∧ H - C c = C κ * W ^ q) →
      IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
    intro m n hN hm hn hcop G A H B hG hB hA hH hG' hH' hcomp ⟨c, κ, W, q, hq, hW⟩
    obtain ⟨-, hnq⟩ := natDegree_eq_mul_of_sub_C_eq hH hn hW
    have hq2 := hq.two_le
    have hd : n / q = W.natDegree := by rw [hnq, Nat.mul_div_cancel_left _ hq.pos]
    have hW0 : 0 < W.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hnq; omega
    have hlt : W.natDegree < n := by rw [hnq]; nlinarith
    exact isRittSolution_or_of_sub_C_eq_pow hm hn hcop hG hB hA hH hG' hH' hcomp hq hW
      fun G₁ A₁ H₁ B₁ ↦ ih (m + n / q) (by omega) rfl hm (by omega)
        (hcop.coprime_div_right ⟨_, hnq⟩)
  intro m n hN hm hn hcop G A H B hG hB hA hH hG' hH' hcomp
  have hA' : derivative A ≠ 0 :=
    derivative_ne_zero_of_comp_eq (by omega) (by rw [hA, hB]; exact hcop.symm) hH' hcomp
  have hB' : derivative B ≠ 0 :=
    derivative_ne_zero_of_comp_eq (by omega) (by rw [hA, hB]; exact hcop) hG' hcomp.symm
  -- a totally ramified fibre
  by_cases hX : ∃ c, (H - C c).roots.toFinset.card = 1
  · obtain ⟨c, hc⟩ := hX
    exact Or.inl (isRittSolution_of_card_roots_sub_C_eq_one hn hm hcop.symm hG hA hH hA' hcomp hc)
  by_cases hY : ∃ c, (G - C c).roots.toFinset.card = 1
  · obtain ⟨c, hc⟩ := hY
    exact Or.inr (isRittSolution_of_card_roots_sub_C_eq_one hm hn hcop hH hB hG hB' hcomp.symm hc)
  -- a power fibre
  by_cases hHp : ∃ (c κ : L) (W : L[X]) (q : ℕ), q.Prime ∧ H - C c = C κ * W ^ q
  · exact hpow hN hm hn hcop hG hB hA hH hG' hH' hcomp hHp
  by_cases hGp : ∃ (c κ : L) (W : L[X]) (q : ℕ), q.Prime ∧ G - C c = C κ * W ^ q
  · exact (hpow (by omega) hn hm hcop.symm hH hA hB hG hH' hG' hcomp.symm hGp).symm
  -- no power fibres
  push Not at hX hY hHp hGp
  have hn1 : 1 < n := by
    by_contra h1
    exact hX 0 (card_roots_sub_C_eq_one (by omega) 0)
  have hm1 : 1 < m := by
    by_contra h1
    exact hY 0 (card_roots_sub_C_eq_one (by omega) 0)
  exact isRittSolution_or_of_forall_ne_pow hm1 hn1 hcop hG hB hA hH hG' hH' hcomp hGp hHp

/-- **Ritt's second theorem in arbitrary characteristic, symmetric form** (Zannier; Schinzel,
Theorem 8 and Lemma 20). Let `L` be algebraically closed, `m, n > 0` coprime, and
`G ∘ A = H ∘ B` with `deg G = deg B = m`, `deg A = deg H = n` and `G' ≠ 0 ≠ H'`. Then
`(G, A, H, B)` is in Ritt normal form for the degrees `m, n`, or `(H, B, G, A)` is for the
degrees `n, m`. -/
theorem isRittSolution_or_of_comp_eq [IsAlgClosed L] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {G A H B : L[X]} (hG : G.natDegree = m) (hB : B.natDegree = m)
    (hA : A.natDegree = n) (hH : H.natDegree = n) (hG' : derivative G ≠ 0)
    (hH' : derivative H ≠ 0) (hcomp : G.comp A = H.comp B) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A :=
  isRittSolution_or_of_comp_eq_aux (m + n) rfl hm hn hcop hG hB hA hH hG' hH' hcomp

end Polynomial

end POLY
