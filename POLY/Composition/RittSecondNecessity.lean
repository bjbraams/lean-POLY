/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittSecondCases
public import POLY.Composition.RittWild

/-!
# Ritt's second theorem: necessity

Let `F` be a field, `m > n > 1` coprime, and `G, A, H, B ∈ F[x]` with `deg G = deg B = m`,
`deg A = deg H = n` and `G' ≠ 0 ≠ H'`. If `G ∘ A = H ∘ B`, then `(G, A, H, B)` is in Ritt normal
form (`POLY.Polynomial.IsRittSolution`).

Over an algebraically closed field with `char F = 0` or `char F > mn` the proof follows
Zieve–Müller: Abhyankar's lemma for the fibre product (`POLY.Polynomial.lcm_and_gcd_of_comp_eq`)
and the Riemann–Hurwitz formula give the counting data `POLY.RittCountData`, whose trichotomy
(`POLY.RittCountData.trichotomy`) yields either a fibre of the shape of the first normal form or
two critical values with multiplicities at most `2`, hence a Dickson polynomial. The case
`0 < char F ≤ mn` follows from the characteristic-free argument of Zannier and Schinzel
(`POLY.Polynomial.isRittSolution_or_of_comp_eq`). The general case descends from an algebraic
closure.

## Main results

* `POLY.Polynomial.IsRittSolution.of_comp_eq_of_isAlgClosed_of_ringChar`: the tame case over an
  algebraically closed field.
* `POLY.Polynomial.IsRittSolution.of_comp_eq_of_isAlgClosed`: necessity over an algebraically
  closed field.
* `POLY.Polynomial.isRittSolution_of_map`: descent of the normal form along a homomorphism of
  fields.
* `POLY.Polynomial.IsRittSolution.of_comp_eq`: necessity.
* `POLY.Polynomial.ritt_second`: Ritt's second theorem.

## References

* M. E. Zieve and P. Müller, *On Ritt's polynomial decomposition theorems*, arXiv:0807.3578
  (2008), Appendix.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 8, p. 24, and Lemma 2, pp. 25–27.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F]

/-- **Ritt's second theorem, necessity, tame case** (Zieve–Müller, Appendix). Let `F` be
algebraically closed with `char F = 0` or `char F > mn`, `m > n > 1` coprime and
`G, A, H, B ∈ F[x]` with `deg G = deg B = m` and `deg A = deg H = n`. If `G ∘ A = H ∘ B`, then
`(G, A, H, B)` is in Ritt normal form. -/
theorem IsRittSolution.of_comp_eq_of_isAlgClosed_of_ringChar [IsAlgClosed F] {m n : ℕ}
    (hmn : n < m) (hn : 1 < n) (hcop : Nat.Coprime m n) {G A H B : F[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hchar : ringChar F = 0 ∨ m * n < ringChar F) (h : G.comp A = H.comp B) :
    IsRittSolution m n G A H B := by
  classical
  have hm : 1 < m := by omega
  have hG0 : 0 < G.natDegree := by omega
  have hH0 : 0 < H.natDegree := by omega
  have D := rittCountData_of_comp_eq hn hm hcop.symm hG hB hA hH h hchar
  rcases D.trichotomy with ⟨c, -, h1, y₀, hy₀, hcop₀, hdiv⟩ | ⟨c, hc, h1, x₀, hx₀, -, hdiv⟩ |
    ⟨h2, hle⟩
  · rw [(mem_roots_sub_C_iff hG0).1 hy₀] at hcop₀
    refine isRittSolution_of_card_roots_eq_one hn hm hcop.symm hG hB hA hH h hchar h1 hy₀ hcop₀
      fun y hy hne ↦ ?_
    have := hdiv y hy hne
    rwa [(mem_roots_sub_C_iff hG0).1 hy] at this
  · -- a single root of `G - c` forces a single root of `H - c`
    have hX : (H - C c).roots.toFinset.card = 1 := by
      refine Finset.card_eq_one.2 ⟨x₀, Finset.eq_singleton_iff_unique_mem.2 ⟨hx₀,
        fun x hx ↦ by_contra fun hne ↦ ?_⟩⟩
      have hd := hdiv x hx hne
      have hpos := D.pos_a _ hc x hx
      have hle := Finset.single_le_sum (f := fun x ↦ (H - C (H.eval x)).rootMultiplicity x)
        (fun _ _ ↦ Nat.zero_le _) hx
      rw [D.sum_a _ hc] at hle
      have := Nat.le_of_dvd hpos hd
      omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.1 h1
    have hy₀m : y₀ ∈ (G - C c).roots.toFinset := hy₀ ▸ Finset.mem_singleton_self y₀
    have hb := D.sum_b _ hc
    rw [hy₀, Finset.sum_singleton] at hb
    rw [(mem_roots_sub_C_iff hG0).1 hy₀m] at hb
    refine isRittSolution_of_card_roots_eq_one hn hm hcop.symm hG hB hA hH h hchar hX hy₀m
      (by rw [hb]; exact hcop) fun y hy hne ↦ ?_
    rw [hy₀, Finset.mem_singleton] at hy
    exact absurd hy hne
  · obtain ⟨α, e, a, b, hα, hf⟩ := exists_dickson_of_card_critical_eq_two hn hm hcop.symm hG hB
      hA hH h hchar h2 hle
    exact isRittSolution_of_comp_eq_dickson hn hm hG hB hA hH h
      (natCast_ne_zero_of_ringChar hchar (by omega) (Nat.le_mul_of_pos_right m (by omega)))
      (natCast_ne_zero_of_ringChar hchar (by omega) (Nat.le_mul_of_pos_left n (by omega))) hα hf

/-- **Ritt's second theorem, necessity, wild case.** Over an algebraically closed field `F` with
`0 < char F ≤ mn`, under the hypotheses of
`POLY.Polynomial.IsRittSolution.of_comp_eq_of_isAlgClosed`, `(G, A, H, B)` is in Ritt normal
form. Here the ramification may be wild, and the counting argument of the tame case does not
apply; the proof is the characteristic-free argument of Zannier and Schinzel (Theorem 8, p. 24,
and Lemmas 3–20, pp. 27–49), `POLY.Polynomial.isRittSolution_or_of_comp_eq`, which does not use
the bound on the characteristic. -/
theorem IsRittSolution.of_comp_eq_of_isAlgClosed_of_ringChar_le [IsAlgClosed F] {m n : ℕ}
    (hmn : n < m) (hn : 1 < n) (hcop : Nat.Coprime m n) {G A H B : F[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hG' : derivative G ≠ 0) (hH' : derivative H ≠ 0) (_hp : 0 < ringChar F)
    (_hpmn : ringChar F ≤ m * n) (h : G.comp A = H.comp B) :
    IsRittSolution m n G A H B := by
  rcases isRittSolution_or_of_comp_eq (by omega) (by omega) hcop hG hB hA hH hG' hH' h with h' | h'
  · exact h'
  · exact h'.of_swap (by omega) hmn hH

/-- **Ritt's second theorem, necessity, over an algebraically closed field** (Schinzel,
Theorem 8, p. 24; Zieve–Müller, Appendix). Let `F` be algebraically closed, `m > n > 1`
coprime and `G, A, H, B ∈ F[x]` with `deg G = deg B = m`, `deg A = deg H = n` and
`G' ≠ 0 ≠ H'`. If `G ∘ A = H ∘ B`, then `(G, A, H, B)` is in Ritt normal form. The tame case
`char F = 0` or `char F > mn` is
`POLY.Polynomial.IsRittSolution.of_comp_eq_of_isAlgClosed_of_ringChar`. -/
theorem IsRittSolution.of_comp_eq_of_isAlgClosed [IsAlgClosed F] {m n : ℕ} (hmn : n < m)
    (hn : 1 < n) (hcop : Nat.Coprime m n) {G A H B : F[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hG' : derivative G ≠ 0) (hH' : derivative H ≠ 0) (h : G.comp A = H.comp B) :
    IsRittSolution m n G A H B := by
  by_cases hchar : ringChar F = 0 ∨ m * n < ringChar F
  · exact IsRittSolution.of_comp_eq_of_isAlgClosed_of_ringChar hmn hn hcop hG hB hA hH hchar h
  · push Not at hchar
    exact IsRittSolution.of_comp_eq_of_isAlgClosed_of_ringChar_le hmn hn hcop hG hB hA hH hG' hH'
      (Nat.pos_of_ne_zero hchar.1) hchar.2 h

/-- **Descent of the Ritt normal form** (Schinzel, Lemma 2, pp. 25–27). Let `φ : F →+* L` be a
homomorphism of fields, `m > n > 1`, and `G, A, H, B ∈ F[x]` with `deg B = m` and
`G' ≠ 0 ≠ H'`. If the images of `(G, A, H, B)` over `L` are in Ritt normal form, then
`(G, A, H, B)` is in Ritt normal form over `F`. -/
theorem isRittSolution_of_map {L : Type*} [Field L] (φ : F →+* L) {m n : ℕ} (hmn : n < m)
    (hn : 1 < n) {G A H B : F[X]} (hB : B.natDegree = m) (hG' : derivative G ≠ 0)
    (hH' : derivative H ≠ 0)
    (hL : IsRittSolution m n (G.map φ) (A.map φ) (H.map φ) (B.map φ)) :
    IsRittSolution m n G A H B := by
  have h : G.comp A = H.comp B := by
    apply Polynomial.map_injective φ φ.injective
    rw [Polynomial.map_comp, Polynomial.map_comp]
    exact hL.comp_eq
  rw [isRittSolution_iff] at hL
  obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, hGe, hAe, hHe, hBe, hcase⟩ := hL
  rcases hcase with ⟨P, r, -, -, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, -, rfl⟩
  · exact isRittSolution_of_map_of_X_pow φ (by omega) hn hB hH' h hl₁ hl₂ hμ hν hAe hHe hBe
  · exact isRittSolution_of_map_of_dickson φ (by omega) (by omega) hG' h hl₁ hl₂ hμ hν hGe hAe
      hBe

/-- **Ritt's second theorem, necessity** (Schinzel, Theorem 8, p. 24). Let `m > n > 1` be
coprime and `G, A, H, B ∈ F[x]` with `deg G = deg B = m`, `deg A = deg H = n` and
`G' ≠ 0 ≠ H'`. If `G ∘ A = H ∘ B`, then `(G, A, H, B)` is in Ritt normal form. The proof passes
to an algebraic closure (`POLY.Polynomial.IsRittSolution.of_comp_eq_of_isAlgClosed`) and
descends the normal form (`POLY.Polynomial.isRittSolution_of_map`). -/
theorem IsRittSolution.of_comp_eq {m n : ℕ} (hmn : n < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) {G A H B : F[X]} (hG : G.natDegree = m) (hB : B.natDegree = m)
    (hA : A.natDegree = n) (hH : H.natDegree = n) (hG' : derivative G ≠ 0)
    (hH' : derivative H ≠ 0) (h : G.comp A = H.comp B) : IsRittSolution m n G A H B := by
  set φ := algebraMap F (AlgebraicClosure F)
  refine isRittSolution_of_map φ hmn hn hB hG' hH' ?_
  exact IsRittSolution.of_comp_eq_of_isAlgClosed hmn hn hcop (G := G.map φ) (A := A.map φ)
    (H := H.map φ) (B := B.map φ) (by rwa [natDegree_map]) (by rwa [natDegree_map])
    (by rwa [natDegree_map]) (by rwa [natDegree_map])
    (by rw [derivative_map]; exact Polynomial.map_ne_zero hG')
    (by rw [derivative_map]; exact Polynomial.map_ne_zero hH')
    (by rw [← Polynomial.map_comp, ← Polynomial.map_comp, h])

/-- **Ritt's second theorem.** Let `m > n > 1` be coprime and `G, A, H, B ∈ F[x]` with
`deg G = deg B = m`, `deg A = deg H = n` and `G' ≠ 0 ≠ H'` (automatic in characteristic `0`).
Then `G ∘ A = H ∘ B` if and only if `(G, A, H, B)` is in Ritt normal form
(Schinzel, Theorem 8, p. 24). -/
theorem ritt_second {m n : ℕ} (hmn : n < m) (hn : 1 < n) (hcop : Nat.Coprime m n)
    {G A H B : F[X]} (hG : G.natDegree = m) (hB : B.natDegree = m) (hA : A.natDegree = n)
    (hH : H.natDegree = n) (hG' : derivative G ≠ 0) (hH' : derivative H ≠ 0) :
    G.comp A = H.comp B ↔ IsRittSolution m n G A H B :=
  ⟨IsRittSolution.of_comp_eq hmn hn hcop hG hB hA hH hG' hH', IsRittSolution.comp_eq⟩

end Polynomial

end POLY
