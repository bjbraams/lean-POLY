/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildFibre
public import POLY.Composition.RittSecondTame

/-!
# The genus count for `G(y) = H(x)` in arbitrary characteristic

Let `L` be algebraically closed and `G ∘ A = H ∘ B` with `deg G = deg B = m`, `deg A = deg H = n`
coprime and `G' ≠ 0 ≠ H'` (the data `POLY.Polynomial.RittEquation`). This file proves the local
ingredients of the count behind Schinzel's Lemma 11 (pp. 35–37), in terms of the
parametrization `t ↦ (A(t), B(t))` of the curve `G(y) = H(x)`.

For `H(x) = G(y)` let `S(x, y)` be the set of `t` with `A(t) = y` and `B(t) = x`, let `r` be the
multiplicity of `y` as a root of `G - G(y)` and `s` that of `x` as a root of `H - H(x)`. The
multiplicities of `B - x` at the points of `S(x, y)` add up to `r`, those of `A - y` add up to
`s`, and `S(x, y)` has at most `gcd(r, s)` points. A combinatorial bound controls the sum of
`r - gcd(r, s(x))` over the points `x` in the fibre of `H` over `G(y)`.

## Main definitions

* `POLY.Polynomial.RittEquation`: the hypotheses of Ritt's second theorem over a field.

## Main results

* `POLY.sub_one_le_sum_sub_gcd`: the combinatorial bound `r - 1 ≤ ∑ₓ (r - gcd(r, s(x)))`.
* `POLY.Polynomial.RittEquation.sum_rootMultiplicity_B`: `∑_{t ∈ S(x, y)} e_B(t) = r`.
* `POLY.Polynomial.RittEquation.card_filter_le_gcd`: at most `gcd(r, s)` points over `(x, y)`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemmas 7–11, pp. 30–39.
-/

public section

open Polynomial

namespace POLY

/-- **The combinatorial bound of the genus count** (Schinzel, proof of Lemma 11, p. 36). Let
`r > 0` and let `s` be a function on a finite set `X` such that no `d ≥ 2` divides all `s(x)`.
Then `∑_{x ∈ X} (r - gcd(r, s(x))) ≥ r - 1`, with an extra `1` if `r ∤ s(x)` for at least two
`x ∈ X`. -/
theorem sub_one_le_sum_sub_gcd {ι : Type*} (X : Finset ι) (s : ι → ℕ) {r : ℕ} (hr : 0 < r)
    (hpow : ∀ d, 2 ≤ d → ¬ ∀ x ∈ X, d ∣ s x) :
    r - 1 + (if 2 ≤ (X.filter fun x ↦ ¬ r ∣ s x).card then 1 else 0) ≤
      ∑ x ∈ X, (r - Nat.gcd r (s x)) := by
  classical
  set T := X.filter fun x ↦ ¬ r ∣ s x
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have hr1 : r = 1 := by omega
    subst hr1
    have hT : T.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ ↦ not_not.2 (one_dvd _)
    rw [hT]
    simp
  rcases Nat.lt_or_ge T.card 2 with hT2 | hT2
  · rw [ite_eq_right (show ¬ 2 ≤ T.card by omega), add_zero]
    rcases Nat.lt_or_ge T.card 1 with hT1 | hT1
    · exfalso
      refine hpow r hr2 fun x hx ↦ by_contra fun h ↦ ?_
      have : x ∈ T := Finset.mem_filter.2 ⟨hx, h⟩
      have := Finset.card_pos.2 ⟨x, this⟩
      omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1 (by omega : T.card = 1)
    have hx₀T : x₀ ∈ T := hx₀ ▸ Finset.mem_singleton_self x₀
    have hx₀X := (Finset.mem_filter.1 hx₀T).1
    -- `gcd(r, s(x₀))` divides every `s(x)`
    have hg : Nat.gcd r (s x₀) = 1 := by
      by_contra hne
      have hpos : 0 < Nat.gcd r (s x₀) := Nat.gcd_pos_of_pos_left _ hr
      refine hpow (Nat.gcd r (s x₀)) (by omega) fun x hx ↦ ?_
      by_cases hxx : x = x₀
      · rw [hxx]
        exact Nat.gcd_dvd_right _ _
      · have : x ∉ T := fun h ↦ hxx (Finset.mem_singleton.1 (hx₀ ▸ h))
        have hrx : r ∣ s x := by
          by_contra h'
          exact this (Finset.mem_filter.2 ⟨hx, h'⟩)
        exact (Nat.gcd_dvd_left _ _).trans hrx
    have := Finset.single_le_sum (f := fun x ↦ r - Nat.gcd r (s x)) (fun _ _ ↦ Nat.zero_le _)
      hx₀X
    simp only [hg] at this
    exact this
  · rw [ite_eq_left hT2]
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
    obtain ⟨hx₁X, hx₁r⟩ := Finset.mem_filter.1 hx₁
    obtain ⟨hx₂X, hx₂r⟩ := Finset.mem_filter.1 hx₂
    have h₁ := two_mul_gcd_le_of_not_dvd hr hx₁r
    have h₂ := two_mul_gcd_le_of_not_dvd hr hx₂r
    have hsub : ({x₁, x₂} : Finset ι) ⊆ X := Finset.insert_subset hx₁X
      (Finset.singleton_subset_iff.2 hx₂X)
    have := Finset.sum_le_sum_of_subset (f := fun x ↦ r - Nat.gcd r (s x)) hsub
    rw [Finset.sum_pair hne] at this
    omega

namespace Polynomial

variable {L : Type*} [Field L]

/-- The hypotheses of Ritt's second theorem: `m, n > 0` coprime and `G ∘ A = H ∘ B` with
`deg G = deg B = m`, `deg A = deg H = n` and `G' ≠ 0 ≠ H'`. -/
structure RittEquation (m n : ℕ) (G A H B : L[X]) : Prop where
  pos_m : 0 < m
  pos_n : 0 < n
  coprime : Nat.Coprime m n
  natDegree_G : G.natDegree = m
  natDegree_B : B.natDegree = m
  natDegree_A : A.natDegree = n
  natDegree_H : H.natDegree = n
  derivative_G : derivative G ≠ 0
  derivative_H : derivative H ≠ 0
  comp_eq : G.comp A = H.comp B

namespace RittEquation

variable {m n : ℕ} {G A H B : L[X]}

/-- The hypotheses are symmetric in the two sides. -/
theorem symm (h : RittEquation m n G A H B) : RittEquation n m H B G A where
  pos_m := h.pos_n
  pos_n := h.pos_m
  coprime := h.coprime.symm
  natDegree_G := h.natDegree_H
  natDegree_B := h.natDegree_A
  natDegree_A := h.natDegree_B
  natDegree_H := h.natDegree_G
  derivative_G := h.derivative_H
  derivative_H := h.derivative_G
  comp_eq := h.comp_eq.symm

/-- `deg G > 0`. -/
theorem natDegree_G_pos (h : RittEquation m n G A H B) : 0 < G.natDegree :=
  h.natDegree_G ▸ h.pos_m

/-- `deg A > 0`. -/
theorem natDegree_A_pos (h : RittEquation m n G A H B) : 0 < A.natDegree :=
  h.natDegree_A ▸ h.pos_n

/-- `deg B > 0`. -/
theorem natDegree_B_pos (h : RittEquation m n G A H B) : 0 < B.natDegree :=
  h.natDegree_B ▸ h.pos_m

/-- `deg H > 0`. -/
theorem natDegree_H_pos (h : RittEquation m n G A H B) : 0 < H.natDegree :=
  h.natDegree_H ▸ h.pos_n

/-- `A' ≠ 0`. -/
theorem derivative_A (h : RittEquation m n G A H B) : derivative A ≠ 0 :=
  derivative_ne_zero_of_comp_eq h.natDegree_B_pos
    (by rw [h.natDegree_A, h.natDegree_B]; exact h.coprime.symm) h.derivative_H h.comp_eq

/-- `B' ≠ 0`. -/
theorem derivative_B (h : RittEquation m n G A H B) : derivative B ≠ 0 :=
  h.symm.derivative_A

/-- The value of `G ∘ A` at `t`, through `H ∘ B`. -/
theorem eval_eq (h : RittEquation m n G A H B) (t : L) : G.eval (A.eval t) = H.eval (B.eval t) := by
  rw [← eval_comp, h.comp_eq, eval_comp]

/-- The points over `(x, y)`, described from either side. -/
theorem filter_roots_eq [DecidableEq L] (h : RittEquation m n G A H B) (x y : L) :
    (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x) =
      (B - C x).roots.toFinset.filter (fun t ↦ A.eval t = y) := by
  ext t
  simp only [Finset.mem_filter, mem_roots_sub_C_iff h.natDegree_A_pos,
    mem_roots_sub_C_iff h.natDegree_B_pos]
  tauto

/-- **The multiplicities of `B` over `(x, y)`** (Schinzel, Lemma 9 (iii)): for `H(x) = G(y)`,
`∑_{t ∈ S(x, y)} e_B(t) = r(y)`. -/
theorem sum_rootMultiplicity_B [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    {x y : L} (hxy : H.eval x = G.eval y) :
    ∑ t ∈ (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x), (B - C x).rootMultiplicity t =
      (G - C (G.eval y)).rootMultiplicity y := by
  rw [h.filter_roots_eq, ← hxy]
  exact sum_rootMultiplicity_filter_eq (by rw [h.natDegree_A, h.natDegree_B]; exact h.coprime.symm)
    (by rw [h.natDegree_G, h.natDegree_B]) h.natDegree_B_pos h.derivative_B h.comp_eq x y

/-- **The multiplicities of `A` over `(x, y)`**: for `H(x) = G(y)`,
`∑_{t ∈ S(x, y)} e_A(t) = s(x)`. -/
theorem sum_rootMultiplicity_A [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    {x y : L} (hxy : H.eval x = G.eval y) :
    ∑ t ∈ (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x), (A - C y).rootMultiplicity t =
      (H - C (H.eval x)).rootMultiplicity x := by
  rw [hxy]
  exact sum_rootMultiplicity_filter_eq (by rw [h.natDegree_A, h.natDegree_B]; exact h.coprime)
    (by rw [h.natDegree_H, h.natDegree_A]) h.natDegree_A_pos h.derivative_A h.comp_eq.symm y x

/-- **The pointwise relation** `r(y) e_A(t) = s(x) e_B(t)` for `A(t) = y`, `B(t) = x`: both are
the multiplicity of `t` as a root of `G ∘ A - G(y)`. -/
theorem rootMultiplicity_mul_eq (h : RittEquation m n G A H B) {x y t : L} (hy : A.eval t = y)
    (hx : B.eval t = x) :
    (G - C (G.eval y)).rootMultiplicity y * (A - C y).rootMultiplicity t =
      (H - C (H.eval x)).rootMultiplicity x * (B - C x).rootMultiplicity t := by
  have e1 := rootMultiplicity_comp_sub_C (sub_C_ne_zero_of_natDegree_pos h.natDegree_G_pos
    (G.eval y)) h.natDegree_A_pos t
  have e2 := rootMultiplicity_comp_sub_C (sub_C_ne_zero_of_natDegree_pos h.natDegree_H_pos
    (H.eval x)) h.natDegree_B_pos t
  rw [hy] at e1
  rw [hx] at e2
  rw [← e1, ← e2, h.comp_eq, ← hx, ← hy, h.eval_eq]

/-- **At most `gcd(r, s)` points over `(x, y)`** (Schinzel, Lemma 9 (iv)). -/
theorem card_filter_le_gcd [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    {x y : L} (hxy : H.eval x = G.eval y) :
    ((A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x)).card ≤
      Nat.gcd ((G - C (G.eval y)).rootMultiplicity y) ((H - C (H.eval x)).rootMultiplicity x) := by
  have hsum := h.sum_rootMultiplicity_B hxy
  set S := (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x)
  set r := (G - C (G.eval y)).rootMultiplicity y
  set s := (H - C (H.eval x)).rootMultiplicity x
  by_cases hS : S = ∅
  · rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
  have hr : 0 < r := by
    rw [← hsum]
    refine Finset.sum_pos (fun t ht ↦ ?_) ⟨t₀, ht₀⟩
    obtain ⟨-, hBt⟩ := Finset.mem_filter.1 ht
    rw [← count_roots]
    refine Multiset.count_pos.2 ((mem_roots (sub_C_ne_zero_of_natDegree_pos
      h.natDegree_B_pos x)).2 ?_)
    rw [IsRoot, eval_sub, eval_C, hBt, sub_self]
  have hdvd : ∀ t ∈ S, r / Nat.gcd r s ∣ (B - C x).rootMultiplicity t := fun t ht ↦ by
    obtain ⟨hAt, hBt⟩ := Finset.mem_filter.1 ht
    refine div_gcd_dvd_of_dvd_mul hr ⟨(A - C y).rootMultiplicity t, ?_⟩
    rw [h.rootMultiplicity_mul_eq ((mem_roots_sub_C_iff h.natDegree_A_pos).1 hAt) hBt]
  have hpos : ∀ t ∈ S, 0 < (B - C x).rootMultiplicity t := fun t ht ↦ by
    obtain ⟨-, hBt⟩ := Finset.mem_filter.1 ht
    rw [← count_roots]
    refine Multiset.count_pos.2 ((mem_roots (sub_C_ne_zero_of_natDegree_pos
      h.natDegree_B_pos x)).2 ?_)
    rw [IsRoot, eval_sub, eval_C, hBt, sub_self]
  have hle : S.card * (r / Nat.gcd r s) ≤ r :=
    calc S.card * (r / Nat.gcd r s) = ∑ t ∈ S, r / Nat.gcd r s := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ S, (B - C x).rootMultiplicity t :=
          Finset.sum_le_sum fun t ht ↦ Nat.le_of_dvd (hpos t ht) (hdvd t ht)
      _ = r := hsum
  have hg : 0 < Nat.gcd r s := Nat.gcd_pos_of_pos_left _ hr
  have hrg : r = r / Nat.gcd r s * Nat.gcd r s := (Nat.div_mul_cancel (Nat.gcd_dvd_left r s)).symm
  have hq : 0 < r / Nat.gcd r s := Nat.div_pos (Nat.gcd_le_left _ hr) hg
  by_contra hlt
  push Not at hlt
  have : r / Nat.gcd r s * Nat.gcd r s < r / Nat.gcd r s * S.card :=
    Nat.mul_lt_mul_of_pos_left hlt hq
  rw [← hrg, mul_comm] at this
  omega

end RittEquation

end Polynomial

end POLY
