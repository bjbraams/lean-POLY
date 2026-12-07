/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildSingle

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import POLY.Composition.Descent
import POLY.Composition.Dickson
import POLY.Composition.DicksonFactor

/-!
# Ritt's second theorem: lifting a normal form from the reduced equation

Let `L` be algebraically closed, `G ∘ A = H ∘ B` with `deg G = deg B = m`, `deg A = deg H = n`
coprime and `G' ≠ 0 ≠ H'`, and suppose `H = κ W^q + c` for a prime `q`. The reduction of a power
fibre (Schinzel, proof of Lemma 20, pp. 45–46) gives `A = α V^q + y₀`,
`G(α u^q + y₀) = κ Ĝ(u)^q + c` and `Ĝ ∘ V = W ∘ B` with `deg Ĝ = m`, `deg V = deg W = n / q`
(the data `POLY.Polynomial.RittReduction`). This file collects the tools for lifting a normal
form of `(Ĝ, V, W, B)` to `(G, A, H, B)` (Schinzel, pp. 46–49).

* `Ĝ(ζ u) = ζ^m Ĝ(u)` for every `q`-th root of unity `ζ`, so `Ĝ` has only coefficients of
  degree `≡ m (mod q)`.
* If `W` is a constant times a power of a linear polynomial, then `H - c` has a single root; if
  `Ĝ - w` is, then `Ĝ - ζ^{-m} w` is as well, which the ramification inequality allows only for
  `w = 0` or `m = 1`, and then `G - c` has a single root. In both cases the first normal form
  follows from `POLY.Polynomial.isRittSolution_of_card_roots_sub_C_eq_one`.

## Main definitions

* `POLY.Polynomial.RittReduction`: the data of the reduced equation of a power fibre.

## Main results

* `POLY.Polynomial.RittReduction.comp_C_mul_X`: `Ĝ(ζ u) = ζ^m Ĝ(u)` for `ζ^q = 1`.
* `POLY.Polynomial.RittReduction.of_W_eq`, `POLY.Polynomial.RittReduction.of_sub_C_eq`: the
  normal form when `W` or `Ĝ - w` is a constant times a power of a linear polynomial.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, proof of Lemma 20, pp. 45–49.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- A polynomial of degree `1` takes every value exactly once. -/
theorem card_roots_sub_C_eq_one [IsAlgClosed L] [DecidableEq L] {H : L[X]}
    (hH : H.natDegree = 1) (c : L) : (H - C c).roots.toFinset.card = 1 :=
  le_antisymm ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (by rw [natDegree_sub_C, hH]))) (roots_toFinset_nonempty (by
      rw [natDegree_sub_C, hH]
      exact one_pos)).card_pos

/-- A nonzero constant times a positive power of a linear polynomial has a single root. -/
theorem card_roots_C_mul_pow_eq_one [DecidableEq L] {ν : L[X]} (hν : ν.natDegree = 1) {k : L}
    (hk : k ≠ 0) {N : ℕ} (hN : N ≠ 0) : (C k * ν ^ N).roots.toFinset.card = 1 := by
  obtain ⟨he, hνe⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hν
  set e := ν.coeff 1
  set g := ν.coeff 0
  have hν' : ν = C e * (X - C (-g / e)) := by
    rw [hνe, mul_sub, ← C_mul, mul_div_cancel₀ _ he, C_neg, sub_neg_eq_add]
  rw [hν', mul_pow, ← mul_assoc, ← C_pow, ← C_mul,
    roots_C_mul _ (mul_ne_zero hk (pow_ne_zero _ he)),
    roots_pow, roots_X_sub_C, Multiset.toFinset_nsmul _ _ hN, Multiset.toFinset_singleton,
    Finset.card_singleton]

/-- Composing with a linear polynomial and scaling does not increase the number of distinct
roots. -/
theorem card_roots_C_mul_comp_le [DecidableEq L] (F : L[X]) {μ : L[X]} (hμ : μ.natDegree = 1)
    (k : L) : (C k * F.comp μ).roots.toFinset.card ≤ F.roots.toFinset.card := by
  rcases eq_or_ne (C k * F.comp μ) 0 with h0 | h0
  · rw [h0, roots_zero, Multiset.toFinset_zero, Finset.card_empty]
    exact Nat.zero_le _
  refine Finset.card_le_card_of_injOn μ.eval (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_)
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_mul, eval_C,
      eval_comp] at ht
    have hF : F ≠ 0 := by rintro rfl; rw [zero_comp, mul_zero] at h0; exact h0 rfl
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hF, IsRoot]
    exact (mul_eq_zero.1 ht).resolve_left fun hk ↦ h0 (by rw [hk, C_0, zero_mul])
  · obtain ⟨he, hμe⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hμ
    rw [hμe] at h
    simp only [eval_add, eval_mul, eval_C, eval_X, add_left_inj] at h
    exact mul_left_cancel₀ he h

/-- The data of the reduced equation of a power fibre (Schinzel, proof of Lemma 20,
pp. 45–46): `G ∘ A = H ∘ B` with `deg G = deg B = m`, `deg A = deg H = n` coprime and
`G' ≠ 0 ≠ H'`, a prime `q ≠ 0` in `L`, `H = κ W^q + c`, `A = α V^q + y₀`,
`G(α u^q + y₀) = κ Ĝ(u)^q + c` and `Ĝ ∘ V = W ∘ B`, with `deg Ĝ = m`, `deg V = deg W = n / q`
and `Ĝ' ≠ 0 ≠ W'`. -/
structure RittReduction (m n q : ℕ) (G A H B Ĝ V W : L[X]) (c κ α y₀ : L) : Prop where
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
  prime : q.Prime
  natCast_ne_zero : (q : L) ≠ 0
  κ_ne_zero : κ ≠ 0
  α_ne_zero : α ≠ 0
  natDegree_Ĝ : Ĝ.natDegree = m
  natDegree_V : V.natDegree = n / q
  natDegree_W : W.natDegree = n / q
  derivative_Ĝ : derivative Ĝ ≠ 0
  derivative_W : derivative W ≠ 0
  H_eq : H = (C κ * X ^ q + C c).comp W
  A_eq : A = (C α * X ^ q + C y₀).comp V
  G_comp_eq : G.comp (C α * X ^ q + C y₀) = (C κ * X ^ q + C c).comp Ĝ
  Ĝ_comp_eq : Ĝ.comp V = W.comp B

namespace RittReduction

variable {m n q : ℕ} {G A H B Ĝ V W : L[X]} {c κ α y₀ : L}

/-- `n = q · deg W`. -/
theorem n_eq (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) : n = q * (n / q) := by
  have := congrArg natDegree h.H_eq
  rw [h.natDegree_H, natDegree_comp, natDegree_add_C, natDegree_C_mul h.κ_ne_zero,
    natDegree_X_pow, h.natDegree_W] at this
  exact this

/-- `deg W > 0`. -/
theorem pos_div (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) : 0 < n / q := by
  have e := h.n_eq
  have := h.pos_n
  rcases Nat.eq_zero_or_pos (n / q) with h0 | h0
  · rw [h0, mul_zero] at e; omega
  · exact h0

/-- `q` does not divide `m`. -/
theorem not_dvd (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) : ¬ q ∣ m := fun hqm ↦ by
  have := Nat.dvd_gcd hqm ⟨_, h.n_eq⟩
  rw [h.coprime.gcd_eq_one, Nat.dvd_one] at this
  exact h.prime.one_lt.ne' this

/-- `A' ≠ 0`. -/
theorem derivative_A (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) : derivative A ≠ 0 :=
  derivative_ne_zero_of_comp_eq (by rw [h.natDegree_B]; exact h.pos_m)
    (by rw [h.natDegree_A, h.natDegree_B]; exact h.coprime.symm) h.derivative_H h.comp_eq

/-- `B' ≠ 0`. -/
theorem derivative_B (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) : derivative B ≠ 0 :=
  derivative_ne_zero_of_comp_eq (by rw [h.natDegree_A]; exact h.pos_n)
    (by rw [h.natDegree_A, h.natDegree_B]; exact h.coprime) h.derivative_G h.comp_eq.symm

/-- A totally ramified fibre of `H` gives the first normal form for `(G, A, H, B)`. -/
theorem of_card_roots_H [IsAlgClosed L] [DecidableEq L]
    (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) {c' : L}
    (hc : (H - C c').roots.toFinset.card = 1) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A :=
  Or.inl (isRittSolution_of_card_roots_sub_C_eq_one h.pos_n h.pos_m h.coprime.symm h.natDegree_G
    h.natDegree_A h.natDegree_H h.derivative_A h.comp_eq hc)

/-- A totally ramified fibre of `G` gives the first normal form for `(H, B, G, A)`. -/
theorem of_card_roots_G [IsAlgClosed L] [DecidableEq L]
    (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) {c' : L}
    (hc : (G - C c').roots.toFinset.card = 1) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A :=
  Or.inr (isRittSolution_of_card_roots_sub_C_eq_one h.pos_m h.pos_n h.coprime h.natDegree_H
    h.natDegree_B h.natDegree_G h.derivative_B h.comp_eq.symm hc)

/-- **Rotational symmetry of `Ĝ`.** If `ζ^q = 1`, then `Ĝ(ζ u) = ζ^m Ĝ(u)`: both sides have
the same `q`-th power `(G(α u^q + y₀) - c) / κ`, and the leading coefficients fix the root of
unity. -/
theorem comp_C_mul_X (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) {ζ : L}
    (hζ : ζ ^ q = 1) : Ĝ.comp (C ζ * X) = C (ζ ^ m) * Ĝ := by
  have hq0 := h.prime.ne_zero
  have hpow : (Ĝ.comp (C ζ * X)) ^ q = C 1 * Ĝ ^ q := by
    have e := congrArg (fun p ↦ p.comp (C ζ * X)) h.G_comp_eq
    simp only [comp_assoc, add_comp, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, hζ, C_1,
      one_mul] at e
    rw [h.G_comp_eq] at e
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, add_left_inj] at e
    rw [C_1, one_mul]
    exact (mul_left_cancel₀ (C_ne_zero.2 h.κ_ne_zero) e.symm)
  obtain ⟨β, -, hβ⟩ := exists_eq_C_mul_of_pow_eq hq0 one_ne_zero hpow
  have hm := congrArg (fun p ↦ p.coeff m) hβ
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at hm
  have hlc : Ĝ.coeff m ≠ 0 := by
    rw [← h.natDegree_Ĝ, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    exact h.derivative_Ĝ (by rw [derivative_zero])
  rw [hβ, ← mul_left_cancel₀ hlc (hm.trans (mul_comm _ _))]

/-- The coefficients of `Ĝ` live in degrees `≡ m (mod q)`: if `ζ` is a primitive `q`-th root of
unity and `Ĝ` has a nonzero coefficient of degree `k ≤ m`, then `q ∣ m - k`. -/
theorem dvd_sub_of_coeff_ne_zero (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) {ζ : L}
    (hζ : IsPrimitiveRoot ζ q) {k : ℕ} (hk : k ≤ m) (hc : Ĝ.coeff k ≠ 0) : q ∣ m - k := by
  have e := congrArg (fun p ↦ p.coeff k) (h.comp_C_mul_X hζ.pow_eq_one)
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at e
  rw [mul_comm] at e
  have e' := mul_right_cancel₀ hc e
  have hζ0 : ζ ^ k ≠ 0 := pow_ne_zero _ (hζ.ne_zero h.prime.ne_zero)
  rw [← hζ.pow_eq_one_iff_dvd]
  refine mul_right_cancel₀ hζ0 ?_
  rw [← pow_add, Nat.sub_add_cancel hk, one_mul, e']

/-- There is a primitive `q`-th root of unity. -/
theorem exists_isPrimitiveRoot [IsAlgClosed L]
    (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) : ∃ ζ : L, IsPrimitiveRoot ζ q := by
  have : NeZero (q : L) := ⟨h.natCast_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic q L)
    (degree_cyclotomic_pos q L h.prime.pos).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff).1 hζ⟩

end RittReduction

/-- A linear polynomial takes the value `0` at most once. -/
theorem eq_of_eval_eq_zero_of_natDegree_eq_one {ν : L[X]} (hν : ν.natDegree = 1) {u u' : L}
    (hu : ν.eval u = 0) (hu' : ν.eval u' = 0) : u = u' := by
  obtain ⟨he, hνe⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hν
  rw [hνe] at hu hu'
  simp only [eval_add, eval_mul, eval_C, eval_X] at hu hu'
  exact mul_left_cancel₀ he (by linear_combination hu - hu')

/-- A Dickson polynomial composed with a linear polynomial `l = e x + g`:
`Dₙ(l, a) = eⁿ Dₙ(x + g/e, a/e²)`. -/
theorem dickson_one_comp_eq_of_natDegree_eq_one (a : L) (N : ℕ) {l : L[X]}
    (hl : l.natDegree = 1) :
    (dickson 1 a N).comp l = C (l.coeff 1 ^ N) *
      (dickson 1 (a / l.coeff 1 ^ 2) N).comp (X + C (l.coeff 0 / l.coeff 1)) := by
  obtain ⟨he, -⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl
  have hs := dickson_one_comp_C_mul_X (l.coeff 1) (a / l.coeff 1 ^ 2) N
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 he)] at hs
  conv_lhs => rw [eq_C_mul_X_comp_X_add_C hl, ← comp_assoc, hs]
  rw [mul_comp, C_comp]

/-- If `N = 0` in `L`, then `l ∘ Dₙ(x, a) ∘ ρ` has derivative zero. -/
theorem derivative_comp_dickson_one_comp (l ρ : L[X]) (a : L) {N : ℕ} (hN : (N : L) = 0) :
    derivative (l.comp ((dickson 1 a N).comp ρ)) = 0 := by
  rw [derivative_comp, derivative_comp, derivative_dickson_one_eq_zero a hN, zero_comp, mul_zero,
    zero_mul]

/-- The square of a Dickson polynomial: `Dₙ(x, a)² = D₂ₙ(x, a) + 2aⁿ`. -/
theorem dickson_one_sq (a : L) (N : ℕ) :
    dickson 1 a N ^ 2 = dickson 1 a (2 * N) + C (2 * a ^ N) := by
  rw [dickson_one_mul, dickson_two, sub_comp, X_pow_comp, mul_comp, C_comp]
  simp only [Nat.cast_one, map_mul, map_ofNat]
  have : ((3 : L[X]) - 1).comp (dickson 1 a N) = 2 := by
    rw [sub_comp, one_comp]
    norm_num
  rw [this]
  ring

namespace RittReduction

variable {m n q : ℕ} {G A H B Ĝ V W : L[X]} {c κ α y₀ : L}

/-- If `W = k ν^{n/q}` with `ν` linear, then `H - c` has a single root, and `(G, A, H, B)` is in
the first normal form. -/
theorem of_W_eq [IsAlgClosed L] (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) {ν : L[X]}
    (hν : ν.natDegree = 1) {k : L} (hk : k ≠ 0) (hW : W = C k * ν ^ (n / q)) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
  classical
  refine h.of_card_roots_H (c' := c) ?_
  have e : H - C c = C (κ * k ^ q) * ν ^ n := by
    rw [h.H_eq, add_comp, mul_comp, C_comp, C_comp, X_pow_comp, add_sub_cancel_right, hW, mul_pow,
      ← pow_mul, mul_comm (n / q), ← h.n_eq, ← C_pow, ← mul_assoc, ← C_mul]
  rw [e]
  exact card_roots_C_mul_pow_eq_one hν (mul_ne_zero h.κ_ne_zero (pow_ne_zero _ hk)) h.pos_n.ne'

/-- If `Ĝ = k ν^m` with `ν` linear, then `G - c` has a single root. -/
theorem card_roots_G_eq_one [IsAlgClosed L] [DecidableEq L]
    (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) {ν : L[X]} (hν : ν.natDegree = 1) {k : L}
    (hk : k ≠ 0) (hĜ : Ĝ = C k * ν ^ m) : (G - C c).roots.toFinset.card = 1 := by
  have hG0 : 0 < (G - C c).natDegree := by rw [natDegree_sub_C, h.natDegree_G]; exact h.pos_m
  refine le_antisymm (Finset.card_le_one.2 fun t₁ ht₁ t₂ ht₂ ↦ ?_)
    (roots_toFinset_nonempty hG0).card_pos
  have key : ∀ t ∈ (G - C c).roots.toFinset, ∃ u, ν.eval u = 0 ∧ t = α * u ^ q + y₀ := by
    intro t ht
    have hGt : G.eval t = c := by
      have := (mem_roots_sub_C_iff (by rwa [natDegree_sub_C] at hG0)).1 ht
      exact this
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((t - y₀) / α) h.prime.pos
    have ht' : α * u ^ q + y₀ = t := by
      rw [hu, mul_div_cancel₀ _ h.α_ne_zero, sub_add_cancel]
    have e := congrArg (eval u) h.G_comp_eq
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_pow, eval_X, ht', hGt] at e
    have hĜu : Ĝ.eval u = 0 := pow_eq_zero_iff h.prime.ne_zero |>.1
      ((mul_eq_zero.1 (add_eq_right.1 e.symm)).resolve_left h.κ_ne_zero)
    rw [hĜ, eval_mul, eval_C, eval_pow] at hĜu
    exact ⟨u, pow_eq_zero_iff h.pos_m.ne' |>.1 ((mul_eq_zero.1 hĜu).resolve_left hk), ht'.symm⟩
  obtain ⟨u₁, hu₁, rfl⟩ := key t₁ ht₁
  obtain ⟨u₂, hu₂, rfl⟩ := key t₂ ht₂
  rw [eq_of_eval_eq_zero_of_natDegree_eq_one hν hu₁ hu₂]

/-- **A totally ramified fibre of `Ĝ`.** If `Ĝ - w = k ν^m` with `ν` linear, then either
`w = 0`, and `G - c` has a single root, or `Ĝ - ζ^{-m} w` has a single root as well for a
primitive `q`-th root of unity `ζ`, and the ramification inequality forces `m = 1`. In both
cases `(H, B, G, A)` is in the first normal form. -/
theorem of_sub_C_eq [IsAlgClosed L] (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) {ν : L[X]}
    (hν : ν.natDegree = 1) {k w : L} (hk : k ≠ 0) (hĜ : Ĝ - C w = C k * ν ^ m) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
  classical
  rcases eq_or_ne w 0 with rfl | hw
  · rw [C_0, sub_zero] at hĜ
    exact h.of_card_roots_G (h.card_roots_G_eq_one hν hk hĜ)
  have hm1 : m = 1 := by
    obtain ⟨ζ, hζ⟩ := h.exists_isPrimitiveRoot
    have hω := hζ.pow_of_coprime m ((h.prime.coprime_iff_not_dvd).2 h.not_dvd).symm
    set ω := ζ ^ m
    have hω0 : ω ≠ 0 := hω.ne_zero h.prime.ne_zero
    have hω1 : ω ≠ 1 := hω.ne_one h.prime.one_lt
    have e : Ĝ - C (ω⁻¹ * w) = C (ω⁻¹ * k) * (ν.comp (C ζ * X)) ^ m := by
      have e1 := congrArg (fun p ↦ p.comp (C ζ * X)) hĜ
      simp only [sub_comp, C_comp, mul_comp, pow_comp, h.comp_C_mul_X hζ.pow_eq_one] at e1
      have e2 : Ĝ - C (ω⁻¹ * w) = C ω⁻¹ * (C ω * Ĝ - C w) := by
        rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hω0, C_1, one_mul, ← C_mul]
      rw [e2, e1, C_mul, mul_assoc]
    have hν' : (ν.comp (C ζ * X)).natDegree = 1 := by
      rw [natDegree_comp, hν, natDegree_C_mul_X _ (hζ.ne_zero h.prime.ne_zero)]
    have c1 := card_roots_C_mul_pow_eq_one hν hk h.pos_m.ne'
    have c2 := card_roots_C_mul_pow_eq_one hν' (mul_ne_zero (inv_ne_zero hω0) hk) h.pos_m.ne'
    rw [← hĜ] at c1
    rw [← e] at c2
    have hne : w ≠ ω⁻¹ * w := fun h0 ↦ hω1 (by
      have := mul_right_cancel₀ hw (h0.symm.trans (one_mul w).symm)
      rw [← inv_inv ω, this, inv_one])
    have hR := card_mul_natDegree_le h.derivative_Ĝ {w, ω⁻¹ * w}
    rw [Finset.card_pair hne, Finset.sum_pair hne, c1, c2, h.natDegree_Ĝ] at hR
    have hd := natDegree_derivative_lt (p := Ĝ) (by rw [h.natDegree_Ĝ]; exact h.pos_m.ne')
    rw [h.natDegree_Ĝ] at hd
    have := h.pos_m
    omega
  have hGl : G.natDegree = 1 := by rw [h.natDegree_G, hm1]
  exact h.of_card_roots_G (card_roots_sub_C_eq_one hGl c)

/-- `m` is prime to `q`. -/
theorem coprime_q (h : RittReduction m n q G A H B Ĝ V W c κ α y₀) : Nat.Coprime m q :=
  ((h.prime.coprime_iff_not_dvd).2 h.not_dvd).symm

/-- **The Dickson case with a translation** (Schinzel, p. 48, Lemma 5). Suppose
`Ĝ = l₁ ∘ D_m(x, a^{n/q}) ∘ ρ` with `a ≠ 0`, `m ≥ 3` and `Ĝ(ζ u) = ζ^m Ĝ(u)` for the `q`-th roots
of unity. Writing `D_m(ρ, a^{n/q}) = e^m D_m(x + b, a')` and `l₁ = c₁ x + d`, the coefficients
of `Ĝ` of degrees `m - 1`, `m - 2` and `0` give `b = 0`, `q = 2` and `d = 0`. -/
theorem eq_two_and_coeff_zero_of_dickson (h : RittReduction m n q G A H B Ĝ V W c κ α y₀)
    {l₁ ρ : L[X]} (hl₁ : l₁.natDegree = 1) (hρ : ρ.natDegree = 1) {a : L} (ha : a ≠ 0)
    (hm3 : 3 ≤ m) (hmL : (m : L) ≠ 0) (hζ : ∃ ζ : L, IsPrimitiveRoot ζ q)
    (hĜ : Ĝ = l₁.comp ((dickson 1 (a ^ (n / q)) m).comp ρ)) : q = 2 ∧ l₁.coeff 0 = 0 := by
  obtain ⟨ζ, hζ⟩ := hζ
  obtain ⟨hc₁, hl₁e⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₁
  obtain ⟨he, -⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hρ
  set c₁ := l₁.coeff 1
  set d := l₁.coeff 0
  set e := ρ.coeff 1
  set b := ρ.coeff 0 / ρ.coeff 1
  set β := a ^ (n / q) / e ^ 2
  have hβ : β ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ he)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hĜ' : Ĝ = C (c₁ * e ^ (k + 3)) * (dickson 1 β (k + 3)).comp (X + C b) + C d := by
    rw [hĜ, dickson_one_comp_eq_of_natDegree_eq_one _ _ hρ, hl₁e, add_comp, mul_comp, C_comp,
      X_comp, C_comp, ← mul_assoc, ← C_mul]
  have hc0 : c₁ * e ^ (k + 3) ≠ 0 := mul_ne_zero hc₁ (pow_ne_zero _ he)
  have hcoeff : ∀ j, j ≠ 0 → Ĝ.coeff j =
      c₁ * e ^ (k + 3) * ((dickson 1 β (k + 3)).comp (X + C b)).coeff j := fun j hj ↦ by
    rw [hĜ', coeff_add, coeff_C_mul, coeff_C, ite_eq_right_iff.2 fun h0 ↦ absurd h0 hj, add_zero]
  -- the coefficient of degree `m - 1`
  have hb : b = 0 := by
    by_contra hb
    have h1 : Ĝ.coeff (k + 2) ≠ 0 := by
      rw [hcoeff _ (by omega), coeff_dickson_one_comp_X_add_C_sub_one]
      exact mul_ne_zero hc0 (mul_ne_zero hmL hb)
    have := h.dvd_sub_of_coeff_ne_zero hζ (by omega) h1
    rw [show k + 3 - (k + 2) = 1 by omega, Nat.dvd_one] at this
    exact h.prime.one_lt.ne' this
  -- the coefficient of degree `m - 2`
  have hq2 : q = 2 := by
    have h1 : Ĝ.coeff (k + 1) ≠ 0 := by
      rw [hcoeff _ (by omega), coeff_dickson_one_comp_X_add_C_sub_two, hb]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
        mul_neg, neg_eq_zero, mul_eq_zero, hc0, false_or]
      exact not_or.2 ⟨hmL, hβ⟩
    have := h.dvd_sub_of_coeff_ne_zero hζ (by omega) h1
    rw [show k + 3 - (k + 1) = 2 by omega] at this
    exact (Nat.prime_dvd_prime_iff_eq h.prime Nat.prime_two).1 this
  refine ⟨hq2, ?_⟩
  -- the constant coefficient
  have hodd : Odd (k + 3 + 0) := by
    rw [add_zero, Nat.odd_iff]
    have := h.not_dvd
    rw [hq2] at this
    omega
  by_contra hd
  have h1 : Ĝ.coeff 0 ≠ 0 := by
    rw [hĜ', coeff_add, coeff_C_mul, hb, C_0, add_zero, comp_X,
      coeff_dickson_one_eq_zero_of_odd β hodd, mul_zero, zero_add, coeff_C_zero]
    exact hd
  have := h.dvd_sub_of_coeff_ne_zero hζ (by omega) h1
  exact h.not_dvd (by rwa [Nat.sub_zero] at this)

/-- **The Dickson normal form of the reduced equation lifts** (Schinzel, pp. 48–49). If
`Ĝ = l₁ ∘ D_m(x, a^{n/q}) ∘ ρ`, `ρ ∘ V = D_{n/q}(x, a) ∘ l₂` and
`W = l₁' ∘ D_{n/q}(x, a^m) ∘ ρ'`, then `(G, A, H, B)` or `(H, B, G, A)` is in Ritt normal form.
For `a = 0` or `m ≤ 2` some `Ĝ - w` is a constant times a power of a linear polynomial; otherwise
`q = 2`, `l₁(0) = 0` and `G ∘ A = κ c₁² D_{mn}(l₂, a) + const` is a Dickson composite. -/
theorem of_dickson [IsAlgClosed L] (h : RittReduction m n q G A H B Ĝ V W c κ α y₀)
    {l₁ ρ l₂ l₁' ρ' : L[X]} (hl₁ : l₁.natDegree = 1) (hρ : ρ.natDegree = 1)
    (hl₂ : l₂.natDegree = 1) {a : L} (hĜ : Ĝ = l₁.comp ((dickson 1 (a ^ (n / q)) m).comp ρ))
    (hV : ρ.comp V = (dickson 1 a (n / q)).comp l₂)
    (hW : W = l₁'.comp ((dickson 1 (a ^ m) (n / q)).comp ρ')) :
    IsRittSolution m n G A H B ∨ IsRittSolution n m H B G A := by
  obtain ⟨hc₁, hl₁e⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₁
  set c₁ := l₁.coeff 1
  set d := l₁.coeff 0
  have hĜD : ∀ D : L[X], Ĝ = l₁.comp (D.comp ρ) → Ĝ - C d = C c₁ * D.comp ρ := fun D e ↦ by
    rw [e, hl₁e, add_comp, mul_comp, C_comp, X_comp, C_comp, add_sub_cancel_right]
  -- `a = 0`: a power
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_pow h.pos_div.ne', dickson_one_zero h.pos_m.ne'] at hĜ
    exact h.of_sub_C_eq hρ hc₁ (by rw [hĜD _ hĜ, X_pow_comp])
  -- `m = 1, 2`: a power
  have hm0 := h.pos_m
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with hm | hm | hm3
  · subst hm
    rw [dickson_one] at hĜ
    exact h.of_sub_C_eq hρ hc₁ (by rw [hĜD _ hĜ, X_comp, pow_one])
  · subst hm
    rw [dickson_two] at hĜ
    refine h.of_sub_C_eq (w := d - c₁ * (a ^ (n / q) * 2)) hρ hc₁ ?_
    rw [hĜ, hl₁e]
    simp only [add_comp, mul_comp, C_comp, X_comp, sub_comp, X_pow_comp, Nat.cast_one,
      ofNat_comp, one_comp, map_sub, map_mul, map_ofNat]
    ring
  -- `m ≥ 3`, `a ≠ 0`
  have hmL : (m : L) ≠ 0 := fun h0 ↦ h.derivative_Ĝ (by
    rw [hĜ]; exact derivative_comp_dickson_one_comp _ _ _ h0)
  have hnL' : ((n / q : ℕ) : L) ≠ 0 := fun h0 ↦ h.derivative_W (by
    rw [hW]; exact derivative_comp_dickson_one_comp _ _ _ h0)
  obtain ⟨hq2, hd⟩ :=
    h.eq_two_and_coeff_zero_of_dickson hl₁ hρ ha hm3 hmL h.exists_isPrimitiveRoot hĜ
  subst hq2
  have hn : n = 2 * (n / 2) := h.n_eq
  -- the composite
  obtain ⟨he₂, -⟩ := eq_C_mul_X_add_C_of_natDegree_eq_one hl₂
  have hGV : Ĝ.comp V = C c₁ * (dickson 1 a (m * (n / 2))).comp l₂ := by
    rw [hĜ, comp_assoc, comp_assoc, hV, ← comp_assoc (dickson 1 (a ^ (n / 2)) m),
      ← dickson_one_mul, hl₁e]
    simp only [d] at *
    rw [hd, C_0, add_zero, mul_comp, C_comp, X_comp]
  have hf : G.comp A = C (κ * c₁ ^ 2 * l₂.coeff 1 ^ (m * n)) *
      (dickson 1 (a / l₂.coeff 1 ^ 2) (m * n)).comp (X + C (l₂.coeff 0 / l₂.coeff 1)) +
      C (κ * c₁ ^ 2 * (2 * a ^ (m * (n / 2))) + c) := by
    have e2 : 2 * (m * (n / 2)) = m * n := by conv_rhs => rw [hn]
                                              ring
    rw [h.comp_eq, h.H_eq, comp_assoc, ← h.Ĝ_comp_eq, hGV, add_comp, mul_comp, C_comp,
      X_pow_comp, C_comp, mul_pow, ← C_pow, ← pow_comp, dickson_one_sq, add_comp, C_comp, e2,
      dickson_one_comp_eq_of_natDegree_eq_one _ _ hl₂]
    simp only [map_mul, map_add, map_pow]
    ring
  have hnL : (n : L) ≠ 0 := by
    rw [hn, Nat.cast_mul]
    exact mul_ne_zero h.natCast_ne_zero hnL'
  have hn1 : 1 < n := by have := h.pos_div; omega
  exact Or.inl (isRittSolution_of_comp_eq_dickson hn1 (by omega) h.natDegree_G
    h.natDegree_B h.natDegree_A h.natDegree_H h.comp_eq hmL hnL
    (mul_ne_zero (mul_ne_zero h.κ_ne_zero (pow_ne_zero _ hc₁)) (pow_ne_zero _ he₂)) hf)

end RittReduction

end Polynomial

end POLY
