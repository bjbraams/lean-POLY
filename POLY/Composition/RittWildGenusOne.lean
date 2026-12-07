/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildGenusTwo

/-!
# Ritt's second theorem without power fibres: one critical value

Let `L` be algebraically closed and `G ∘ A = H ∘ B` as in `POLY.Polynomial.RittEquation`, with
`m, n > 1` and no `G - c`, `H - c` a constant times a prime power. Suppose that all critical
points of `G` lie over one value `λ`. Since `deg G' = m - 1` by the genus count, some root of
`G - λ` has multiplicity divisible by `p = char L`, and Schinzel's equation (31) then forces
`H - λ = κ (x - ξ) Z^p` (Schinzel, proof of Lemma 11, pp. 38–39). If the same holds with the
roles of `G` and `H` exchanged, all the multiplicities in `G - λ` and `H - λ` other than the
simple roots `η`, `ξ` are equal to one `r` divisible by `p`, which gives Schinzel's exceptional
shape `G = (x - η) Q^r + λ`, `H = (x - ξ) P^r + λ` with `P`, `Q` separable.

## Main results

* `POLY.Polynomial.RittEquation.exists_sub_C_eq_mul_pow_ringChar`: the fibre `H - λ` over the
  only critical value `λ` of `G`.
* `POLY.Polynomial.RittEquation.exists_eq_mul_pow_of_eq_mul_pow`: Schinzel's shape (38).

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, proof of Lemma 11, pp. 38–39.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- The multiplicity of `t` in `κ (x - η) V^k` is `[t = η] + k ord_t V`. -/
theorem rootMultiplicity_C_mul_X_sub_C_mul_pow [DecidableEq L] {κ η : L} {V : L[X]} (hκ : κ ≠ 0)
    (hV : V ≠ 0) (k : ℕ) (x : L) :
    (C κ * (X - C η) * V ^ k).rootMultiplicity x =
      (if x = η then 1 else 0) + k * V.rootMultiplicity x := by
  have h1 : C κ * (X - C η) ≠ 0 := mul_ne_zero (C_ne_zero.2 hκ) (X_sub_C_ne_zero η)
  rw [rootMultiplicity_mul (mul_ne_zero h1 (pow_ne_zero k hV)),
    rootMultiplicity_mul h1, rootMultiplicity_C, zero_add, rootMultiplicity_X_sub_C,
    ← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

/-- **Equal multiplicities give a power** (Schinzel, (38)). Let `F = κ (x - η) V^p` with `V`
monic, `V(η) ≠ 0`, `κ ≠ 0`, and suppose every root of `V` is a root of `F` of multiplicity
`R > 0`. Then `F = (x - η) Q^R` with `Q` separable and `Q(η) ≠ 0`. -/
theorem exists_eq_mul_pow_of_rootMultiplicity_eq [IsAlgClosed L] [DecidableEq L] {F V : L[X]}
    {κ η : L} {p R : ℕ} (hκ : κ ≠ 0) (hV : V.Monic) (hVη : ¬ V.IsRoot η) (hR : 0 < R)
    (hF : F = C κ * (X - C η) * V ^ p)
    (hmult : ∀ y, V.IsRoot y → F.rootMultiplicity y = R) :
    ∃ Q : L[X], ¬ Q.IsRoot η ∧ Q.Separable ∧ F = (X - C η) * Q ^ R := by
  have hmF : ∀ y, F.rootMultiplicity y = (if y = η then 1 else 0) + p * V.rootMultiplicity y :=
    fun y ↦ by rw [hF, rootMultiplicity_C_mul_X_sub_C_mul_pow hκ hV.ne_zero]
  have hVη0 : V.rootMultiplicity η = 0 := by
    by_contra h0
    exact hVη ((rootMultiplicity_pos hV.ne_zero).1 (Nat.pos_of_ne_zero h0))
  have hFη : F.rootMultiplicity η = 1 := by rw [hmF, ite_eq_left rfl, hVη0, mul_zero, add_zero]
  obtain ⟨S, hSm, hFe⟩ := exists_eq_C_mul_X_sub_C_pow_mul_pow (F := F) (n := R) (y₀ := η)
    fun y _ hne ↦ by
      by_cases hy : V.IsRoot y
      · rw [hmult y hy]
      · have : V.rootMultiplicity y = 0 := by
          by_contra h0
          exact hy ((rootMultiplicity_pos hV.ne_zero).1 (Nat.pos_of_ne_zero h0))
        rw [hmF, ite_eq_right hne, this, mul_zero]
        exact dvd_zero R
  have hlc : F.leadingCoeff = κ := by
    rw [hF, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, (monic_X_sub_C η).leadingCoeff,
      (hV.pow p).leadingCoeff, mul_one, mul_one]
  rw [hlc, hFη, pow_one] at hFe
  obtain ⟨κ₀, hκ₀⟩ := IsAlgClosed.exists_pow_nat_eq κ hR
  have hκ₀0 : κ₀ ≠ 0 := fun h0 ↦ hκ (by rw [← hκ₀, h0, zero_pow hR.ne'])
  set Q := C κ₀ * S
  have hFQ : F = (X - C η) * Q ^ R := by
    rw [hFe, mul_pow, ← C_pow, hκ₀]
    ring
  have hQ0 : Q ≠ 0 := mul_ne_zero (C_ne_zero.2 hκ₀0) hSm.ne_zero
  have hmQ : ∀ y, F.rootMultiplicity y = (if y = η then 1 else 0) + R * Q.rootMultiplicity y :=
    fun y ↦ by
      have := rootMultiplicity_C_mul_X_sub_C_mul_pow one_ne_zero hQ0 R y (η := η)
      rwa [C_1, one_mul, ← hFQ] at this
  have hQη : Q.rootMultiplicity η = 0 := by
    have := hmQ η
    rw [hFη, ite_eq_left rfl] at this
    have := hR
    nlinarith
  refine ⟨Q, fun hQ ↦ ?_, ?_, hFQ⟩
  · have := (rootMultiplicity_pos hQ0).2 hQ
    omega
  · refine (nodup_roots_iff_of_splits hQ0 (IsAlgClosed.splits Q)).1
      (Multiset.nodup_iff_count_le_one.2 fun y ↦ ?_)
    rw [count_roots]
    by_cases hy0 : Q.rootMultiplicity y = 0
    · omega
    have hyη : y ≠ η := fun h' ↦ hy0 (h' ▸ hQη)
    have hVy : V.IsRoot y := by
      have e1 := hmQ y
      have e2 := hmF y
      rw [ite_eq_right hyη, zero_add] at e1 e2
      refine (rootMultiplicity_pos hV.ne_zero).1 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      rw [h0, mul_zero] at e2
      rw [e2] at e1
      exact hy0 (by nlinarith)
    have e1 := hmQ y
    rw [ite_eq_right hyη, zero_add, hmult y hVy] at e1
    have : R * Q.rootMultiplicity y ≤ R * 1 := by omega
    exact Nat.le_of_mul_le_mul_left this hR

namespace RittEquation

variable {m n : ℕ} {G A H B : L[X]}

/-- **One critical value of `G`** (Schinzel, proof of Lemma 11, pp. 38–39). Let `m, n > 1` and
suppose no `G - c`, `H - c` is a constant times a prime power. If every critical point of `G`
lies over `c`, then `p = char L` is prime and `H - c = κ (x - ξ) Z^p` with `Z` monic of
positive degree and `Z(ξ) ≠ 0`. -/
theorem exists_sub_C_eq_mul_pow_ringChar [IsAlgClosed L] [DecidableEq L]
    (h : RittEquation m n G A H B) (hm : 1 < m) (hn : 1 < n)
    (hGp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → G - C c ≠ C κ * W ^ q)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {c : L}
    (hcrit : ∀ y, 2 ≤ (G - C (G.eval y)).rootMultiplicity y → G.eval y = c) :
    (ringChar L).Prime ∧ ∃ (ξ : L) (Z : L[X]), Z.Monic ∧ ¬ Z.IsRoot ξ ∧ 0 < Z.natDegree ∧
      H - C c = C H.leadingCoeff * (X - C ξ) * Z ^ ringChar L := by
  set F := G - C c
  have hF0 : F ≠ 0 := sub_C_ne_zero_of_natDegree_pos h.natDegree_G_pos c
  have hFr : ∀ y ∈ F.roots.toFinset, G.eval y = c := fun y hy ↦
    (mem_roots_sub_C_iff h.natDegree_G_pos).1 hy
  -- some root of `G - c` has multiplicity divisible by the characteristic
  obtain ⟨y₀, hy₀, hy₀L⟩ : ∃ y ∈ F.roots.toFinset, (F.rootMultiplicity y : L) = 0 := by
    by_contra hall
    push Not at hall
    have hcast : ∀ y ∈ F.roots.toFinset,
        ((G - C (G.eval y)).rootMultiplicity y : L) ≠ 0 := fun y hy ↦ by
      rw [hFr y hy]; exact hall y hy
    have hsub : (derivative G).roots.toFinset ⊆ F.roots.toFinset := fun y hy ↦ by
      have hroot := isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy)
      have hpos := (rootMultiplicity_pos h.derivative_G).2 hroot
      have hr : 2 ≤ (G - C (G.eval y)).rootMultiplicity y := by
        by_contra hlt
        have h1 : (G - C (G.eval y)).rootMultiplicity y = 1 := by
          have := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos h.natDegree_G_pos
            (G.eval y))).2 (by rw [IsRoot, eval_sub, eval_C, sub_self])
          omega
        have := rootMultiplicity_derivative_of_cast_ne_zero (P := G) (t := y)
          (by rw [h1, Nat.cast_one]; exact one_ne_zero)
        omega
      rw [mem_roots_sub_C_iff h.natDegree_G_pos]
      exact hcrit y hr
    have hdeg := h.natDegree_derivative_G_eq hn hHp
    have hsum : ∑ y ∈ F.roots.toFinset, (derivative G).rootMultiplicity y =
        (derivative G).natDegree := by
      rw [← sum_rootMultiplicity_eq_natDegree (derivative G)]
      refine (Finset.sum_subset hsub fun y _ hy ↦ ?_).symm
      rw [← count_roots, Multiset.count_eq_zero]
      exact fun h' ↦ hy (Multiset.mem_toFinset.2 h')
    have hterm : ∀ y ∈ F.roots.toFinset,
        (derivative G).rootMultiplicity y + 1 = F.rootMultiplicity y := fun y hy ↦ by
      have e : (derivative G).rootMultiplicity y = F.rootMultiplicity y - 1 := by
        have := rootMultiplicity_derivative_of_cast_ne_zero (hcast y hy)
        rwa [hFr y hy] at this
      have := (rootMultiplicity_pos hF0).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy))
      omega
    have htot : ∑ y ∈ F.roots.toFinset, ((derivative G).rootMultiplicity y + 1) = m := by
      rw [Finset.sum_congr rfl hterm, sum_rootMultiplicity_eq_natDegree, natDegree_sub_C,
        h.natDegree_G]
    rw [Finset.sum_add_distrib, hsum, hdeg, Finset.sum_const, smul_eq_mul, mul_one] at htot
    -- a single root of multiplicity `m`
    obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.1 (by omega : F.roots.toFinset.card = 1)
    refine not_forall_dvd_rootMultiplicity hGp c hm fun y hy ↦ ?_
    rw [hy₁, Finset.mem_singleton] at hy
    have := sum_rootMultiplicity_eq_natDegree F
    rw [hy₁, Finset.sum_singleton, natDegree_sub_C, h.natDegree_G] at this
    rw [hy, this]
  have hGy₀ := hFr y₀ hy₀
  have hpos₀ := (rootMultiplicity_pos hF0).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy₀))
  -- the characteristic is a prime
  have hp : (ringChar L).Prime := by
    have hdvd : ringChar L ∣ F.rootMultiplicity y₀ := (ringChar.spec L _).1 hy₀L
    rcases CharP.char_is_prime_or_zero L (ringChar L) with hp | hp
    · exact hp
    · rw [hp, zero_dvd_iff] at hdvd
      omega
  refine ⟨hp, ?_⟩
  -- Schinzel's equation (31) over `y₀`
  have h31 := h.sum_filter_le_one hHp (y := y₀) (by rw [hGy₀]; exact hy₀L)
  rw [hGy₀] at h31
  set E := H - C c
  have hE0 : E ≠ 0 := sub_C_ne_zero_of_natDegree_pos h.natDegree_H_pos c
  obtain ⟨ξ, hξ, hξL⟩ : ∃ ξ ∈ E.roots.toFinset, (E.rootMultiplicity ξ : L) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact not_forall_dvd_rootMultiplicity hHp c hp.two_le fun x hx ↦
      (ringChar.spec L _).1 (hall x hx)
  have hmem : ξ ∈ E.roots.toFinset.filter fun x ↦ (E.rootMultiplicity x : L) ≠ 0 :=
    Finset.mem_filter.2 ⟨hξ, hξL⟩
  have hξ1 : E.rootMultiplicity ξ ≤ 1 :=
    (Finset.single_le_sum (f := fun x ↦ E.rootMultiplicity x) (fun _ _ ↦ Nat.zero_le _)
      hmem).trans h31
  have hξpos := (rootMultiplicity_pos hE0).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hξ))
  -- the other roots have multiplicity divisible by `p`
  have hother : ∀ x ∈ E.roots.toFinset, x ≠ ξ → ringChar L ∣ E.rootMultiplicity x :=
    fun x hx hne ↦ (ringChar.spec L _).1 (by
      by_contra hxL
      have hmx : x ∈ E.roots.toFinset.filter fun x ↦ (E.rootMultiplicity x : L) ≠ 0 :=
        Finset.mem_filter.2 ⟨hx, hxL⟩
      have := Finset.sum_le_sum_of_subset (f := fun x ↦ E.rootMultiplicity x)
        (Finset.insert_subset hmx (Finset.singleton_subset_iff.2 hmem))
      rw [Finset.sum_pair hne] at this
      have := (rootMultiplicity_pos hE0).2 (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))
      omega)
  obtain ⟨Z, hZm, hEe⟩ := exists_eq_C_mul_X_sub_C_pow_mul_pow (F := E) (n := ringChar L)
    (y₀ := ξ) hother
  rw [leadingCoeff_sub_C_of_pos h.natDegree_H_pos, (by omega : E.rootMultiplicity ξ = 1),
    pow_one] at hEe
  have hκ : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt h.natDegree_H_pos)
  refine ⟨ξ, Z, hZm, fun hZξ ↦ ?_, Nat.pos_of_ne_zero fun h0 ↦ ?_, hEe⟩
  · have := rootMultiplicity_C_mul_X_sub_C_mul_pow hκ hZm.ne_zero (ringChar L) ξ (η := ξ)
    rw [← hEe, ite_eq_left rfl] at this
    have := (rootMultiplicity_pos hZm.ne_zero).2 hZξ
    have := hp.two_le
    nlinarith
  · have := congrArg natDegree hEe
    rw [natDegree_sub_C, h.natDegree_H, mul_assoc, natDegree_C_mul hκ,
      (monic_X_sub_C ξ).natDegree_mul (hZm.pow _), natDegree_pow, h0, mul_zero,
      natDegree_X_sub_C] at this
    omega

/-- The multiplicity at a root `y` of `V` divides the multiplicity at a root `x` of `Z`, in the
shape `G - c = κ (y - η) V^p`, `H - c = κ' (x - ξ) Z^p` (Schinzel, proof of Lemma 11, p. 39). -/
private theorem rootMultiplicity_dvd_of_shape [IsAlgClosed L] [DecidableEq L]
    (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {c η ξ κ κ' : L}
    {V Z : L[X]} {p : ℕ} (hp : 2 ≤ p) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) (hV : V.Monic) (hZ : Z.Monic)
    (hVη : ¬ V.IsRoot η) (hZξ : ¬ Z.IsRoot ξ) (hGe : G - C c = C κ * (X - C η) * V ^ p)
    (hHe : H - C c = C κ' * (X - C ξ) * Z ^ p) {x y : L} (hy : V.IsRoot y) (hx : Z.IsRoot x) :
    (G - C c).rootMultiplicity y ∣ (H - C c).rootMultiplicity x := by
  have hGy : G.eval y = c := by
    have := congrArg (eval y) hGe
    rwa [eval_sub, eval_C, eval_mul, eval_pow, hy.eq_zero, zero_pow (by omega), mul_zero,
      sub_eq_zero] at this
  have hmG := rootMultiplicity_C_mul_X_sub_C_mul_pow hκ hV.ne_zero p y (η := η)
  have hmH := rootMultiplicity_C_mul_X_sub_C_mul_pow hκ' hZ.ne_zero p (η := ξ)
  rw [← hGe] at hmG
  have hyη : y ≠ η := fun h' ↦ hVη (h' ▸ hy)
  have hVy := (rootMultiplicity_pos hV.ne_zero).2 hy
  rw [ite_eq_right hyη, zero_add] at hmG
  have hr : 2 ≤ (G - C (G.eval y)).rootMultiplicity y := by
    rw [hGy, hmG]
    nlinarith
  have hT := h.card_filter_not_dvd_le_one hHp hr
  rw [hGy] at hT
  have hHξ : H.eval ξ = c := by
    have := congrArg (eval ξ) hHe
    simpa only [eval_sub, eval_C, eval_mul, eval_X, sub_self, mul_zero, zero_mul,
      sub_eq_zero] using this
  have hZξ0 : Z.rootMultiplicity ξ = 0 := by
    by_contra h0
    exact hZξ ((rootMultiplicity_pos hZ.ne_zero).1 (Nat.pos_of_ne_zero h0))
  have hsξ : (H - C c).rootMultiplicity ξ = 1 := by
    rw [hHe, hmH, ite_eq_left rfl, hZξ0, mul_zero, add_zero]
  have hH0 : H - C c ≠ 0 := sub_C_ne_zero_of_natDegree_pos h.natDegree_H_pos c
  have hξT : ξ ∈ (H - C c).roots.toFinset.filter
      fun x ↦ ¬ (G - C c).rootMultiplicity y ∣ (H - C c).rootMultiplicity x := by
    refine Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((mem_roots hH0).2 ?_), ?_⟩
    · rw [IsRoot, eval_sub, eval_C, hHξ, sub_self]
    · rw [hsξ, Nat.dvd_one]
      rw [hGy] at hr
      omega
  by_contra hnd
  have hxT : x ∈ (H - C c).roots.toFinset.filter
      fun x ↦ ¬ (G - C c).rootMultiplicity y ∣ (H - C c).rootMultiplicity x := by
    refine Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((mem_roots hH0).2 ?_), hnd⟩
    have := congrArg (eval x) hHe
    rw [eval_mul, eval_pow, hx.eq_zero, zero_pow (by omega), mul_zero] at this
    exact this
  have hne : x ≠ ξ := fun h' ↦ hZξ (h' ▸ hx)
  have := Finset.one_lt_card.2 ⟨x, hxT, ξ, hξT, hne⟩
  omega

/-- **Schinzel's exceptional shape** (proof of Lemma 11, (38), p. 39). Suppose no `G - c`,
`H - c` is a constant times a prime power and `G - λ = κ (y - η) V^p`,
`H - λ = κ' (x - ξ) Z^p` with `p = char L ≥ 2`, `V`, `Z` monic of positive degree and
`V(η) ≠ 0 ≠ Z(ξ)`. Then `G = (y - η) Q^r + λ` and `H = (x - ξ) P^r + λ` with `r > 1` divisible by
`p`, `P`, `Q` separable and `Q(η) ≠ 0 ≠ P(ξ)`. -/
theorem exists_eq_mul_pow_of_eq_mul_pow [IsAlgClosed L] [DecidableEq L]
    (h : RittEquation m n G A H B)
    (hGp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → G - C c ≠ C κ * W ^ q)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {c η ξ κ κ' : L}
    {V Z : L[X]} (hp : 2 ≤ ringChar L) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) (hV : V.Monic)
    (hZ : Z.Monic) (hVη : ¬ V.IsRoot η) (hZξ : ¬ Z.IsRoot ξ) (hV0 : 0 < V.natDegree)
    (hZ0 : 0 < Z.natDegree) (hGe : G - C c = C κ * (X - C η) * V ^ ringChar L)
    (hHe : H - C c = C κ' * (X - C ξ) * Z ^ ringChar L) :
    ∃ (r : ℕ) (Q P : L[X]), 1 < r ∧ ringChar L ∣ r ∧ ¬ Q.IsRoot η ∧ ¬ P.IsRoot ξ ∧
      Q.Separable ∧ P.Separable ∧ G = (X - C η) * Q ^ r + C c ∧
      H = (X - C ξ) * P ^ r + C c := by
  have hroot : ∀ {W : L[X]}, 0 < W.natDegree → ∃ z, W.IsRoot z := fun {W} hW ↦
    IsAlgClosed.exists_root W (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hW)]
      exact_mod_cast hW.ne')
  obtain ⟨y₀, hy₀⟩ := hroot hV0
  obtain ⟨x₀, hx₀⟩ := hroot hZ0
  have heq : ∀ y x, V.IsRoot y → Z.IsRoot x →
      (G - C c).rootMultiplicity y = (H - C c).rootMultiplicity x := fun y x hy hx ↦
    Nat.dvd_antisymm
      (rootMultiplicity_dvd_of_shape h hHp hp hκ hκ' hV hZ hVη hZξ hGe hHe hy hx)
      (rootMultiplicity_dvd_of_shape h.symm hGp hp hκ' hκ hZ hV hZξ hVη hHe hGe hx hy)
  set R := (H - C c).rootMultiplicity x₀
  have hRG : ∀ y, V.IsRoot y → (G - C c).rootMultiplicity y = R := fun y hy ↦ heq y x₀ hy hx₀
  have hRH : ∀ x, Z.IsRoot x → (H - C c).rootMultiplicity x = R := fun x hx ↦
    (heq y₀ x hy₀ hx).symm.trans (heq y₀ x₀ hy₀ hx₀)
  have hR : R = ringChar L * V.rootMultiplicity y₀ := by
    rw [← hRG y₀ hy₀, hGe, rootMultiplicity_C_mul_X_sub_C_mul_pow hκ hV.ne_zero,
      ite_eq_right fun (h' : y₀ = η) ↦ hVη (h' ▸ hy₀), zero_add]
  have hVy₀ := (rootMultiplicity_pos hV.ne_zero).2 hy₀
  have hR2 : 2 ≤ R := by rw [hR]; nlinarith
  obtain ⟨Q, hQη, hQ, hGQ⟩ := exists_eq_mul_pow_of_rootMultiplicity_eq hκ hV hVη (by omega) hGe hRG
  obtain ⟨P, hPξ, hP, hHP⟩ := exists_eq_mul_pow_of_rootMultiplicity_eq hκ' hZ hZξ (by omega) hHe hRH
  exact ⟨R, Q, P, by omega, ⟨_, hR⟩, hQη, hPξ, hQ, hP, by rw [← hGQ, sub_add_cancel],
    by rw [← hHP, sub_add_cancel]⟩

end RittEquation

end Polynomial

end POLY
