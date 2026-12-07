/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.FibreProduct
public import POLY.Composition.RittCount
public import POLY.Composition.CriticalValues

/-!
# Ritt's second theorem in tame characteristic

Let `L` be algebraically closed with `char L = 0` or `char L > mn`, and let `G ∘ A = H ∘ B`
with `deg G = deg B = m`, `deg A = deg H = n` coprime. This file derives the counting identities
of `POLY.RittCountData` from the Riemann–Hurwitz formula for polynomials (the degree of the
derivative is the sum of the multiplicities of its roots) and Abhyankar's lemma for the fibre
product (`POLY.Polynomial.lcm_and_gcd_of_comp_eq`).

## Main results

* `POLY.Polynomial.sum_rootMultiplicity_sub_one_eq`: Riemann–Hurwitz for a polynomial,
  `∑ₜ (e(t) - 1) = deg P - 1`.
* `POLY.Polynomial.sum_natDegree_sub_card_roots`: the same, grouped by the branch points,
  `∑_c (deg P - #roots(P - c)) = deg P - 1`.
* `POLY.Polynomial.sum_rootMultiplicity_sub_one_fibre`: the ramification of `A` over one fibre of
  `G ∘ A = H ∘ B`, in terms of the multiplicities of `G` and `H`.
* `POLY.Polynomial.rittCountData_of_comp_eq`: the counting data of `G ∘ A = H ∘ B`.

## References

* M. E. Zieve and P. Müller, *On Ritt's polynomial decomposition theorems*, arXiv:0807.3578
  (2008), Appendix.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- **Riemann–Hurwitz for a polynomial.** Under `char L = 0` or `char L > deg P`, for a finite
set `U` containing the roots of `P'`, `∑_{t ∈ U} (e(t) - 1) = deg P - 1`, where `e(t)` is the
multiplicity of `t` as a root of `P - P(t)`. -/
theorem sum_rootMultiplicity_sub_one_eq [IsAlgClosed L] [DecidableEq L] {P : L[X]}
    (hP : 0 < P.natDegree) (hchar : ringChar L = 0 ∨ P.natDegree < ringChar L) {U : Finset L}
    (hU : ∀ t, (derivative P).IsRoot t → t ∈ U) :
    ∑ t ∈ U, (((P - C (P.eval t)).rootMultiplicity t : ℤ) - 1) = P.natDegree - 1 := by
  have hroot : ∀ t, (P - C (P.eval t)).IsRoot t := fun t ↦ by
    rw [IsRoot, eval_sub, eval_C, sub_self]
  have hterm : ∀ t, (((P - C (P.eval t)).rootMultiplicity t : ℤ) - 1) =
      (derivative P).rootMultiplicity t := fun t ↦ by
    rw [rootMultiplicity_derivative_of_ringChar hP hchar (hroot t)]
    have := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hP _)).2 (hroot t)
    omega
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Nat.cast_sum,
    ← Finset.sum_subset (s₁ := (derivative P).roots.toFinset) (fun t ht ↦ hU t
      (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ht))) fun t _ ht ↦ by
        rw [← count_roots, Multiset.count_eq_zero]
        exact fun h ↦ ht (Multiset.mem_toFinset.2 h),
    sum_rootMultiplicity_eq_natDegree, natDegree_derivative_of_ringChar hP hchar]
  omega

/-- The points of the fibre `f = c`. -/
theorem mem_roots_sub_C_iff [DecidableEq L] {f : L[X]} (hf : 0 < f.natDegree) {c t : L} :
    t ∈ (f - C c).roots.toFinset ↔ f.eval t = c := by
  rw [Multiset.mem_toFinset, mem_roots (sub_C_ne_zero_of_natDegree_pos hf c), IsRoot, eval_sub,
    eval_C, sub_eq_zero]

/-- **Riemann–Hurwitz, grouped by the fibres of `f`.** Under `char L = 0` or `char L > deg P`,
if `f` is nonconstant and `S` contains the values of `f` at the roots of `P'`, then
`∑_{c ∈ S} ∑_{f(t) = c} (e_P(t) - 1) = deg P - 1`. -/
theorem sum_sum_rootMultiplicity_sub_one_eq [IsAlgClosed L] [DecidableEq L] {P f : L[X]}
    (hP : 0 < P.natDegree) (hchar : ringChar L = 0 ∨ P.natDegree < ringChar L)
    (hf : 0 < f.natDegree) {S : Finset L}
    (hS : ∀ t, (derivative P).IsRoot t → f.eval t ∈ S) :
    ∑ c ∈ S, ∑ t ∈ (f - C c).roots.toFinset,
      (((P - C (P.eval t)).rootMultiplicity t : ℤ) - 1) = P.natDegree - 1 := by
  rw [← Finset.sum_biUnion fun c _ c' _ hcc' ↦ Finset.disjoint_left.2 fun t h h' ↦
    hcc' (((mem_roots_sub_C_iff hf).1 h).symm.trans ((mem_roots_sub_C_iff hf).1 h'))]
  exact sum_rootMultiplicity_sub_one_eq hP hchar fun t ht ↦
    Finset.mem_biUnion.2 ⟨f.eval t, hS t ht, (mem_roots_sub_C_iff hf).2 rfl⟩

/-- **Riemann–Hurwitz, counting points.** Under `char L = 0` or `char L > deg P`, if `S`
contains the critical values of `P`, then `∑_{c ∈ S} (deg P - #P⁻¹(c)) = deg P - 1`. -/
theorem sum_natDegree_sub_card_roots [IsAlgClosed L] [DecidableEq L] {P : L[X]}
    (hP : 0 < P.natDegree) (hchar : ringChar L = 0 ∨ P.natDegree < ringChar L) {S : Finset L}
    (hS : ∀ t, (derivative P).IsRoot t → P.eval t ∈ S) :
    ∑ c ∈ S, ((P.natDegree : ℤ) - (P - C c).roots.toFinset.card) = P.natDegree - 1 := by
  rw [← sum_sum_rootMultiplicity_sub_one_eq hP hchar hP hS]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun t ht ↦ by
    rw [(mem_roots_sub_C_iff hP).1 ht], ← Nat.cast_sum, sum_rootMultiplicity_eq_natDegree,
    natDegree_sub_C]
  simp

/-- **Riemann–Hurwitz contribution of a fibre of `G ∘ A = H ∘ B` to `A`.** In the setting of
`POLY.Polynomial.lcm_and_gcd_of_comp_eq`, the ramification of `A` over the fibre `G ∘ A = c` is
`∑_{y, x} (s(x) - gcd(s(x), r(y)))`, with `r`, `s` the multiplicities of the roots `y` of
`G - c` and `x` of `H - c`. -/
theorem sum_rootMultiplicity_sub_one_fibre [IsAlgClosed L] [DecidableEq L] {G A H B : L[X]}
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (hG : 0 < G.natDegree)
    (hAH : A.natDegree = H.natDegree) (hcop : Nat.Coprime A.natDegree B.natDegree)
    (hcomp : G.comp A = H.comp B) (hchar : ((G.comp A).natDegree.factorial : L) ≠ 0) (c : L) :
    ∑ t ∈ (G.comp A - C c).roots.toFinset, (((A - C (A.eval t)).rootMultiplicity t : ℤ) - 1) =
      ∑ y ∈ (G - C c).roots.toFinset, ∑ x ∈ (H - C c).roots.toFinset,
        (((H - C c).rootMultiplicity x : ℤ) -
          Nat.gcd ((H - C c).rootMultiplicity x) ((G - C c).rootMultiplicity y)) := by
  obtain ⟨hlcm, hgcd⟩ := lcm_and_gcd_of_comp_eq hA hB hG hAH hcop hcomp hchar c
  have hH : 0 < H.natDegree := hAH ▸ hA
  have hf : 0 < (G.comp A).natDegree := by rw [natDegree_comp]; positivity
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t ↦ (A.eval t, B.eval t))
    (t := (G - C c).roots.toFinset ×ˢ (H - C c).roots.toFinset) fun t ht ↦ by
      rw [mem_roots_sub_C_iff hf, eval_comp] at ht
      rw [Finset.mem_product, mem_roots_sub_C_iff hG, mem_roots_sub_C_iff hH, ht, ← eval_comp,
        ← hcomp, eval_comp, ht]
      exact ⟨rfl, rfl⟩, Finset.sum_product]
  refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  have hyr := (mem_roots_sub_C_iff hG).1 hy
  have hxr := (mem_roots_sub_C_iff hH).1 hx
  set r := (G - C c).rootMultiplicity y
  set s := (H - C c).rootMultiplicity x
  have hr : 0 < r := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hG c)).2 (by
    rw [IsRoot, eval_sub, eval_C, hyr, sub_self])
  have hs : 0 < s := (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hH c)).2 (by
    rw [IsRoot, eval_sub, eval_C, hxr, sub_self])
  have hfil : ((G.comp A - C c).roots.toFinset.filter fun t ↦ (A.eval t, B.eval t) = (y, x)) =
      (G.comp A - C c).roots.toFinset.filter fun t ↦ A.eval t = y ∧ B.eval t = x :=
    Finset.filter_congr fun t _ ↦ by rw [Prod.mk.injEq]
  have hg : 0 < Nat.gcd r s := Nat.gcd_pos_of_pos_left s hr
  have he : ∀ t ∈ (G.comp A - C c).roots.toFinset.filter fun t ↦ A.eval t = y ∧ B.eval t = x,
      (A - C (A.eval t)).rootMultiplicity t = s / Nat.gcd r s := by
    intro t ht
    obtain ⟨ht, hAt, hBt⟩ := Finset.mem_filter.1 ht
    have hroot : (G.comp A - C c).IsRoot t := by
      rw [IsRoot, eval_sub, eval_C, (mem_roots_sub_C_iff hf).1 ht, sub_self]
    have e1 := hlcm t hroot
    rw [rootMultiplicity_comp_sub_C (sub_C_ne_zero_of_natDegree_pos hG c) hA, hAt, hBt] at e1
    rw [hAt]
    refine (Nat.div_eq_of_eq_mul_left hg ?_).symm
    refine Nat.eq_of_mul_eq_mul_left hr ?_
    rw [← mul_assoc, e1, mul_comm _ (Nat.gcd r s), Nat.gcd_mul_lcm]
  rw [hfil, Finset.sum_congr rfl fun t ht ↦ by rw [he t ht], Finset.sum_const,
    hgcd y x (by rw [IsRoot, eval_sub, eval_C, hyr, sub_self])
      (by rw [IsRoot, eval_sub, eval_C, hxr, sub_self]), nsmul_eq_mul, mul_sub,
    ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right r s), Nat.gcd_comm]
  ring

/-- A critical point of `P` gives a critical value of `P ∘ Q`. -/
theorem eval_mem_image_of_isRoot_derivative [IsAlgClosed L] [DecidableEq L] {P Q : L[X]}
    (hQ : 0 < Q.natDegree) (hd : derivative (P.comp Q) ≠ 0) {x : L}
    (hx : (derivative P).IsRoot x) :
    P.eval x ∈ (derivative (P.comp Q)).roots.toFinset.image (P.comp Q).eval := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (Q - C x) (by
    rw [degree_eq_natDegree (sub_C_ne_zero_of_natDegree_pos hQ x), natDegree_sub_C]
    exact_mod_cast hQ.ne')
  rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at ht
  refine Finset.mem_image.2 ⟨t, Multiset.mem_toFinset.2 ((mem_roots hd).2 ?_), ?_⟩
  · rw [IsRoot, derivative_comp, eval_mul, eval_comp, ht, hx.eq_zero, mul_zero]
  · rw [eval_comp, ht]

/-- A critical point of `Q` lies over a critical value of `P ∘ Q`. -/
theorem eval_comp_mem_image_of_isRoot_derivative [DecidableEq L] {P Q : L[X]}
    (hd : derivative (P.comp Q) ≠ 0) {t : L} (ht : (derivative Q).IsRoot t) :
    (P.comp Q).eval t ∈ (derivative (P.comp Q)).roots.toFinset.image (P.comp Q).eval := by
  refine Finset.mem_image.2 ⟨t, Multiset.mem_toFinset.2 ((mem_roots hd).2 ?_), rfl⟩
  rw [IsRoot, derivative_comp, eval_mul, ht.eq_zero, zero_mul]

/-- A sum of positive integers with one term above `1` exceeds the number of terms. -/
theorem card_lt_sum_of_one_lt {ι : Type*} {s : Finset ι} {a : ι → ℕ} (hpos : ∀ x ∈ s, 0 < a x)
    {x₀ : ι} (hx₀ : x₀ ∈ s) (h₀ : 1 < a x₀) : s.card < ∑ x ∈ s, a x := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_lt_sum (fun x hx ↦ hpos x hx) ⟨x₀, hx₀, h₀⟩

/-- The tameness hypothesis `char L = 0 ∨ char L > N` passes to smaller degrees. -/
theorem ringChar_tame_mono {k N : ℕ} (hchar : ringChar L = 0 ∨ N < ringChar L) (hk : k ≤ N) :
    ringChar L = 0 ∨ k < ringChar L := hchar.imp_right hk.trans_lt

/-- **The counting data of `G ∘ A = H ∘ B`** (Zieve–Müller, proof of Ritt's second theorem).
Over an algebraically closed field with `char L = 0` or `char L > mn`, let `G ∘ A = H ∘ B` with
`deg G = deg B = m`, `deg A = deg H = n` coprime and `> 1`. Over the critical values `c` of
`G ∘ A`, the roots of `H - c` and of `G - c` with their multiplicities satisfy the identities of
`POLY.RittCountData`. -/
theorem rittCountData_of_comp_eq [IsAlgClosed L] [DecidableEq L] {m n : ℕ} (hn : 1 < n)
    (hm : 1 < m) (hcop : Nat.Coprime n m) {G A H B : L[X]} (hG : G.natDegree = m)
    (hB : B.natDegree = m) (hA : A.natDegree = n) (hH : H.natDegree = n)
    (hcomp : G.comp A = H.comp B) (hchar : ringChar L = 0 ∨ m * n < ringChar L) :
    RittCountData ((derivative (G.comp A)).roots.toFinset.image (G.comp A).eval)
      (fun c ↦ (H - C c).roots.toFinset) (fun c ↦ (G - C c).roots.toFinset)
      (fun x ↦ (H - C (H.eval x)).rootMultiplicity x)
      (fun y ↦ (G - C (G.eval y)).rootMultiplicity y) n m := by
  have hG0 : 0 < G.natDegree := by omega
  have hA0 : 0 < A.natDegree := by omega
  have hB0 : 0 < B.natDegree := by omega
  have hH0 : 0 < H.natDegree := by omega
  have hfd : (G.comp A).natDegree = m * n := by rw [natDegree_comp, hG, hA]
  have hf0 : 0 < (G.comp A).natDegree := by rw [hfd]; positivity
  have hchf : ringChar L = 0 ∨ (G.comp A).natDegree < ringChar L := hfd ▸ hchar
  have hd : derivative (G.comp A) ≠ 0 := fun h0 ↦ by
    have := natDegree_derivative_of_ringChar hf0 hchf
    rw [h0, natDegree_zero, hfd] at this
    have : 1 < m * n := one_lt_mul_of_le_of_lt hm.le hn
    omega
  have hfact : ((G.comp A).natDegree.factorial : L) ≠ 0 := factorial_ne_zero_of_ringChar hchf
  have hcopAB : Nat.Coprime A.natDegree B.natDegree := by rw [hA, hB]; exact hcop
  have hAH : A.natDegree = H.natDegree := by rw [hA, hH]
  have hBG : B.natDegree = G.natDegree := by rw [hB, hG]
  have hfact' : ((H.comp B).natDegree.factorial : L) ≠ 0 := hcomp ▸ hfact
  have hd' : derivative (H.comp B) ≠ 0 := hcomp ▸ hd
  have hle : ∀ {k}, k ≤ n → k ≤ m * n := fun hk ↦ hk.trans (Nat.le_mul_of_pos_left n (by omega))
  have hle' : ∀ {k}, k ≤ m → k ≤ m * n := fun hk ↦ hk.trans (Nat.le_mul_of_pos_right m (by omega))
  have hroot : ∀ {P : L[X]} {c x : L}, 0 < P.natDegree → x ∈ (P - C c).roots.toFinset →
      0 < (P - C (P.eval x)).rootMultiplicity x := fun hP hx ↦ by
    rw [(mem_roots_sub_C_iff hP).1 hx]
    exact (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hP _)).2
      (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))
  have hsum : ∀ {P : L[X]} (c : L), 0 < P.natDegree →
      ∑ x ∈ (P - C c).roots.toFinset, (P - C (P.eval x)).rootMultiplicity x = P.natDegree :=
    fun c hP ↦ by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(mem_roots_sub_C_iff hP).1 hx],
        sum_rootMultiplicity_eq_natDegree, natDegree_sub_C]
  refine ⟨hn, hm, hcop, fun c _ x hx ↦ hroot hH0 hx, fun c _ y hy ↦ hroot hG0 hy,
    fun c _ ↦ (hsum c hH0).trans hH, fun c _ ↦ (hsum c hG0).trans hG, ?_, ?_, ?_, ?_, ?_⟩
  · have := sum_natDegree_sub_card_roots hH0 (ringChar_tame_mono hchar (hle hH.le))
      fun x hx ↦ hcomp ▸ eval_mem_image_of_isRoot_derivative hB0 hd' hx
    rwa [hH] at this
  · have := sum_natDegree_sub_card_roots hG0 (ringChar_tame_mono hchar (hle' hG.le))
      fun y hy ↦ eval_mem_image_of_isRoot_derivative hA0 hd hy
    rwa [hG] at this
  · have := sum_sum_rootMultiplicity_sub_one_eq hA0 (ringChar_tame_mono hchar (hle hA.le)) hf0
      fun t ht ↦ eval_comp_mem_image_of_isRoot_derivative hd ht
    rw [hA] at this
    rw [← this]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sum_rootMultiplicity_sub_one_fibre hA0 hB0 hG0 hAH hcopAB hcomp hfact c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(mem_roots_sub_C_iff hH0).1 hx, (mem_roots_sub_C_iff hG0).1 hy]
  · have := sum_sum_rootMultiplicity_sub_one_eq hB0 (ringChar_tame_mono hchar (hle' hB.le)) hf0
      fun t ht ↦ hcomp ▸ eval_comp_mem_image_of_isRoot_derivative hd' ht
    rw [hB] at this
    rw [← this]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hcomp, sum_rootMultiplicity_sub_one_fibre hB0 hA0 hH0 hBG hcopAB.symm hcomp.symm
      hfact' c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    rw [(mem_roots_sub_C_iff hH0).1 hx, (mem_roots_sub_C_iff hG0).1 hy]
  · intro c hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hc
    have ht' : (derivative (G.comp A)).IsRoot t := isRoot_of_mem_roots (Multiset.mem_toFinset.1 ht)
    have h2 := (one_lt_rootMultiplicity_sub_C_iff hf0 hd (c := (G.comp A).eval t)).2
      (Finset.mem_filter.2 ⟨ht, rfl⟩)
    have hfr : (G.comp A - C ((G.comp A).eval t)).IsRoot t := by
      rw [IsRoot, eval_sub, eval_C, sub_self]
    rw [((lcm_and_gcd_of_comp_eq hA0 hB0 hG0 hAH hcopAB hcomp hfact _).1 t hfr)] at h2
    have hAt : A.eval t ∈ (G - C ((G.comp A).eval t)).roots.toFinset := by
      rw [mem_roots_sub_C_iff hG0, eval_comp]
    have hBt : B.eval t ∈ (H - C ((G.comp A).eval t)).roots.toFinset := by
      rw [mem_roots_sub_C_iff hH0, ← eval_comp, ← hcomp]
    by_cases h1 : 1 < (H - C ((G.comp A).eval t)).rootMultiplicity (B.eval t)
    · left
      have := card_lt_sum_of_one_lt (fun x hx ↦ hroot hH0 hx) hBt (by
        rwa [(mem_roots_sub_C_iff hH0).1 hBt])
      rw [hsum _ hH0, hH] at this
      exact this
    · right
      have h1' : 1 < (G - C ((G.comp A).eval t)).rootMultiplicity (A.eval t) := by
        by_contra h1'
        have e1 : (H - C ((G.comp A).eval t)).rootMultiplicity (B.eval t) = 1 := by
          have := hroot hH0 hBt
          rw [(mem_roots_sub_C_iff hH0).1 hBt] at this
          omega
        have e2 : (G - C ((G.comp A).eval t)).rootMultiplicity (A.eval t) = 1 := by
          have := hroot hG0 hAt
          rw [(mem_roots_sub_C_iff hG0).1 hAt] at this
          omega
        rw [e1, e2, Nat.lcm_one_left] at h2
        exact lt_irrefl 1 h2
      have := card_lt_sum_of_one_lt (fun y hy ↦ hroot hG0 hy) hAt (by
        rwa [(mem_roots_sub_C_iff hG0).1 hAt])
      rw [hsum _ hG0, hG] at this
      exact this

end Polynomial

end POLY
