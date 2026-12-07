/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.GCD

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The ramification count in Ritt's second theorem

This file proves the combinatorial lemma behind Ritt's second theorem (Zieve–Müller, Lemma A).
Let `G ∘ A = H ∘ B` with `deg A = deg H = n`, `deg B = deg G = m` coprime. For each finite branch
point `cᵢ` let `Xᵢ` be the roots of `H - cᵢ` with multiplicities `a`, and `Yᵢ` the roots of
`G - cᵢ` with multiplicities `b`. The Riemann–Hurwitz formulas for `H`, `G`, `A`, `B`, together
with Abhyankar's lemma for the fibre product, say

* `∑ᵢ (n - |Xᵢ|) = n - 1 = ∑ᵢ ∑_{x ∈ Xᵢ} ∑_{y ∈ Yᵢ} (a(x) - gcd(a(x), b(y)))`,
* `∑ᵢ (m - |Yᵢ|) = m - 1 = ∑ᵢ ∑_{y ∈ Yᵢ} ∑_{x ∈ Xᵢ} (b(y) - gcd(b(y), a(x)))`.

These identities force one of three shapes: a branch point over which `H` has a single root, and
`G` one root of multiplicity prime to `n` and all others of multiplicity divisible by `n`; the
same with `G` and `H` exchanged; or exactly two branch points, all multiplicities at most `2`.

## Main definitions

* `POLY.RittCountData`: the counting identities, as hypotheses on abstract data.

## Main results

* `POLY.RittCountData.trichotomy`: Zieve–Müller, Lemma A.

## References

* M. E. Zieve and P. Müller, *On Ritt's polynomial decomposition theorems*, arXiv:0807.3578
  (2008), Appendix, Lemma A.
-/

public section

open Finset

namespace POLY

variable {ι α β : Type*}

/-- A proper divisor is at most half: if `a > 0` does not divide `b`, then
`2 gcd(a, b) ≤ a`. -/
theorem two_mul_gcd_le_of_not_dvd {a b : ℕ} (ha : 0 < a) (hab : ¬ a ∣ b) :
    2 * Nat.gcd a b ≤ a := by
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a b
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · omega
    · exact absurd (by rw [mul_one] at hk; rw [hk]; exact Nat.gcd_dvd_right a b) hab
  · calc 2 * Nat.gcd a b ≤ Nat.gcd a b * k := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hk2
      _ = a := hk.symm

/-- The counting data of Ritt's second theorem (Zieve–Müller, Lemma A): finite sets `S` of
branch points, `X i`, `Y i` of points over `i` with multiplicities `a`, `b`, for coprime
degrees `n, m > 1`, satisfying the Riemann–Hurwitz identities. -/
structure RittCountData (S : Finset ι) (X : ι → Finset α) (Y : ι → Finset β) (a : α → ℕ)
    (b : β → ℕ) (n m : ℕ) : Prop where
  one_lt_n : 1 < n
  one_lt_m : 1 < m
  coprime : Nat.Coprime n m
  pos_a : ∀ i ∈ S, ∀ x ∈ X i, 0 < a x
  pos_b : ∀ i ∈ S, ∀ y ∈ Y i, 0 < b y
  sum_a : ∀ i ∈ S, ∑ x ∈ X i, a x = n
  sum_b : ∀ i ∈ S, ∑ y ∈ Y i, b y = m
  card_a : ∑ i ∈ S, ((n : ℤ) - (X i).card) = n - 1
  card_b : ∑ i ∈ S, ((m : ℤ) - (Y i).card) = m - 1
  gcd_a : ∑ i ∈ S, ∑ x ∈ X i, ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y)) = n - 1
  gcd_b : ∑ i ∈ S, ∑ y ∈ Y i, ∑ x ∈ X i, ((b y : ℤ) - Nat.gcd (b y) (a x)) = m - 1
  nontriv : ∀ i ∈ S, (X i).card < n ∨ (Y i).card < m

namespace RittCountData

variable {S : Finset ι} {X : ι → Finset α} {Y : ι → Finset β} {a : α → ℕ} {b : β → ℕ}
  {n m : ℕ}

/-- The counting data are symmetric in the two sides. -/
theorem symm (h : RittCountData S X Y a b n m) : RittCountData S Y X b a m n where
  one_lt_n := h.one_lt_m
  one_lt_m := h.one_lt_n
  coprime := h.coprime.symm
  pos_a := h.pos_b
  pos_b := h.pos_a
  sum_a := h.sum_b
  sum_b := h.sum_a
  card_a := h.card_b
  card_b := h.card_a
  gcd_a := h.gcd_b
  gcd_b := h.gcd_a
  nontriv := fun i hi ↦ (h.nontriv i hi).symm

/-- The number of points over a branch point is at most the degree. -/
theorem card_le (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S) : (X i).card ≤ n := by
  rw [← h.sum_a i hi, card_eq_sum_ones]
  exact sum_le_sum fun x hx ↦ h.pos_a i hi x hx

/-- Each term `a(x) - gcd(a(x), b(y))` is nonnegative. -/
theorem sub_gcd_nonneg (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S) {x : α}
    (hx : x ∈ X i) (y : β) : 0 ≤ (a x : ℤ) - Nat.gcd (a x) (b y) := by
  have := Nat.gcd_le_left (b y) (h.pos_a i hi x hx)
  omega

/-- The `i`-th term of the identity `gcd_a` is at most `n - 1`. -/
theorem sum_sub_gcd_le (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S) :
    ∑ x ∈ X i, ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y)) ≤ n - 1 := by
  rw [← h.gcd_a]
  exact single_le_sum (f := fun i ↦ ∑ x ∈ X i, ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y)))
    (fun j hj ↦ sum_nonneg fun x hx ↦ sum_nonneg fun y _ ↦ h.sub_gcd_nonneg hj hx y) hi

/-- **A branch point with a single point on one side** (Zieve–Müller, proof of Lemma A). If
`X i` has one element, then exactly one `y ∈ Y i` has `b(y)` prime to `n`, and `n` divides
`b(y)` for every other `y`. -/
theorem exists_coprime_of_card_eq_one [DecidableEq β] (h : RittCountData S X Y a b n m)
    {i : ι} (hi : i ∈ S) (h1 : (X i).card = 1) :
    ∃ y₀ ∈ Y i, Nat.Coprime (b y₀) n ∧ ∀ y ∈ Y i, y ≠ y₀ → n ∣ b y := by
  obtain ⟨x₀, hx₀⟩ := card_eq_one.1 h1
  have ha : a x₀ = n := by have := h.sum_a i hi; rwa [hx₀, sum_singleton] at this
  have hle := h.sum_sub_gcd_le hi
  rw [hx₀, sum_singleton, ha] at hle
  have hn := h.one_lt_n
  -- at most one `y` with `n ∤ b(y)`
  have huniq : ∀ y₁ ∈ Y i, ∀ y₂ ∈ Y i, ¬ n ∣ b y₁ → ¬ n ∣ b y₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ h₁ h₂
    by_contra hne
    have t1 := two_mul_gcd_le_of_not_dvd (by omega) h₁
    have t2 := two_mul_gcd_le_of_not_dvd (by omega) h₂
    have hpair : ((n : ℤ) - Nat.gcd n (b y₁)) + ((n : ℤ) - Nat.gcd n (b y₂)) ≤
        ∑ y ∈ Y i, ((n : ℤ) - Nat.gcd n (b y)) := by
      rw [← sum_pair (f := fun y ↦ (n : ℤ) - Nat.gcd n (b y)) hne]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ ↦ ?_
      · intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact hy₁
        · rw [mem_singleton.1 hy]; exact hy₂
      · have := Nat.gcd_le_left (b y) (by omega : 0 < n)
        omega
    omega
  -- some `y` has `n ∤ b(y)`, since `n ∤ m`
  obtain ⟨y₀, hy₀, hndvd⟩ : ∃ y₀ ∈ Y i, ¬ n ∣ b y₀ := by
    by_contra! hall
    have hdvd : n ∣ m := h.sum_b i hi ▸ dvd_sum hall
    have := Nat.Coprime.eq_one_of_dvd h.coprime hdvd
    omega
  have hothers : ∀ y ∈ Y i, y ≠ y₀ → n ∣ b y := fun y hy hne ↦
    by_contra fun hy' ↦ hne (huniq y hy y₀ hy₀ hy' hndvd)
  refine ⟨y₀, hy₀, ?_, hothers⟩
  -- `gcd(b(y₀), n)` divides every `b(y)`, hence `m`
  have hdm : Nat.gcd (b y₀) n ∣ m := by
    rw [← h.sum_b i hi]
    refine dvd_sum fun y hy ↦ ?_
    rcases eq_or_ne y y₀ with rfl | hne
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (hothers y hy hne)
  exact Nat.eq_one_of_dvd_one (h.coprime ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hdm)

end RittCountData

/-- The defect `|X i| - n + ∑_{x, y} (a(x) - gcd(a(x), b(y)))` of the branch point `i`; the
defects add up to `0`. -/
def zDefect (X : ι → Finset α) (Y : ι → Finset β) (a : α → ℕ) (b : β → ℕ) (n : ℕ) (i : ι) : ℤ :=
  (X i).card - n + ∑ x ∈ X i, ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y))

namespace RittCountData

variable {S : Finset ι} {X : ι → Finset α} {Y : ι → Finset β} {a : α → ℕ} {b : β → ℕ}
  {n m : ℕ}

/-- The defects add up to `0`. -/
theorem sum_zDefect (h : RittCountData S X Y a b n m) : ∑ i ∈ S, zDefect X Y a b n i = 0 := by
  simp only [zDefect, sum_add_distrib, h.gcd_a]
  have := h.card_a
  rw [sum_sub_distrib] at this ⊢
  linarith

/-- If all `b(y) = 1` on `Y i`, the double sum of `gcd_a` at `i` is `|Y i| (n - |X i|)`. -/
theorem sum_sub_gcd_of_forall_eq_one (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S)
    (hb : ∀ y ∈ Y i, b y = 1) :
    ∑ x ∈ X i, ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y)) = (Y i).card * (n - (X i).card) := by
  have h1 : ∀ x ∈ X i, ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y)) =
      (Y i).card * ((a x : ℤ) - 1) := fun x _ ↦ by
    rw [sum_congr rfl fun y hy ↦ by rw [hb y hy, Nat.gcd_one_right, Nat.cast_one], sum_const,
      nsmul_eq_mul]
  rw [sum_congr rfl h1, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← Nat.cast_sum, h.sum_a i hi]

/-- If `|Y i| = m`, all multiplicities `b(y)` are `1`. -/
theorem eq_one_of_card_eq (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S)
    (hY : (Y i).card = m) : ∀ y ∈ Y i, b y = 1 := by
  have hsum : ∑ y ∈ Y i, (b y - 1) = 0 := by
    have h1 := h.sum_b i hi
    have h2 : ∑ y ∈ Y i, (b y - 1) + ∑ y ∈ Y i, 1 = ∑ y ∈ Y i, b y := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y hy ↦ Nat.sub_add_cancel (h.pos_b i hi y hy)
    rw [sum_const, smul_eq_mul, mul_one, hY, h1] at h2
    omega
  intro y hy
  have := (sum_eq_zero_iff.1 hsum) y hy
  have := h.pos_b i hi y hy
  omega

/-- **One branch point in the case of vanishing defects** (Zieve–Müller, proof of Lemma A). If
the defect at `i` vanishes, `|X i| < n` and `|Y i| ≥ 2`, then `2 |Y i| ≤ m + 1`, and in case of
equality all multiplicities over `i` are at most `2`. -/
theorem two_mul_card_le_of_zDefect_eq_zero [DecidableEq β] (h : RittCountData S X Y a b n m)
    {i : ι} (hi : i ∈ S) (hZ : zDefect X Y a b n i = 0) (hXn : (X i).card < n)
    (hY2 : 2 ≤ (Y i).card) :
    2 * (Y i).card ≤ m + 1 ∧ (2 * (Y i).card = m + 1 →
      (∀ y ∈ Y i, b y ≤ 2) ∧ ∀ x ∈ X i, a x ≤ 2) := by
  have hsumb := h.sum_b i hi
  by_cases h1 : ∃ y₁ ∈ Y i, b y₁ = 1
  · obtain ⟨y₁, hy₁, hb₁⟩ := h1
    -- the `y₁`-terms already give `n - |X i|`
    have hterm : ∑ x ∈ X i, ((a x : ℤ) - Nat.gcd (a x) (b y₁)) = n - (X i).card := by
      rw [sum_congr rfl fun x _ ↦ by rw [hb₁, Nat.gcd_one_right, Nat.cast_one],
        sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum, h.sum_a i hi]
    have hrest : ∑ y ∈ (Y i).erase y₁, ∑ x ∈ X i, ((a x : ℤ) - Nat.gcd (a x) (b y)) = 0 := by
      have := hZ
      rw [zDefect, sum_comm, ← add_sum_erase _ _ hy₁, hterm] at this
      linarith
    have hdvd : ∀ y ∈ (Y i).erase y₁, ∀ x ∈ X i, a x ∣ b y := fun y hy x hx ↦ by
      have h0 := (sum_eq_zero_iff_of_nonneg fun y _ ↦ sum_nonneg fun x hx ↦
        h.sub_gcd_nonneg hi hx y).1 hrest y hy
      have h00 := (sum_eq_zero_iff_of_nonneg fun x hx ↦ h.sub_gcd_nonneg hi hx y).1 h0 x hx
      exact Nat.gcd_eq_left_iff_dvd.1 (by omega)
    -- some `a(x)` is at least `2`
    obtain ⟨x₀, hx₀, hax₀⟩ : ∃ x₀ ∈ X i, 2 ≤ a x₀ := by
      by_contra! hall
      have : ∑ x ∈ X i, a x = ∑ x ∈ X i, 1 := sum_congr rfl fun x hx ↦ by
        have := h.pos_a i hi x hx; have := hall x hx; omega
      rw [h.sum_a i hi, sum_const, smul_eq_mul, mul_one] at this
      omega
    have hb2 : ∀ y ∈ (Y i).erase y₁, 2 ≤ b y := fun y hy ↦
      hax₀.trans (Nat.le_of_dvd (h.pos_b i hi y (mem_of_mem_erase hy)) (hdvd y hy x₀ hx₀))
    have hsplit := add_sum_erase (Y i) b hy₁
    rw [hsumb, hb₁] at hsplit
    have hge : 2 * ((Y i).erase y₁).card ≤ ∑ y ∈ (Y i).erase y₁, b y := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum hb2
    have hcard := card_erase_of_mem hy₁
    refine ⟨by omega, fun heq ↦ ?_⟩
    -- equality: all `b(y) = 2` off `y₁`
    have hsum2 : ∑ y ∈ (Y i).erase y₁, (b y - 2) = 0 := by
      have e : ∑ y ∈ (Y i).erase y₁, (b y - 2) + ∑ y ∈ (Y i).erase y₁, 2 =
          ∑ y ∈ (Y i).erase y₁, b y := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y hy ↦ Nat.sub_add_cancel (hb2 y hy)
      rw [sum_const, smul_eq_mul] at e
      omega
    have hbeq : ∀ y ∈ (Y i).erase y₁, b y = 2 := fun y hy ↦ by
      have := (sum_eq_zero_iff.1 hsum2) y hy; have := hb2 y hy; omega
    obtain ⟨y₂, hy₂⟩ : ((Y i).erase y₁).Nonempty := by
      rw [← card_pos]; omega
    refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · rcases eq_or_ne y y₁ with rfl | hne
      · omega
      · exact (hbeq y (mem_erase.2 ⟨hne, hy⟩)).le
    · exact Nat.le_of_dvd two_pos (hbeq y₂ hy₂ ▸ hdvd y₂ hy₂ x hx)
  · push Not at h1
    have hb2 : ∀ y ∈ Y i, 2 ≤ b y := fun y hy ↦ by
      have := h.pos_b i hi y hy; have := h1 y hy; omega
    have hge : 2 * (Y i).card ≤ ∑ y ∈ Y i, b y := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum hb2
    exact ⟨by omega, fun heq ↦ by omega⟩

/-- At least two branch points have fewer than `n` points on the `X`-side, when every
branch point has at least two points there. -/
theorem exists_two_card_lt (h : RittCountData S X Y a b n m)
    (hX2 : ∀ i ∈ S, 2 ≤ (X i).card) :
    ∃ i₁ ∈ S, ∃ i₂ ∈ S, i₁ ≠ i₂ ∧ (X i₁).card < n ∧ (X i₂).card < n := by
  classical
  set T := S.filter fun i ↦ (X i).card < n
  have hn := h.one_lt_n
  have hT : ∑ i ∈ T, ((n : ℤ) - (X i).card) = n - 1 := by
    rw [← h.card_a, sum_filter]
    refine sum_congr rfl fun i hi ↦ ?_
    split_ifs with hlt
    · rfl
    · have := h.card_le hi; rw [show (X i).card = n by omega]; ring
  have hle : ∑ i ∈ T, ((n : ℤ) - (X i).card) ≤ T.card * (n - 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi ↦ by
      have := hX2 i (mem_filter.1 hi).1; linarith [(by exact_mod_cast this :
        (2 : ℤ) ≤ (X i).card)]
  have hT2 : 1 < T.card := by
    by_contra! h1
    have : (T.card : ℤ) ≤ 1 := by exact_mod_cast h1
    nlinarith
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := one_lt_card.1 hT2
  exact ⟨i₁, (mem_filter.1 hi₁).1, i₂, (mem_filter.1 hi₂).1, hne, (mem_filter.1 hi₁).2,
    (mem_filter.1 hi₂).2⟩

/-- **The case of vanishing defects** (Zieve–Müller, proof of Lemma A). If the defect vanishes
at every branch point and every branch point has at least two points on each side, then there
are exactly two branch points and all multiplicities are at most `2`. -/
theorem card_eq_two_of_zDefect_eq_zero [DecidableEq ι] [DecidableEq β]
    (h : RittCountData S X Y a b n m)
    (hX2 : ∀ i ∈ S, 2 ≤ (X i).card) (hY2 : ∀ i ∈ S, 2 ≤ (Y i).card)
    (hZ : ∀ i ∈ S, zDefect X Y a b n i = 0) :
    S.card = 2 ∧ ∀ i ∈ S, (∀ x ∈ X i, a x ≤ 2) ∧ ∀ y ∈ Y i, b y ≤ 2 := by
  obtain ⟨i₁, hi₁, i₂, hi₂, hne, h₁, h₂⟩ := h.exists_two_card_lt hX2
  obtain ⟨t₁, e₁⟩ := h.two_mul_card_le_of_zDefect_eq_zero hi₁ (hZ i₁ hi₁) h₁ (hY2 i₁ hi₁)
  obtain ⟨t₂, e₂⟩ := h.two_mul_card_le_of_zDefect_eq_zero hi₂ (hZ i₂ hi₂) h₂ (hY2 i₂ hi₂)
  have hi₂' : i₂ ∈ S.erase i₁ := mem_erase.2 ⟨hne.symm, hi₂⟩
  set R := (S.erase i₁).erase i₂
  have hsum := h.card_b
  rw [← add_sum_erase S _ hi₁, ← add_sum_erase (S.erase i₁) _ hi₂'] at hsum
  have hR0 : ∀ j ∈ R, 0 ≤ (m : ℤ) - (Y j).card := fun j hj ↦ by
    have hj := mem_of_mem_erase (mem_of_mem_erase hj)
    have := h.symm.card_le hj
    omega
  have hRnn := sum_nonneg hR0
  have ht₁ : (2 * (Y i₁).card : ℤ) ≤ m + 1 := by exact_mod_cast t₁
  have ht₂ : (2 * (Y i₂).card : ℤ) ≤ m + 1 := by exact_mod_cast t₂
  have hRsum : ∑ j ∈ R, ((m : ℤ) - (Y j).card) = 0 := by linarith
  have heq₁ : 2 * (Y i₁).card = m + 1 := by
    have : (2 * (Y i₁).card : ℤ) = m + 1 := by linarith
    exact_mod_cast this
  have heq₂ : 2 * (Y i₂).card = m + 1 := by
    have : (2 * (Y i₂).card : ℤ) = m + 1 := by linarith
    exact_mod_cast this
  -- no further branch points
  have hRe : R = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj ↦ ?_
    have hjS := mem_of_mem_erase (mem_of_mem_erase hj)
    have hYj : (Y j).card = m := by
      have := (sum_eq_zero_iff_of_nonneg hR0).1 hRsum j hj
      omega
    have hZj := hZ j hjS
    rw [zDefect, h.sum_sub_gcd_of_forall_eq_one hjS (h.eq_one_of_card_eq hjS hYj), hYj] at hZj
    have hm := h.one_lt_m
    have hXj : (X j).card = n := by
      have hXle := h.card_le hjS
      have : ((m : ℤ) - 1) * ((n : ℤ) - (X j).card) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · omega
      · omega
    rcases h.nontriv j hjS with h0 | h0 <;> omega
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have c1 := card_erase_of_mem hi₁
    have c2 : R.card = (S.erase i₁).card - 1 := card_erase_of_mem hi₂'
    rw [hRe, card_empty] at c2
    have := card_pos.2 ⟨i₂, hi₂'⟩
    omega
  · rcases eq_or_ne i i₁ with rfl | hne₁
    · exact (e₁ heq₁).symm
    rcases eq_or_ne i i₂ with rfl | hne₂
    · exact (e₂ heq₂).symm
    exact absurd (hRe ▸ mem_erase.2 ⟨hne₂, mem_erase.2 ⟨hne₁, hi⟩⟩ : i ∈ (∅ : Finset ι))
      (notMem_empty i)

/-- A negative defect at `i` excludes multiplicity `1` on the `Y`-side, so `2 |Y i| ≤ m`. -/
theorem two_mul_card_le_of_zDefect_neg (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S)
    (hZ : zDefect X Y a b n i < 0) : 2 * (Y i).card ≤ m := by
  have hb2 : ∀ y ∈ Y i, 2 ≤ b y := by
    intro y hy
    have hpos := h.pos_b i hi y hy
    by_contra hlt
    have hb1 : b y = 1 := by omega
    have hterm : ∑ x ∈ X i, ((a x : ℤ) - Nat.gcd (a x) (b y)) = n - (X i).card := by
      rw [sum_congr rfl fun x _ ↦ by rw [hb1, Nat.gcd_one_right, Nat.cast_one],
        sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum, h.sum_a i hi]
    have hge : ∑ x ∈ X i, ((a x : ℤ) - Nat.gcd (a x) (b y)) ≤
        ∑ x ∈ X i, ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y)) := by
      rw [sum_comm]
      exact single_le_sum (f := fun y ↦ ∑ x ∈ X i, ((a x : ℤ) - Nat.gcd (a x) (b y)))
        (fun y _ ↦ sum_nonneg fun x hx ↦ h.sub_gcd_nonneg hi hx y) hy
    rw [zDefect] at hZ
    linarith
  rw [← h.sum_b i hi, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum hb2

/-- The double sum of `gcd(a(x), b(y))` over a branch point is at most `n |Y i|`. -/
theorem sum_sum_gcd_le (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S) :
    ∑ x ∈ X i, ∑ y ∈ Y i, (Nat.gcd (a x) (b y) : ℤ) ≤ n * (Y i).card := by
  calc ∑ x ∈ X i, ∑ y ∈ Y i, (Nat.gcd (a x) (b y) : ℤ) ≤ ∑ x ∈ X i, ∑ y ∈ Y i, (a x : ℤ) :=
        sum_le_sum fun x hx ↦ sum_le_sum fun y _ ↦ by
          exact_mod_cast Nat.gcd_le_left (b y) (h.pos_a i hi x hx)
    _ = n * (Y i).card := by
        simp only [sum_const, nsmul_eq_mul]
        rw [← mul_sum, ← Nat.cast_sum, h.sum_a i hi, mul_comm]

/-- **Riemann–Hurwitz for `f = G ∘ A`** in the counting data (Zieve–Müller, (P2)):
`∑ᵢ (nm - ∑_{x, y} gcd(a(x), b(y))) = nm - 1`. -/
theorem sum_sub_sum_sum_gcd (h : RittCountData S X Y a b n m) :
    ∑ i ∈ S, ((n * m : ℤ) - ∑ x ∈ X i, ∑ y ∈ Y i, (Nat.gcd (a x) (b y) : ℤ)) = n * m - 1 := by
  have e1 : ∀ i ∈ S, (n * m : ℤ) - ∑ x ∈ X i, ∑ y ∈ Y i, (Nat.gcd (a x) (b y) : ℤ) =
      ∑ y ∈ Y i, ∑ x ∈ X i, ((b y : ℤ) - Nat.gcd (b y) (a x)) +
        m * ((n : ℤ) - (X i).card) := by
    intro i hi
    have hn : (n : ℤ) = ∑ x ∈ X i, (a x : ℤ) := by rw [← Nat.cast_sum, h.sum_a i hi]
    have hm : (m : ℤ) = ∑ y ∈ Y i, (b y : ℤ) := by rw [← Nat.cast_sum, h.sum_b i hi]
    have hX : ((X i).card : ℤ) = ∑ x ∈ X i, (1 : ℤ) := by simp
    have A1 : (n * m : ℤ) = ∑ x ∈ X i, ∑ y ∈ Y i, (a x : ℤ) * b y := by
      rw [hn, hm, sum_mul_sum]
    have A2 : (m : ℤ) * ((n : ℤ) - (X i).card) =
        ∑ x ∈ X i, ∑ y ∈ Y i, (b y : ℤ) * ((a x : ℤ) - 1) := by
      rw [hm, hn, hX, ← sum_sub_distrib, sum_mul_sum, sum_comm]
    have A3 : ∑ y ∈ Y i, ∑ x ∈ X i, ((b y : ℤ) - Nat.gcd (b y) (a x)) =
        ∑ x ∈ X i, ∑ y ∈ Y i, ((b y : ℤ) - Nat.gcd (a x) (b y)) := by
      rw [sum_comm]
      simp only [Nat.gcd_comm]
    rw [A1, A2, A3, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    ring
  rw [sum_congr rfl e1, sum_add_distrib, ← mul_sum, h.card_a, h.gcd_b]
  ring

/-- The terms of `POLY.RittCountData.sum_sub_sum_sum_gcd` are nonnegative. -/
theorem sum_sum_gcd_le_mul (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S) :
    ∑ x ∈ X i, ∑ y ∈ Y i, (Nat.gcd (a x) (b y) : ℤ) ≤ n * m := by
  refine (h.sum_sum_gcd_le hi).trans ?_
  have := h.symm.card_le hi
  have : ((Y i).card : ℤ) ≤ m := by exact_mod_cast this
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)

/-- Two branch points with negative defects on opposite sides coincide (Zieve–Müller, proof of
Lemma A, via `POLY.RittCountData.sum_sub_sum_sum_gcd`). -/
theorem eq_of_zDefect_neg [DecidableEq ι] (h : RittCountData S X Y a b n m) {i I : ι}
    (hi : i ∈ S) (hI : I ∈ S) (hZ : zDefect X Y a b n i < 0) (hY : zDefect Y X b a m I < 0) :
    i = I := by
  by_contra hne
  have t1 : (2 * (Y i).card : ℤ) ≤ m := by exact_mod_cast h.two_mul_card_le_of_zDefect_neg hi hZ
  have t2 : (2 * (X I).card : ℤ) ≤ n := by
    exact_mod_cast h.symm.two_mul_card_le_of_zDefect_neg hI hY
  have g1 := h.sum_sum_gcd_le hi
  have g2 := h.symm.sum_sum_gcd_le hI
  rw [sum_comm] at g2
  simp only [Nat.gcd_comm (b _)] at g2
  have hP := h.sum_sub_sum_sum_gcd
  have hI' : I ∈ S.erase i := mem_erase.2 ⟨Ne.symm hne, hI⟩
  rw [← add_sum_erase S _ hi, ← add_sum_erase (S.erase i) _ hI'] at hP
  have hrest := sum_nonneg fun j (hj : j ∈ (S.erase i).erase I) ↦
    sub_nonneg.2 (h.sum_sum_gcd_le_mul (mem_of_mem_erase (mem_of_mem_erase hj)))
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- From a negative defect at `i`: some `x₂ ∈ X i` has `2 gcd(b(y), a(x₂)) ≤ b(y)` for every
`y ∈ Y i` (Zieve–Müller, proof of Lemma A: a common divisor `D > 1` of one `a(x₁)` and all
`b(y)` does not divide all `a(x)`). -/
theorem exists_two_mul_gcd_le_of_zDefect_neg [DecidableEq β] (h : RittCountData S X Y a b n m)
    {i : ι} (hi : i ∈ S) (hZ : zDefect X Y a b n i < 0) :
    ∃ x₂ ∈ X i, ∀ y ∈ Y i, 2 * Nat.gcd (b y) (a x₂) ≤ b y := by
  -- a point `x₁` with negative contribution
  have hZsum : zDefect X Y a b n i =
      ∑ x ∈ X i, (1 - (a x : ℤ) + ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y))) := by
    rw [zDefect, sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum, h.sum_a i hi]
    simp
  obtain ⟨x₁, hx₁, hz₁⟩ := exists_lt_of_sum_lt (s := X i) (g := fun _ ↦ (0 : ℤ))
    (f := fun x ↦ 1 - (a x : ℤ) + ∑ y ∈ Y i, ((a x : ℤ) - Nat.gcd (a x) (b y)))
    (by rw [sum_const_zero, ← hZsum]; exact hZ)
  have hax := h.pos_a i hi x₁ hx₁
  have hnn := fun y ↦ h.sub_gcd_nonneg hi hx₁ y
  -- a common divisor `D > 1` of `a(x₁)` and all `b(y)`
  obtain ⟨D, hD1, -, hDb⟩ : ∃ D, 1 < D ∧ D ∣ a x₁ ∧ ∀ y ∈ Y i, D ∣ b y := by
    by_cases hall : ∀ y ∈ Y i, a x₁ ∣ b y
    · refine ⟨a x₁, ?_, dvd_rfl, hall⟩
      by_contra h1
      have h1' : a x₁ = 1 := by omega
      rw [h1'] at hz₁
      simp at hz₁
    · push Not at hall
      obtain ⟨y', hy', hndvd⟩ := hall
      have hy'le := single_le_sum (fun y _ ↦ hnn y) hy'
      have hothers : ∀ y ∈ Y i, y ≠ y' → a x₁ ∣ b y := by
        intro y hy hne
        by_contra hnd
        have t1 := two_mul_gcd_le_of_not_dvd hax hndvd
        have t2 := two_mul_gcd_le_of_not_dvd hax hnd
        have hpair : ((a x₁ : ℤ) - Nat.gcd (a x₁) (b y)) + ((a x₁ : ℤ) - Nat.gcd (a x₁) (b y'))
            ≤ ∑ y ∈ Y i, ((a x₁ : ℤ) - Nat.gcd (a x₁) (b y)) := by
          rw [← sum_pair (f := fun y ↦ (a x₁ : ℤ) - Nat.gcd (a x₁) (b y)) hne]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ ↦ hnn y
          intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact hy
          · rw [mem_singleton.1 hz]; exact hy'
        omega
      refine ⟨Nat.gcd (a x₁) (b y'), ?_, Nat.gcd_dvd_left _ _, fun y hy ↦ ?_⟩
      · have hg0 := Nat.gcd_pos_of_pos_left (b y') hax
        by_contra h1
        have h1' : Nat.gcd (a x₁) (b y') = 1 := by omega
        rw [h1'] at hy'le
        omega
      · rcases eq_or_ne y y' with rfl | hne
        · exact Nat.gcd_dvd_right _ _
        · exact (Nat.gcd_dvd_left _ _).trans (hothers y hy hne)
  -- `D ∤ n`, so some `a(x₂)` is not divisible by `D`
  have hDm : D ∣ m := h.sum_b i hi ▸ dvd_sum hDb
  obtain ⟨x₂, hx₂, hx₂D⟩ : ∃ x₂ ∈ X i, ¬ D ∣ a x₂ := by
    by_contra! hall
    have hDn : D ∣ n := h.sum_a i hi ▸ dvd_sum hall
    have := Nat.dvd_gcd hDn hDm
    rw [h.coprime] at this
    have := Nat.le_of_dvd one_pos this
    omega
  exact ⟨x₂, hx₂, fun y hy ↦ two_mul_gcd_le_of_not_dvd (h.pos_b i hi y hy)
    fun hd ↦ hx₂D ((hDb y hy).trans hd)⟩

/-- A lower bound for the defect on the `Y`-side at `i`, given `x₂` as in
`POLY.RittCountData.exists_two_mul_gcd_le_of_zDefect_neg`. -/
theorem two_mul_card_sub_le_two_mul_zDefect (h : RittCountData S X Y a b n m) {i : ι}
    (hi : i ∈ S) {x₂ : α} (hx₂ : x₂ ∈ X i)
    (hg : ∀ y ∈ Y i, 2 * Nat.gcd (b y) (a x₂) ≤ b y) :
    2 * ((Y i).card : ℤ) - m ≤ 2 * zDefect Y X b a m i := by
  have h1 : ∑ y ∈ Y i, ((b y : ℤ) - Nat.gcd (b y) (a x₂)) ≤
      ∑ y ∈ Y i, ∑ x ∈ X i, ((b y : ℤ) - Nat.gcd (b y) (a x)) :=
    sum_le_sum fun y hy ↦ single_le_sum (f := fun x ↦ (b y : ℤ) - Nat.gcd (b y) (a x))
      (fun x _ ↦ h.symm.sub_gcd_nonneg hi hy x) hx₂
  have h2 : (m : ℤ) ≤ 2 * ∑ y ∈ Y i, ((b y : ℤ) - Nat.gcd (b y) (a x₂)) := by
    have hm : (m : ℤ) = ∑ y ∈ Y i, (b y : ℤ) := by rw [← Nat.cast_sum, h.sum_b i hi]
    rw [mul_sum, hm]
    exact sum_le_sum fun y hy ↦ by have := hg y hy; omega
  rw [zDefect]
  linarith

/-- Many points of multiplicity `1`: `2 |X j| ≤ n + #{x ∈ X j | a(x) = 1}`. -/
theorem two_mul_card_le_add_card_filter (h : RittCountData S X Y a b n m) {j : ι} (hj : j ∈ S) :
    2 * (X j).card ≤ n + ((X j).filter (a · = 1)).card := by
  have hsplit := sum_filter_add_sum_filter_not (X j) (a · = 1) a
  have hcard := card_filter_add_card_filter_not (s := X j) (p := (a · = 1))
  have h1 : ∑ x ∈ (X j).filter (a · = 1), a x = ((X j).filter (a · = 1)).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun x hx ↦ (mem_filter.1 hx).2
  have h2 : 2 * ((X j).filter (¬ a · = 1)).card ≤ ∑ x ∈ (X j).filter (¬ a · = 1), a x := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨hxX, hx1⟩ := mem_filter.1 hx
    have := h.pos_a j hj x hxX
    omega
  rw [h.sum_a j hj] at hsplit
  omega

/-- A lower bound for the defect on the `Y`-side from the points of multiplicity `1` on the
`X`-side: `(o - 1)(m - |Y j|) ≤ Y(j)` with `o = #{x ∈ X j | a(x) = 1}`. -/
theorem card_filter_mul_le_zDefect (h : RittCountData S X Y a b n m) {j : ι} (hj : j ∈ S) :
    (((X j).filter (a · = 1)).card - 1 : ℤ) * ((m : ℤ) - (Y j).card) ≤
      zDefect Y X b a m j := by
  set o := ((X j).filter (a · = 1)).card
  have h1 : ∀ y ∈ Y j, (o : ℤ) * ((b y : ℤ) - 1) ≤
      ∑ x ∈ X j, ((b y : ℤ) - Nat.gcd (b y) (a x)) := fun y hy ↦ by
    calc (o : ℤ) * ((b y : ℤ) - 1) = ∑ x ∈ (X j).filter (a · = 1),
          ((b y : ℤ) - Nat.gcd (b y) (a x)) := by
          rw [sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2, Nat.gcd_one_right,
            Nat.cast_one], sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun x hx _ ↦ h.symm.sub_gcd_nonneg hj hy x
  have h2 := sum_le_sum h1
  rw [← mul_sum, sum_sub_distrib, ← Nat.cast_sum, h.sum_b j hj, sum_const, nsmul_eq_mul,
    mul_one] at h2
  rw [zDefect]
  linarith

/-- **The key inequality** (Zieve–Müller, end of the proof of Lemma A). Suppose the defect at
`i` is negative, `2 |X i| ≤ n`, every branch point has at least two points on the `Y`-side, and
the defects on the `Y`-side are nonnegative away from `i`. Then
`2 + 2 γ ≤ δ` with `γ = 2 (n - |X i|) - n` and `δ = 2 (m - |Y i|) - m`. -/
theorem two_add_le_of_zDefect_neg [DecidableEq ι] [DecidableEq β]
    (h : RittCountData S X Y a b n m) (hY2 : ∀ i ∈ S, 2 ≤ (Y i).card) {i : ι} (hi : i ∈ S)
    (hZ : zDefect X Y a b n i < 0) (hXhalf : 2 * (X i).card ≤ n)
    (hoth : ∀ j ∈ S, j ≠ i → 0 ≤ zDefect Y X b a m j) :
    2 + 2 * (2 * ((n : ℤ) - (X i).card) - n) ≤ 2 * ((m : ℤ) - (Y i).card) - m := by
  obtain ⟨x₂, hx₂, hg⟩ := h.exists_two_mul_gcd_le_of_zDefect_neg hi hZ
  have hYi := h.two_mul_card_sub_le_two_mul_zDefect hi hx₂ hg
  have hsum0 := h.symm.sum_zDefect
  rw [← add_sum_erase _ _ hi] at hsum0
  have hcb := h.card_b
  rw [← add_sum_erase _ _ hi] at hcb
  have hYi2 : (2 : ℤ) ≤ (Y i).card := by exact_mod_cast hY2 i hi
  obtain ⟨j, hj, hjlt⟩ := exists_lt_of_sum_lt (s := S.erase i) (f := fun _ ↦ (0 : ℤ))
    (g := fun j ↦ (m : ℤ) - (Y j).card) (by rw [sum_const_zero]; linarith)
  have hjS := mem_of_mem_erase hj
  have hYj : zDefect Y X b a m j ≤ -zDefect Y X b a m i := by
    have := single_le_sum (f := fun j ↦ zDefect Y X b a m j)
      (fun k hk ↦ hoth k (mem_of_mem_erase hk) (ne_of_mem_erase hk)) hj
    linarith
  have hca := h.card_a
  rw [← add_sum_erase _ _ hi] at hca
  have hXj := single_le_sum (f := fun k ↦ (n : ℤ) - (X k).card)
    (fun k hk ↦ by have := h.card_le (mem_of_mem_erase hk); omega) hj
  have ho : (2 * (X j).card : ℤ) ≤ n + ((X j).filter (a · = 1)).card := by
    exact_mod_cast h.two_mul_card_le_add_card_filter hjS
  have hZj := h.card_filter_mul_le_zDefect hjS
  have hγ : (0 : ℤ) ≤ 2 * ((n : ℤ) - (X i).card) - n := by
    have : (2 * (X i).card : ℤ) ≤ n := by exact_mod_cast hXhalf
    linarith
  nlinarith

/-- A negative defect exists unless all defects vanish. -/
theorem exists_zDefect_neg (h : RittCountData S X Y a b n m)
    (hne : ¬ ∀ i ∈ S, zDefect X Y a b n i = 0) : ∃ i ∈ S, zDefect X Y a b n i < 0 := by
  by_contra! hall
  exact hne ((sum_eq_zero_iff_of_nonneg hall).1 h.sum_zDefect)

/-- Every branch point has a point on each side. -/
theorem one_le_card (h : RittCountData S X Y a b n m) {i : ι} (hi : i ∈ S) :
    1 ≤ (X i).card := by
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
  rintro hX
  have := h.sum_a i hi
  rw [hX, sum_empty] at this
  have := h.one_lt_n
  omega

/-- **Zieve–Müller, Lemma A.** Counting data for coprime `n, m > 1` have one of three shapes:

* some branch point has a single point `x₀` on the `X`-side (so `a(x₀) = n`), and on the
  `Y`-side one `b(y₀)` prime to `n` and all other `b(y)` divisible by `n`;
* the same with the sides exchanged;
* there are exactly two branch points, and all multiplicities are at most `2`. -/
theorem trichotomy [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    (h : RittCountData S X Y a b n m) :
    (∃ i ∈ S, (X i).card = 1 ∧ ∃ y₀ ∈ Y i, Nat.Coprime (b y₀) n ∧
        ∀ y ∈ Y i, y ≠ y₀ → n ∣ b y) ∨
      (∃ i ∈ S, (Y i).card = 1 ∧ ∃ x₀ ∈ X i, Nat.Coprime (a x₀) m ∧
        ∀ x ∈ X i, x ≠ x₀ → m ∣ a x) ∨
      (S.card = 2 ∧ ∀ i ∈ S, (∀ x ∈ X i, a x ≤ 2) ∧ ∀ y ∈ Y i, b y ≤ 2) := by
  by_cases h1 : ∃ i ∈ S, (X i).card = 1
  · obtain ⟨i, hi, h1⟩ := h1
    exact Or.inl ⟨i, hi, h1, h.exists_coprime_of_card_eq_one hi h1⟩
  by_cases h2 : ∃ i ∈ S, (Y i).card = 1
  · obtain ⟨i, hi, h2⟩ := h2
    exact Or.inr (Or.inl ⟨i, hi, h2, h.symm.exists_coprime_of_card_eq_one hi h2⟩)
  push Not at h1 h2
  have hX2 : ∀ i ∈ S, 2 ≤ (X i).card := fun i hi ↦ by
    have := h.one_le_card hi; have := h1 i hi; omega
  have hY2 : ∀ i ∈ S, 2 ≤ (Y i).card := fun i hi ↦ by
    have := h.symm.one_le_card hi; have := h2 i hi; omega
  right; right
  by_cases hZ : ∀ i ∈ S, zDefect X Y a b n i = 0
  · exact h.card_eq_two_of_zDefect_eq_zero hX2 hY2 hZ
  by_cases hY : ∀ i ∈ S, zDefect Y X b a m i = 0
  · obtain ⟨hc, hb⟩ := h.symm.card_eq_two_of_zDefect_eq_zero hY2 hX2 hY
    exact ⟨hc, fun i hi ↦ (hb i hi).symm⟩
  exfalso
  obtain ⟨i, hi, hZi⟩ := h.exists_zDefect_neg hZ
  obtain ⟨I, hI, hYI⟩ := h.symm.exists_zDefect_neg hY
  obtain rfl := h.eq_of_zDefect_neg hi hI hZi hYI
  have hothY : ∀ j ∈ S, j ≠ i → 0 ≤ zDefect Y X b a m j := fun j hj hji ↦
    not_lt.1 fun hlt ↦ hji (h.eq_of_zDefect_neg hi hj hZi hlt).symm
  have hothX : ∀ j ∈ S, j ≠ i → 0 ≤ zDefect X Y a b n j := fun j hj hji ↦
    not_lt.1 fun hlt ↦ hji (h.eq_of_zDefect_neg hj hi hlt hYI)
  have e1 := h.two_add_le_of_zDefect_neg hY2 hi hZi
    (h.symm.two_mul_card_le_of_zDefect_neg hi hYI) hothY
  have e2 := h.symm.two_add_le_of_zDefect_neg hX2 hi hYI
    (h.two_mul_card_le_of_zDefect_neg hi hZi) hothX
  have t1 : (2 * (Y i).card : ℤ) ≤ m := by exact_mod_cast h.two_mul_card_le_of_zDefect_neg hi hZi
  linarith

end RittCountData

end POLY
