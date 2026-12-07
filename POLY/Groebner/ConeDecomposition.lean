/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# Cone decompositions at the level of Hilbert functions

A *cone* `h · F[u]` in a polynomial ring, with `h` a monomial and `u` a set of variables, has
`(#u multichoose (z - deg h))` monomials of degree `z ≥ deg h`. Dubé's degree bound for Gröbner
bases decomposes the polynomial ring into finitely many cones and controls their degrees through
the Hilbert function alone. Here a cone is recorded only by its degree and its dimension, a pair
`(a, k) : ℕ × ℕ`, and a finite family of cones is a multiset of such pairs with Hilbert function
`POLY.Cone.hilbertFn`.

A family is `q`-standard (`POLY.Cone.IsStandard`) if every cone of positive dimension has degree
at least `q`, and for every such cone `C` and every degree `a` between `q` and `deg C` the family
has a cone of degree `a` and dimension at least `dim C`. The *fan* of a cone `(a, k)` is the
family `(a, 0), (a + 1, 1), …, (a + 1, k)` with the same Hilbert function; fanning raises the
degree parameter of a standard family (`POLY.Cone.IsStandard.exists_raise`).

The main result of this file compares a standard family `P` with an *exact* one `E` (one cone of
positive dimension in each degree from `q` up to some `b`, none beyond) of the same Hilbert
function: every cone of `P` has degree at most `b` (`POLY.Cone.le_of_hilbertFn_eq`). The proof
fans cones of `P` of minimal dimension in the lowest degree containing several cones of positive
dimension (Dubé's procedure making a decomposition exact), and identifies the dimensions degree
by degree with those of `E` using iterated finite differences of the Hilbert functions.

## Main definitions

* `POLY.Cone.coneHF`, `POLY.Cone.hilbertFn`: Hilbert functions of cones and of families.
* `POLY.Cone.IsStandard`: standard families.
* `POLY.Cone.fan`, `POLY.Cone.shift`: the fan of a cone, and the shift of a family.

## Main results

* `POLY.Cone.IsStandard.exists_raise`: a `q`-standard family can be refined to a `D`-standard one
  with the same Hilbert function for every `D ≥ q`, without lowering degrees.
* `POLY.Cone.le_of_hilbertFn_eq`: the degree bound by comparison with an exact family.

## References

* T. W. Dubé, *The structure of polynomial ideals and Gröbner bases*, SIAM J. Comput. 19 (1990),
  750–773, §§3–7.
* Y. Liang, *Degree bounds for Gröbner bases of modules*, arXiv:1905.07517 (2020), §§3–5
  (Definitions 10–13 and 21, Remark 14, Lemmas 15, 23 and 24).
-/

public section

namespace POLY

namespace Cone

open Multiset

/-- The number of monomials of degree `z` in a cone `h · F[u]` with `deg h = a` and `#u = k`. -/
@[expose] def coneHF (a k z : ℕ) : ℕ := if a ≤ z then k.multichoose (z - a) else 0

/-- The Hilbert function of a finite family of cones, each given by its degree and dimension. -/
@[expose] def hilbertFn (P : Multiset (ℕ × ℕ)) (z : ℕ) : ℕ := (P.map fun C ↦ coneHF C.1 C.2 z).sum

theorem coneHF_of_lt {a k z : ℕ} (h : z < a) : coneHF a k z = 0 := by
  simp [coneHF, Nat.not_le.2 h]

theorem coneHF_of_le {a k z : ℕ} (h : a ≤ z) : coneHF a k z = k.multichoose (z - a) := by
  simp [coneHF, h]

/-- A cone of dimension zero is a single monomial. -/
theorem coneHF_zero (a z : ℕ) : coneHF a 0 z = if z = a then 1 else 0 := by
  rcases lt_trichotomy z a with h | rfl | h
  · simp [coneHF_of_lt h, h.ne]
  · simp [coneHF_of_le le_rfl]
  · rw [coneHF_of_le h.le, ite_eq_right h.ne', show z - a = (z - a - 1) + 1 by omega,
      Nat.multichoose_zero_succ]

/-- A cone of dimension one has one monomial in every degree from its own on. -/
theorem coneHF_one {a z : ℕ} (h : a ≤ z) : coneHF a 1 z = 1 := by
  simp [coneHF_of_le h]

theorem coneHF_succ_succ_left (a k z : ℕ) : coneHF (a + 1) k (z + 1) = coneHF a k z := by
  simp [coneHF]

/-- **Peeling a variable.** `h F[u ∪ {x}] = h F[u] ⊕ x h F[u ∪ {x}]`. -/
theorem coneHF_succ (a k z : ℕ) : coneHF a (k + 1) z = coneHF a k z + coneHF (a + 1) (k + 1) z := by
  rcases lt_trichotomy z a with h | rfl | h
  · simp [coneHF_of_lt h, coneHF_of_lt (h.trans (Nat.lt_succ_self a))]
  · simp [coneHF_of_le le_rfl, coneHF_of_lt (Nat.lt_succ_self z)]
  · obtain ⟨j, rfl⟩ : ∃ j, z = a + j + 1 := ⟨z - a - 1, by omega⟩
    rw [coneHF_of_le (by omega), coneHF_of_le (by omega), coneHF_of_le (by omega),
      show a + j + 1 - a = j + 1 by omega, show a + j + 1 - (a + 1) = j by omega,
      Nat.multichoose_succ_succ]

/-- Peeling repeatedly: `h F[u ∪ {x}]` is the sum of the cones `x^i h F[u]` for `i < c - t` and
`x^(c - t) h F[u ∪ {x}]`. -/
theorem coneHF_eq_add_sum {t c : ℕ} (htc : t ≤ c) (k z : ℕ) :
    coneHF t (k + 1) z = coneHF c (k + 1) z + ∑ c' ∈ Finset.Ico t c, coneHF c' k z := by
  induction c, htc using Nat.le_induction with
  | base => simp
  | succ c htc ih => rw [ih, Finset.sum_Ico_succ_top htc, coneHF_succ c]; ring

theorem coneHF_add_left (a e k z : ℕ) :
    coneHF (a + e) k z = if e ≤ z then coneHF a k (z - e) else 0 := by
  unfold coneHF
  split_ifs <;> first | rfl | omega | (congr 1; omega)

@[simp]
theorem hilbertFn_zero (z : ℕ) : hilbertFn 0 z = 0 := by simp [hilbertFn]

@[simp]
theorem hilbertFn_add (P Q : Multiset (ℕ × ℕ)) (z : ℕ) :
    hilbertFn (P + Q) z = hilbertFn P z + hilbertFn Q z := by
  simp [hilbertFn]

@[simp]
theorem hilbertFn_cons (C : ℕ × ℕ) (P : Multiset (ℕ × ℕ)) (z : ℕ) :
    hilbertFn (C ::ₘ P) z = coneHF C.1 C.2 z + hilbertFn P z := by
  simp [hilbertFn]

@[simp]
theorem hilbertFn_singleton (C : ℕ × ℕ) (z : ℕ) : hilbertFn {C} z = coneHF C.1 C.2 z := by
  simp [hilbertFn]

theorem hilbertFn_bind (P : Multiset (ℕ × ℕ)) (g : ℕ × ℕ → Multiset (ℕ × ℕ)) (z : ℕ) :
    hilbertFn (P.bind g) z = (P.map fun C ↦ hilbertFn (g C) z).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons C P ih => simp [ih]

/-- The sum of the Hilbert functions of two complementary parts of a family. -/
theorem hilbertFn_filter_add_not (p : ℕ × ℕ → Prop) [DecidablePred p] (P : Multiset (ℕ × ℕ))
    (z : ℕ) : hilbertFn (P.filter p) z + hilbertFn (P.filter fun C ↦ ¬ p C) z = hilbertFn P z := by
  rw [← hilbertFn_add, filter_add_not]

/-! ### Standard families, fans and shifts -/

/-- A family of cones is `q`-standard if every cone of positive dimension has degree at least `q`,
and for every such cone `C` and every degree `a` with `q ≤ a ≤ deg C` the family contains a cone of
degree `a` and dimension at least `dim C` (Dubé, §3; Liang, Definition 12). -/
@[expose] def IsStandard (q : ℕ) (P : Multiset (ℕ × ℕ)) : Prop :=
  ∀ C ∈ P, 0 < C.2 → q ≤ C.1 ∧ ∀ a, q ≤ a → a ≤ C.1 → ∃ C' ∈ P, C'.1 = a ∧ C.2 ≤ C'.2

/-- The fan of a cone `(a, k)`: the cones `(a, 0)` and `(a + 1, j)` for `1 ≤ j ≤ k`, which split
`h F[x₁, …, x_k]` as `h ⊕ x₁ h F[x₁] ⊕ … ⊕ x_k h F[x₁, …, x_k]` (Liang, Definition 13). -/
@[expose] def fan (C : ℕ × ℕ) : Multiset (ℕ × ℕ) :=
  (C.1, 0) ::ₘ (Multiset.range C.2).map fun j ↦ (C.1 + 1, j + 1)

/-- The shift of a family by `e`: multiplication of every cone by a monomial of degree `e`. -/
@[expose] def shift (e : ℕ) (P : Multiset (ℕ × ℕ)) : Multiset (ℕ × ℕ) :=
  P.map fun C ↦ (C.1 + e, C.2)

/-- A fan has the Hilbert function of the cone it splits. -/
theorem hilbertFn_fan (C : ℕ × ℕ) (z : ℕ) : hilbertFn (fan C) z = coneHF C.1 C.2 z := by
  obtain ⟨a, k⟩ := C
  induction k with
  | zero => simp [fan]
  | succ k ih =>
    simp only [fan, Multiset.range_succ, Multiset.map_cons, hilbertFn_cons] at ih ⊢
    rw [coneHF_succ a k z, ← ih]
    ring

theorem mem_fan {C D : ℕ × ℕ} : D ∈ fan C ↔ D = (C.1, 0) ∨ ∃ j < C.2, D = (C.1 + 1, j + 1) := by
  simp [fan, eq_comm]

theorem hilbertFn_shift (e : ℕ) (P : Multiset (ℕ × ℕ)) (z : ℕ) :
    hilbertFn (shift e P) z = if e ≤ z then hilbertFn P (z - e) else 0 := by
  induction P using Multiset.induction_on with
  | empty => simp [shift]
  | cons C P ih =>
    simp only [shift, Multiset.map_cons, hilbertFn_cons] at ih ⊢
    rw [ih, coneHF_add_left]
    split_ifs <;> simp

theorem IsStandard.add {q : ℕ} {P Q : Multiset (ℕ × ℕ)} (hP : IsStandard q P)
    (hQ : IsStandard q Q) : IsStandard q (P + Q) := by
  intro C hC hpos
  rcases Multiset.mem_add.1 hC with hC | hC
  · obtain ⟨hq, h⟩ := hP C hC hpos
    refine ⟨hq, fun a ha haC ↦ ?_⟩
    obtain ⟨C', hC', h1, h2⟩ := h a ha haC
    exact ⟨C', Multiset.mem_add.2 (Or.inl hC'), h1, h2⟩
  · obtain ⟨hq, h⟩ := hQ C hC hpos
    refine ⟨hq, fun a ha haC ↦ ?_⟩
    obtain ⟨C', hC', h1, h2⟩ := h a ha haC
    exact ⟨C', Multiset.mem_add.2 (Or.inr hC'), h1, h2⟩

theorem isStandard_zero (q : ℕ) : IsStandard q 0 := by simp [IsStandard]

theorem IsStandard.shift {q : ℕ} {P : Multiset (ℕ × ℕ)} (hP : IsStandard q P) (e : ℕ) :
    IsStandard (q + e) (Cone.shift e P) := by
  intro D hD hpos
  obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hD
  obtain ⟨hq, h⟩ := hP C hC hpos
  refine ⟨by simp; omega, fun a ha haC ↦ ?_⟩
  obtain ⟨C', hC', h1, h2⟩ := h (a - e) (by omega) (by simp at haC; omega)
  exact ⟨(C'.1 + e, C'.2), Multiset.mem_map_of_mem _ hC', by simp; omega, h2⟩

/-- Fan every cone of positive dimension of degree `q`. -/
private def raiseFamily (q : ℕ) (P : Multiset (ℕ × ℕ)) : Multiset (ℕ × ℕ) :=
  P.bind fun C ↦ if C.1 = q ∧ 0 < C.2 then fan C else {C}

private theorem hilbertFn_raiseOne (q : ℕ) (P : Multiset (ℕ × ℕ)) (z : ℕ) :
    hilbertFn (raiseFamily q P) z = hilbertFn P z := by
  rw [raiseFamily, hilbertFn_bind, hilbertFn]
  congr 1
  refine Multiset.map_congr rfl fun C _ ↦ ?_
  split_ifs
  · exact hilbertFn_fan C z
  · exact hilbertFn_singleton C z

private theorem IsStandard.raiseOne {q : ℕ} {P : Multiset (ℕ × ℕ)} (hP : IsStandard q P) :
    IsStandard (q + 1) (raiseFamily q P) := by
  intro D hD hpos
  obtain ⟨C, hC, hDC⟩ := Multiset.mem_bind.1 hD
  by_cases hCq : C.1 = q ∧ 0 < C.2
  · rw [ite_eq_left hCq, mem_fan] at hDC
    rcases hDC with rfl | ⟨j, -, rfl⟩
    · simp at hpos
    · refine ⟨by simp [hCq.1], fun a ha haD ↦ ⟨_, hD, by simp at haD ⊢; omega, le_rfl⟩⟩
  · rw [ite_eq_right hCq, Multiset.mem_singleton] at hDC
    subst hDC
    obtain ⟨hq, h⟩ := hP D hC hpos
    have hD1 : q + 1 ≤ D.1 := by
      by_contra hlt
      exact hCq ⟨by omega, hpos⟩
    refine ⟨hD1, fun a ha haD ↦ ?_⟩
    obtain ⟨C', hC', h1, h2⟩ := h a (by omega) haD
    have hC'q : ¬ (C'.1 = q ∧ 0 < C'.2) := fun h ↦ by omega
    exact ⟨C', Multiset.mem_bind.2 ⟨C', hC', by rw [ite_eq_right hC'q]; simp⟩, h1, h2⟩

private theorem exists_le_raiseOne (q : ℕ) {P : Multiset (ℕ × ℕ)} {C : ℕ × ℕ} (hC : C ∈ P) :
    ∃ C' ∈ raiseFamily q P, C.1 ≤ C'.1 := by
  by_cases hCq : C.1 = q ∧ 0 < C.2
  · exact ⟨(C.1, 0), Multiset.mem_bind.2 ⟨C, hC, by rw [ite_eq_left hCq]; simp [fan]⟩, le_rfl⟩
  · exact ⟨C, Multiset.mem_bind.2 ⟨C, hC, by rw [ite_eq_right hCq]; simp⟩, le_rfl⟩

/-- **Raising the degree of a standard family** (Liang, Lemma 15). A `q`-standard family can be
refined to a `D`-standard family with the same Hilbert function, for every `D ≥ q`, so that every
cone of the original family has degree at most that of some cone of the refinement. -/
theorem IsStandard.exists_raise {q D : ℕ} {P : Multiset (ℕ × ℕ)} (hP : IsStandard q P)
    (hqD : q ≤ D) : ∃ P', IsStandard D P' ∧ (∀ z, hilbertFn P' z = hilbertFn P z) ∧
      ∀ C ∈ P, ∃ C' ∈ P', C.1 ≤ C'.1 := by
  induction D, hqD using Nat.le_induction with
  | base => exact ⟨P, hP, fun _ ↦ rfl, fun C hC ↦ ⟨C, hC, le_rfl⟩⟩
  | succ D _ ih =>
    obtain ⟨P', hP', hf, hle⟩ := ih
    refine ⟨raiseFamily D P', hP'.raiseOne, fun z ↦ (hilbertFn_raiseOne D P' z).trans (hf z),
      fun C hC ↦ ?_⟩
    obtain ⟨C', hC', h⟩ := hle C hC
    obtain ⟨C'', hC'', h'⟩ := exists_le_raiseOne D hC'
    exact ⟨C'', hC'', h.trans h'⟩

/-! ### Finite differences of Hilbert functions -/

/-- The forward difference of an integer sequence. -/
@[expose] def fd (f : ℕ → ℤ) (z : ℕ) : ℤ := f (z + 1) - f z

theorem fd_iterate_sum {α : Type*} (m : ℕ) (P : Multiset α) (g : α → ℕ → ℤ) :
    fd^[m] (fun z ↦ (P.map fun C ↦ g C z).sum) = fun z ↦ (P.map fun C ↦ fd^[m] (g C) z).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext z
    rw [fd, ← Multiset.sum_map_sub]
    simp only [Function.iterate_succ_apply', fd]

/-- Iterated differences of the Hilbert function of a cone, beyond its degree: the `m`-th
difference of a cone of dimension `k > m` is the Hilbert function of a cone of dimension `k - m`,
and it vanishes for `m ≥ k`. -/
theorem fd_iterate_coneHF {a z : ℕ} (h : a < z) (k m : ℕ) :
    fd^[m] (fun z ↦ (coneHF a k z : ℤ)) z =
      if m < k then (coneHF a (k - m) (z + m) : ℤ) else 0 := by
  induction m generalizing z with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, Nat.add_zero]
    split_ifs with hk
    · rfl
    · rw [Nat.eq_zero_of_not_pos hk, coneHF_zero, ite_eq_right h.ne']
      rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', fd, ih (by omega : a < z + 1), ih h]
    rcases lt_trichotomy (m + 1) k with hk | hk | hk
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hk]
      obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
      rw [hj, show k - (m + 1) = j by omega, show z + 1 + m = z + m + 1 by ring,
        show z + (m + 1) = z + m + 1 by ring, coneHF_succ a j (z + m + 1),
        coneHF_succ_succ_left]
      push_cast
      ring
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        show k - m = 1 by omega, coneHF_one (by omega), coneHF_one (by omega)]
      simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp

/-- **Leading dimensions are determined by the Hilbert function.** Two families with the same
Hilbert function cannot be such that the first has a cone of dimension `k ≥ 1` while all cones of
the second have dimension less than `k`. -/
theorem false_of_hilbertFn_eq {A B : Multiset (ℕ × ℕ)} (h : ∀ z, hilbertFn A z = hilbertFn B z)
    {k : ℕ} (hk : 0 < k) {C₀ : ℕ × ℕ} (hC₀ : C₀ ∈ A) (hC₀k : C₀.2 = k)
    (hB : ∀ C ∈ B, C.2 < k) : False := by
  set z := ((A + B).map Prod.fst).sum + 1
  have hz : ∀ C ∈ A + B, C.1 < z := fun C hC ↦
    Nat.lt_succ_of_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hC))
  have key (P : Multiset (ℕ × ℕ)) (hP : ∀ C ∈ P, C.1 < z) :
      fd^[k - 1] (fun z ↦ (hilbertFn P z : ℤ)) z = (P.map fun C ↦
        if k - 1 < C.2 then (coneHF C.1 (C.2 - (k - 1)) (z + (k - 1)) : ℤ) else 0).sum := by
    have : (fun z ↦ (hilbertFn P z : ℤ)) = fun z ↦ (P.map fun C ↦ (coneHF C.1 C.2 z : ℤ)).sum := by
      funext z
      simp [hilbertFn, Nat.cast_multiset_sum]
    rw [this, fd_iterate_sum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun C hC ↦ fd_iterate_coneHF (hP C hC) _ _)
  have hAB : fd^[k - 1] (fun z ↦ (hilbertFn A z : ℤ)) z =
      fd^[k - 1] (fun z ↦ (hilbertFn B z : ℤ)) z := by
    rw [show (fun z ↦ (hilbertFn A z : ℤ)) = fun z ↦ (hilbertFn B z : ℤ) from
      funext fun z ↦ by rw [h z]]
  rw [key A (fun C hC ↦ hz C (Multiset.mem_add.2 (Or.inl hC))),
    key B (fun C hC ↦ hz C (Multiset.mem_add.2 (Or.inr hC)))] at hAB
  have hB0 : (B.map fun C ↦ if k - 1 < C.2 then
      (coneHF C.1 (C.2 - (k - 1)) (z + (k - 1)) : ℤ) else 0).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hx
    have := hB C hC
    rw [ite_eq_right (by omega)]
  have h1 : (if k - 1 < C₀.2 then
      (coneHF C₀.1 (C₀.2 - (k - 1)) (z + (k - 1)) : ℤ) else 0) = 1 := by
    have := hz C₀ (Multiset.mem_add.2 (Or.inl hC₀))
    rw [ite_eq_left (by omega), show C₀.2 - (k - 1) = 1 by omega, coneHF_one (by omega)]
    rfl
  have hA1 := Multiset.single_le_sum (fun x hx ↦ ?_) _ (Multiset.mem_map_of_mem (fun C ↦
    if k - 1 < C.2 then (coneHF C.1 (C.2 - (k - 1)) (z + (k - 1)) : ℤ) else 0) hC₀)
  · rw [h1, hAB, hB0] at hA1
    omega
  · obtain ⟨C, -, rfl⟩ := Multiset.mem_map.1 hx
    split_ifs <;> simp

/-! ### Comparison with an exact family -/

private theorem filter_eq_of_count_eq {P E : Multiset (ℕ × ℕ)} {a : ℕ}
    (h : ∀ C : ℕ × ℕ, C.1 < a → 0 < C.2 → P.count C = E.count C) :
    P.filter (fun C ↦ C.1 < a ∧ 0 < C.2) = E.filter (fun C ↦ C.1 < a ∧ 0 < C.2) := by
  ext C
  simp only [Multiset.count_filter]
  split_ifs with hC
  exacts [h C hC.1 hC.2, rfl]

/-- If two `q`-standard families with the same Hilbert function have the same cones of positive
dimension below degree `a`, and `C` is a cone of the first family of positive dimension and of
degree `a`, then the second family has a cone of degree `a` and dimension at least `dim C` (the
step of Dubé, Lemma 7.1). -/
theorem exists_le_dim_of_hilbertFn_eq {q a : ℕ} {P E : Multiset (ℕ × ℕ)} (hP : IsStandard q P)
    (hE : IsStandard q E) (h : ∀ z, hilbertFn P z = hilbertFn E z)
    (hagree : ∀ C : ℕ × ℕ, C.1 < a → 0 < C.2 → P.count C = E.count C) {C : ℕ × ℕ} (hC : C ∈ P)
    (hCa : C.1 = a) (hpos : 0 < C.2) : ∃ C' ∈ E, C'.1 = a ∧ C.2 ≤ C'.2 := by
  by_contra hcon
  push Not at hcon
  have hqa : q ≤ a := hCa ▸ (hP C hC hpos).1
  have hf : ∀ z, hilbertFn (P.filter fun C ↦ ¬ (C.1 < a ∧ 0 < C.2)) z =
      hilbertFn (E.filter fun C ↦ ¬ (C.1 < a ∧ 0 < C.2)) z := by
    intro z
    have h1 := hilbertFn_filter_add_not (fun C ↦ C.1 < a ∧ 0 < C.2) P z
    have h2 := hilbertFn_filter_add_not (fun C ↦ C.1 < a ∧ 0 < C.2) E z
    rw [filter_eq_of_count_eq hagree] at h1
    have := h z
    omega
  refine false_of_hilbertFn_eq hf hpos (Multiset.mem_filter.2 ⟨hC, by simp [hCa]⟩) rfl ?_
  intro D hD
  obtain ⟨hD, hDp⟩ := Multiset.mem_filter.1 hD
  rcases Nat.eq_zero_or_pos D.2 with h0 | h0
  · omega
  · obtain ⟨-, hw⟩ := hE D hD h0
    obtain ⟨W, hW, hWa, hWD⟩ := hw a hqa (by simp only [not_and, not_lt] at hDp; omega)
    exact lt_of_le_of_lt hWD (hcon W hW hWa)

private theorem eq_singleton_of_card_le_one {α : Type*} {s : Multiset α} {x : α}
    (hs : s.card ≤ 1) (hx : x ∈ s) : s = {x} := by
  obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 (le_antisymm hs (Multiset.card_pos_iff_exists_mem.2
    ⟨x, hx⟩))
  rw [Multiset.mem_singleton.1 hx]

/-- Two `q`-standard families with the same Hilbert function, the second with at most one cone of
positive dimension in each degree, and the first with exactly one in each degree from `q` to
`a - 1`, have the same cones of positive dimension below degree `a`. -/
theorem count_eq_of_hilbertFn_eq {q : ℕ} {P E : Multiset (ℕ × ℕ)} (hP : IsStandard q P)
    (hE : IsStandard q E) (h : ∀ z, hilbertFn P z = hilbertFn E z)
    (hEu : ∀ a, (E.filter fun C ↦ C.1 = a ∧ 0 < C.2).card ≤ 1) {a : ℕ}
    (hPu : ∀ a', q ≤ a' → a' < a → (P.filter fun C ↦ C.1 = a' ∧ 0 < C.2).card = 1) :
    ∀ C : ℕ × ℕ, C.1 < a → 0 < C.2 → P.count C = E.count C := by
  induction a with
  | zero => intro C hC; omega
  | succ a ih =>
    have ih' := ih fun a' h1 h2 ↦ hPu a' h1 (by omega)
    intro C hC hpos
    rcases Nat.lt_succ_iff_lt_or_eq.1 hC with hC | hC
    · exact ih' C hC hpos
    by_cases hqa : q ≤ a
    · obtain ⟨D, hD⟩ := Multiset.card_eq_one.1 (hPu a hqa (by omega))
      obtain ⟨hDP, hDa, hDpos⟩ : D ∈ P ∧ D.1 = a ∧ 0 < D.2 := by
        have := Multiset.mem_filter.1 (hD ▸ Multiset.mem_singleton_self D)
        exact ⟨this.1, this.2⟩
      obtain ⟨D', hD'E, hD'a, hDD'⟩ :=
        exists_le_dim_of_hilbertFn_eq hP hE h ih' hDP hDa hDpos
      have hEa : E.filter (fun C ↦ C.1 = a ∧ 0 < C.2) = {D'} :=
        eq_singleton_of_card_le_one (hEu a) (Multiset.mem_filter.2 ⟨hD'E, hD'a, by omega⟩)
      obtain ⟨D'', hD''P, hD''a, hD'D''⟩ := exists_le_dim_of_hilbertFn_eq hE hP
        (fun z ↦ (h z).symm) (fun C h1 h2 ↦ (ih' C h1 h2).symm) hD'E hD'a (by omega)
      have hD'' : D'' = D := by
        have : D'' ∈ P.filter (fun C ↦ C.1 = a ∧ 0 < C.2) :=
          Multiset.mem_filter.2 ⟨hD''P, hD''a, by omega⟩
        rwa [hD, Multiset.mem_singleton] at this
      subst hD''
      have hDD : D'' = D' := Prod.ext (hDa.trans hD'a.symm) (le_antisymm hDD' hD'D'')
      subst hDD
      have hcP : P.count C = (P.filter fun C ↦ C.1 = a ∧ 0 < C.2).count C := by
        rw [Multiset.count_filter, ite_eq_left ⟨hC, hpos⟩]
      have hcE : E.count C = (E.filter fun C ↦ C.1 = a ∧ 0 < C.2).count C := by
        rw [Multiset.count_filter, ite_eq_left ⟨hC, hpos⟩]
      rw [hcP, hcE, hD, hEa]
    · have hP0 : C ∉ P := fun hCP ↦ hqa (hC ▸ (hP C hCP hpos).1)
      have hE0 : C ∉ E := fun hCE ↦ hqa (hC ▸ (hE C hCE hpos).1)
      rw [Multiset.count_eq_zero.2 hP0, Multiset.count_eq_zero.2 hE0]

/-- Replacing a cone `C₀` of positive dimension by its fan keeps a family standard, provided the
family has another cone `C₁` of the same degree and of dimension at least `dim C₀`. -/
private theorem IsStandard.erase_add_fan {q : ℕ} {P : Multiset (ℕ × ℕ)} (hP : IsStandard q P)
    {C₀ C₁ : ℕ × ℕ} (hC₀ : C₀ ∈ P) (hpos : 0 < C₀.2) (hC₁ : C₁ ∈ P.erase C₀)
    (hC₁a : C₁.1 = C₀.1) (hle : C₀.2 ≤ C₁.2) : IsStandard q (P.erase C₀ + fan C₀) := by
  have hrepl : ∀ W ∈ P, ∃ W' ∈ P.erase C₀ + fan C₀, W'.1 = W.1 ∧ W.2 ≤ W'.2 := by
    intro W hW
    by_cases hWC : W = C₀
    · subst hWC
      exact ⟨C₁, Multiset.mem_add.2 (Or.inl hC₁), hC₁a, hle⟩
    · exact ⟨W, Multiset.mem_add.2 (Or.inl ((Multiset.mem_erase_of_ne hWC).2 hW)), rfl, le_rfl⟩
  intro D hD hDpos
  rcases Multiset.mem_add.1 hD with hD' | hD'
  · obtain ⟨hq, hw⟩ := hP D (Multiset.mem_of_mem_erase hD') hDpos
    refine ⟨hq, fun a ha haD ↦ ?_⟩
    obtain ⟨W, hW, hWa, hWD⟩ := hw a ha haD
    obtain ⟨W', hW', h1, h2⟩ := hrepl W hW
    exact ⟨W', hW', h1.trans hWa, hWD.trans h2⟩
  · rcases mem_fan.1 hD' with rfl | ⟨j, hj, rfl⟩
    · simp at hDpos
    obtain ⟨hq, hw⟩ := hP C₀ hC₀ hpos
    refine ⟨by simp only; omega, fun a ha haD ↦ ?_⟩
    rcases eq_or_lt_of_le haD with rfl | hlt
    · exact ⟨_, hD, rfl, le_rfl⟩
    · obtain ⟨W, hW, hWa, hWD⟩ := hw a ha (by simp only at hlt; omega)
      obtain ⟨W', hW', h1, h2⟩ := hrepl W hW
      exact ⟨W', hW', h1.trans hWa, by simp only; omega⟩

private theorem hilbertFn_erase_add_fan {P : Multiset (ℕ × ℕ)} {C₀ : ℕ × ℕ} (hC₀ : C₀ ∈ P)
    (z : ℕ) : hilbertFn (P.erase C₀ + fan C₀) z = hilbertFn P z := by
  conv_rhs => rw [← Multiset.cons_erase hC₀]
  rw [hilbertFn_add, hilbertFn_fan, hilbertFn_cons]
  ring

/-- Counting the cones of positive dimension of degree `a' ≠ deg C₀ + 1` after fanning `C₀`. -/
private theorem card_filter_erase_add_fan {P : Multiset (ℕ × ℕ)} {C₀ : ℕ × ℕ} (hC₀ : C₀ ∈ P)
    (hpos : 0 < C₀.2) {a' : ℕ} (ha' : a' ≠ C₀.1 + 1) :
    ((P.erase C₀ + fan C₀).filter fun C ↦ C.1 = a' ∧ 0 < C.2).card +
        (if C₀.1 = a' then 1 else 0) = (P.filter fun C ↦ C.1 = a' ∧ 0 < C.2).card := by
  have hfan : (fan C₀).filter (fun C ↦ C.1 = a' ∧ 0 < C.2) = 0 := by
    refine Multiset.filter_eq_nil.2 fun x hx ↦ ?_
    rcases mem_fan.1 hx with rfl | ⟨j, -, rfl⟩
    · simp
    · simp only [not_and]
      intro h
      exact absurd h.symm ha'
  conv_rhs => rw [← Multiset.cons_erase hC₀]
  rw [Multiset.filter_add, hfan, add_zero, Multiset.filter_cons]
  by_cases h : C₀.1 = a' <;> simp [h, hpos, add_comm]

section Exact

variable {q b : ℕ} {E : Multiset (ℕ × ℕ)} (hE : IsStandard q E)
  (hEu : ∀ a, (E.filter fun C ↦ C.1 = a ∧ 0 < C.2).card ≤ 1)
  (hEn : ∀ C ∈ E, 0 < C.2 → C.1 < b)

include hE hEu hEn

omit hEu in
/-- A family agreeing with `E` below degree `a` and with a cone of positive dimension in degree
`a` has `a < b`. -/
private theorem lt_of_mem {P : Multiset (ℕ × ℕ)} (hP : IsStandard q P)
    (h : ∀ z, hilbertFn P z = hilbertFn E z) {a : ℕ}
    (hagree : ∀ C : ℕ × ℕ, C.1 < a → 0 < C.2 → P.count C = E.count C) {D : ℕ × ℕ} (hD : D ∈ P)
    (hDa : D.1 = a) (hDpos : 0 < D.2) : a < b := by
  obtain ⟨D', hD'E, hD'a, hDD'⟩ := exists_le_dim_of_hilbertFn_eq hP hE h hagree hD hDa hDpos
  exact hD'a ▸ hEn D' hD'E (by omega)

/-- A family with exactly one cone of positive dimension in each degree from `q` to `a - 1` and
the Hilbert function of `E` has `a ≤ b`. -/
private theorem le_of_unique (hqb : q ≤ b) {P : Multiset (ℕ × ℕ)} (hP : IsStandard q P)
    (h : ∀ z, hilbertFn P z = hilbertFn E z) {a : ℕ}
    (hPu : ∀ a', q ≤ a' → a' < a → (P.filter fun C ↦ C.1 = a' ∧ 0 < C.2).card = 1) : a ≤ b := by
  by_contra hba
  obtain ⟨D, hD⟩ := Multiset.card_eq_one.1 (hPu b hqb (by omega))
  obtain ⟨hDP, hDa, hDpos⟩ := Multiset.mem_filter.1 (hD ▸ Multiset.mem_singleton_self D)
  have hagree := count_eq_of_hilbertFn_eq hP hE h hEu (a := b) fun a' h1 h2 ↦ hPu a' h1 (by omega)
  exact lt_irrefl b (lt_of_mem hE hEn hP h hagree hDP hDa hDpos)

omit hE hEu in
/-- The final case: no cone of positive dimension in degree `b`. -/
private theorem le_of_card_eq_zero (hEd : ∀ C ∈ E, C.1 ≤ b) {P : Multiset (ℕ × ℕ)}
    (hP : IsStandard q P) (h : ∀ z, hilbertFn P z = hilbertFn E z)
    (hagree : ∀ C : ℕ × ℕ, C.1 < b → 0 < C.2 → P.count C = E.count C) (hqb : q ≤ b)
    (h0 : (P.filter fun C ↦ C.1 = b ∧ 0 < C.2).card = 0) : ∀ C ∈ P, C.1 ≤ b := by
  intro C hC
  by_contra hCb
  rcases Nat.eq_zero_or_pos C.2 with hC0 | hCpos
  · have hf := fun z ↦ (hilbertFn_filter_add_not (fun C ↦ C.1 < b ∧ 0 < C.2) P z).trans
      ((h z).trans (hilbertFn_filter_add_not (fun C ↦ C.1 < b ∧ 0 < C.2) E z).symm)
    rw [filter_eq_of_count_eq hagree] at hf
    have hE0 : hilbertFn (E.filter fun C ↦ ¬ (C.1 < b ∧ 0 < C.2)) C.1 = 0 := by
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨hDE, hDb⟩ := Multiset.mem_filter.1 hD
      have hD0 : D.2 = 0 := by
        by_contra hD0
        exact hDb ⟨hEn D hDE (Nat.pos_of_ne_zero hD0), Nat.pos_of_ne_zero hD0⟩
      have := hEd D hDE
      rw [hD0, coneHF_zero, ite_eq_right (by omega)]
    have hP1 : 1 ≤ hilbertFn (P.filter fun C ↦ ¬ (C.1 < b ∧ 0 < C.2)) C.1 := by
      have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun C' ↦ coneHF C'.1 C'.2 C.1)
        (Multiset.mem_filter.2 ⟨hC, by omega⟩ :
          C ∈ P.filter fun C ↦ ¬ (C.1 < b ∧ 0 < C.2)))
      rwa [hC0, coneHF_zero, ite_eq_left rfl] at this
    have := hf C.1
    omega
  · obtain ⟨-, hw⟩ := hP C hC hCpos
    obtain ⟨W, hW, hWb, hWC⟩ := hw b hqb (by omega)
    have : W ∈ P.filter fun C ↦ C.1 = b ∧ 0 < C.2 := Multiset.mem_filter.2 ⟨hW, hWb, by omega⟩
    rw [Multiset.card_eq_zero.1 h0] at this
    simp at this

/-- The induction behind `POLY.Cone.le_of_hilbertFn_eq`: downward on the first degree without a
unique cone of positive dimension, and on the number of such cones in that degree. -/
private theorem le_of_hilbertFn_eq_aux (hEc : ∀ a, q ≤ a → a < b → ∃ C ∈ E, C.1 = a ∧ 0 < C.2)
    (hEd : ∀ C ∈ E, C.1 ≤ b) (hqb : q ≤ b) (n : ℕ) :
    ∀ a, b - a = n → q ≤ a → ∀ c P, IsStandard q P → (∀ z, hilbertFn P z = hilbertFn E z) →
      (∀ a', q ≤ a' → a' < a → (P.filter fun C ↦ C.1 = a' ∧ 0 < C.2).card = 1) →
      (P.filter fun C ↦ C.1 = a ∧ 0 < C.2).card = c → ∀ C ∈ P, C.1 ≤ b := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro a hn hqa c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro P hP h hPu hc
  have hagree := count_eq_of_hilbertFn_eq hP hE h hEu hPu
  have hab : a ≤ b := le_of_unique hE hEu hEn hqb hP h hPu
  rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_of_card_eq_zero hEn hEd hP h hagree hqb hc
    · obtain ⟨D', hD'E, hD'a, hD'pos⟩ := hEc a hqa hlt
      obtain ⟨D, hDP, hDa, hDD'⟩ := exists_le_dim_of_hilbertFn_eq hE hP (fun z ↦ (h z).symm)
        (fun C h1 h2 ↦ (hagree C h1 h2).symm) hD'E hD'a hD'pos
      have : D ∈ P.filter fun C ↦ C.1 = a ∧ 0 < C.2 := Multiset.mem_filter.2 ⟨hDP, hDa, by omega⟩
      rw [Multiset.card_eq_zero.1 hc] at this
      simp at this
  · obtain ⟨D, hD⟩ := Multiset.card_eq_one.1 hc
    obtain ⟨hDP, hDa, hDpos⟩ := Multiset.mem_filter.1 (hD ▸ Multiset.mem_singleton_self D)
    have hlt : a < b := lt_of_mem hE hEn hP h hagree hDP hDa hDpos
    refine ihn (b - (a + 1)) (by omega) (a + 1) rfl (by omega) _ P hP h (fun a' h1 h2 ↦ ?_) rfl
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    exacts [hPu a' h1 h2, hc]
  · obtain ⟨C₀, hC₀, hmin⟩ := Multiset.exists_min_image (fun C : ℕ × ℕ ↦ C.2)
      (s := P.filter fun C ↦ C.1 = a ∧ 0 < C.2) (by rw [← Multiset.card_pos]; omega)
    obtain ⟨hC₀P, hC₀a, hC₀pos⟩ := Multiset.mem_filter.1 hC₀
    obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ ∈ (P.filter fun C : ℕ × ℕ ↦ C.1 = a ∧ 0 < C.2).erase C₀ := by
      refine Multiset.card_pos_iff_exists_mem.1 ?_
      rw [Multiset.card_erase_of_mem hC₀, hc, Nat.pred_eq_sub_one]
      omega
    have hC₁P : C₁ ∈ P.erase C₀ :=
      Multiset.mem_of_le (Multiset.erase_le_erase C₀ (Multiset.filter_le _ P)) hC₁
    obtain ⟨-, hC₁a, -⟩ := Multiset.mem_filter.1 (Multiset.mem_of_mem_erase hC₁)
    have hle := hmin C₁ (Multiset.mem_of_mem_erase hC₁)
    have hP' := hP.erase_add_fan hC₀P hC₀pos hC₁P (hC₁a.trans hC₀a.symm) hle
    have h' : ∀ z, hilbertFn (P.erase C₀ + fan C₀) z = hilbertFn E z := fun z ↦
      (hilbertFn_erase_add_fan hC₀P z).trans (h z)
    have hcount := card_filter_erase_add_fan hC₀P hC₀pos (a' := a) (by omega)
    rw [ite_eq_left hC₀a] at hcount
    have hle' := ihc (c - 1) (by omega) _ hP' h' (fun a' h1 h2 ↦ ?_) (by omega)
    · intro C hC
      by_cases hCC : C = C₀
      · subst hCC
        exact hle' (C.1, 0) (Multiset.mem_add.2 (Or.inr (by simp [fan])))
      · exact hle' C (Multiset.mem_add.2 (Or.inl ((Multiset.mem_erase_of_ne hCC).2 hC)))
    · have := card_filter_erase_add_fan hC₀P hC₀pos (a' := a') (by omega)
      rw [ite_eq_right (by omega), add_zero] at this
      rw [this]
      exact hPu a' h1 h2

/-- **Degree bound by comparison with an exact family** (Dubé, Lemmas 6.1 and 7.1; Liang,
Lemmas 24–26). Let `E` be a `q`-standard family with exactly one cone of positive dimension in each
degree from `q` to `b - 1`, none of degree `b` or more, and all of whose cones have degree at most
`b`. Then every cone of a `q`-standard family with the Hilbert function of `E` has degree at most
`b`. -/
theorem le_of_hilbertFn_eq (hEc : ∀ a, q ≤ a → a < b → ∃ C ∈ E, C.1 = a ∧ 0 < C.2)
    (hEd : ∀ C ∈ E, C.1 ≤ b) (hqb : q ≤ b) {P : Multiset (ℕ × ℕ)} (hP : IsStandard q P)
    (h : ∀ z, hilbertFn P z = hilbertFn E z) : ∀ C ∈ P, C.1 ≤ b :=
  le_of_hilbertFn_eq_aux hE hEu hEn hEc hEd hqb _ q rfl le_rfl _ P hP h
    (fun _ h1 h2 ↦ absurd h1 (by omega)) rfl

end Exact

end Cone

end POLY
