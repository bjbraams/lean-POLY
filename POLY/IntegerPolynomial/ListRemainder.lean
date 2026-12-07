/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Tactic.LinearCombination

/-!
# Certified remainders modulo a monic polynomial

A polynomial is encoded by its list of coefficients (`POLY.Polynomial.ofList`), and
`POLY.Polynomial.remList c f` computes, by Horner's scheme, the coefficient list of the remainder of
`ofList f` modulo the monic polynomial `X^k + ofList c` with `k = c.length ≥ 1`. The functions are
computable, so over a finite ring such as `ZMod p` the statement "no monic polynomial of degree
`k` divides `f`" reduces to a finite check by `decide`
(`POLY.Polynomial.remList_eq_zero_of_dvd`). This is used to prove the irreducibility of Lehmer's
polynomial by reduction modulo `2` and `3`.

## Main results

* `POLY.Polynomial.dvd_ofList_sub_remList`: `remList c f` is congruent to `f`.
* `POLY.Polynomial.remList_eq_zero_of_dvd`: over a domain, the remainder of a multiple vanishes.
* `POLY.Polynomial.eq_X_pow_add_ofList`: every monic polynomial of degree `k` has the form
  `X^k + ofList c` with `c.length = k`.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Multiplication by `X` on remainders modulo the monic polynomial `X^k + ofList c`
(`k = c.length`): the list `r` of length `k` stands for `ofList r`, and the leading term
`t X^k` of `X * ofList r` is replaced by `-t * ofList c`. -/
@[expose] def mulXModList (c r : List R) : List R :=
  List.zipWith (fun a b ↦ a - r.getLastD 0 * b) (0 :: r.dropLast) c

/-- Add `a` to the constant coefficient of a coefficient list. -/
@[expose] def addHead (a : R) : List R → List R
  | [] => [a]
  | b :: l => (a + b) :: l

/-- The remainder of `ofList f` modulo the monic polynomial `X^k + ofList c`
(`k = c.length ≥ 1`), computed by Horner's scheme as a coefficient list of length `k`. -/
@[expose] def remList (c : List R) : List R → List R
  | [] => List.replicate c.length 0
  | a :: f => addHead a (mulXModList c (remList c f))

/-- The polynomial `∑ lᵢ Xⁱ` with coefficient list `l`, constant term first. -/
noncomputable def ofList : List R → R[X]
  | [] => 0
  | a :: l => C a + X * ofList l

/-- `ofList [] = 0`. -/
theorem ofList_nil : ofList ([] : List R) = 0 := by
  rw [ofList]

/-- `ofList (a :: l) = a + X * ofList l`. -/
theorem ofList_cons (a : R) (l : List R) : ofList (a :: l) = C a + X * ofList l := by
  rw [ofList]

/-- The coefficients of `ofList l` are the entries of `l`. -/
theorem coeff_ofList (l : List R) (n : ℕ) : (ofList l).coeff n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [ofList_nil]
  | cons a l ih =>
    cases n with
    | zero => simp [ofList_cons]
    | succ n => simp [ofList_cons, coeff_X_mul, ih]

/-- Appending a top coefficient. -/
theorem ofList_append_singleton (l : List R) (t : R) :
    ofList (l ++ [t]) = ofList l + C t * X ^ l.length := by
  induction l with
  | nil => simp [ofList_cons, ofList_nil]
  | cons a l ih =>
    simp only [List.cons_append, ofList_cons, ih, List.length_cons, pow_succ]
    ring

/-- Entrywise `u - t v` of coefficient lists of equal length. -/
theorem ofList_zipWith (t : R) {u v : List R} (h : u.length = v.length) :
    ofList (List.zipWith (fun a b ↦ a - t * b) u v) = ofList u - C t * ofList v := by
  induction u generalizing v with
  | nil =>
    obtain rfl : v = [] := List.length_eq_zero_iff.mp h.symm
    simp [ofList_nil]
  | cons a u ih =>
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one h.symm
    simp only [List.zipWith_cons_cons, ofList_cons, ih (Nat.succ_injective h), C_sub, C_mul]
    ring

/-- `ofList l` has degree less than the length of `l`. -/
theorem degree_ofList_lt (l : List R) : (ofList l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_none hm, Option.getD_none]

/-- `addHead` adds a constant. -/
theorem ofList_addHead (a : R) (l : List R) : ofList (addHead a l) = C a + ofList l := by
  cases l with
  | nil => simp [addHead, ofList_cons, ofList_nil]
  | cons b l => simp only [addHead, ofList_cons, C_add]; ring

/-- `addHead` preserves the length of a nonempty list. -/
theorem length_addHead (a : R) {l : List R} (hl : l ≠ []) : (addHead a l).length = l.length := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rfl

variable (c : List R)

/-- `mulXModList` preserves the length `k` of a remainder. -/
theorem length_mulXModList {r : List R} (hr : r.length = c.length) (hc : c ≠ []) :
    (mulXModList c r).length = c.length := by
  have hr0 : r ≠ [] := fun h ↦ hc (List.length_eq_zero_iff.mp (by rw [← hr, h, List.length_nil]))
  rw [mulXModList, List.length_zipWith, List.length_cons, List.length_dropLast, hr,
    Nat.sub_add_cancel (List.length_pos_iff.mpr hc), min_self]

/-- `mulXModList c r` is congruent to `X * ofList r` modulo `X^k + ofList c`. -/
theorem X_mul_ofList {r : List R} (hr : r.length = c.length) (hc : c ≠ []) :
    X * ofList r = ofList (mulXModList c r) + C (r.getLastD 0) * (X ^ c.length + ofList c) := by
  have hr0 : r ≠ [] := fun h ↦ hc (List.length_eq_zero_iff.mp (by rw [← hr, h, List.length_nil]))
  have hlen : (0 :: r.dropLast).length = c.length := by
    rw [List.length_cons, List.length_dropLast, hr, Nat.sub_add_cancel (List.length_pos_iff.mpr hc)]
  have hsplit : r = r.dropLast ++ [r.getLastD 0] := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hr0, Option.getD_some,
      List.dropLast_concat_getLast]
  rw [mulXModList, ofList_zipWith _ hlen]
  conv_lhs => rw [hsplit, ofList_append_singleton]
  rw [ofList_cons, ← hlen, List.length_cons, pow_succ, map_zero]
  ring

/-- The remainder list has length `k`. -/
theorem length_remList (f : List R) (hc : c ≠ []) : (remList c f).length = c.length := by
  induction f with
  | nil => exact List.length_replicate
  | cons a f ih =>
    have h := length_mulXModList c ih hc
    rw [remList, length_addHead a (fun h0 ↦ hc (List.length_eq_zero_iff.mp (by rw [← h, h0]; rfl))),
      h]

/-- `remList c f` is congruent to `f` modulo `X^k + ofList c`. -/
theorem dvd_ofList_sub_remList (f : List R) (hc : c ≠ []) :
    X ^ c.length + ofList c ∣ ofList f - ofList (remList c f) := by
  induction f with
  | nil =>
    refine ⟨0, ?_⟩
    rw [remList, mul_zero, ofList_nil, sub_eq_zero]
    ext n
    rw [coeff_ofList, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  | cons a f ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨X * q + C ((remList c f).getLastD 0), ?_⟩
    have h := X_mul_ofList c (length_remList c f hc) hc
    rw [remList, ofList_addHead, ofList_cons]
    linear_combination X * hq + h

/-- If `X^k + c` (with `k = c.length ≥ 1`) divides `f` over a domain, the computed remainder
vanishes. -/
theorem remList_eq_zero_of_dvd [IsDomain R] {f : List R} (hc : c ≠ [])
    (h : X ^ c.length + ofList c ∣ ofList f) : ∀ x ∈ remList c f, x = 0 := by
  have hdeg : (X ^ c.length + ofList c).degree = (c.length : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    exact degree_ofList_lt c
  have h0 : ofList (remList c f) = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (p := X ^ c.length + ofList c) ?_ ?_
    · have h' := dvd_ofList_sub_remList c f hc
      have := dvd_sub h h'
      rwa [sub_sub_cancel] at this
    · rw [hdeg, ← length_remList c f hc]
      exact degree_ofList_lt _
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have := coeff_ofList (remList c f) n
  rwa [h0, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn,
    Option.getD_some, eq_comm] at this

/-- Every monic polynomial of degree `k` is `X^k + ofList c` for the list `c` of its first `k`
coefficients. -/
theorem eq_X_pow_add_ofList {g : R[X]} (hg : g.Monic) :
    g = X ^ g.natDegree + ofList ((List.range g.natDegree).map g.coeff) := by
  ext n
  rw [coeff_add, coeff_X_pow, coeff_ofList, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases lt_trichotomy n g.natDegree with h | rfl | h
  · simp [List.getElem?_range h, h.ne]
  · simp [hg.coeff_natDegree]
  · have h0 : (List.range g.natDegree)[n]? = none :=
      List.getElem?_eq_none (List.length_range.trans_le h.le)
    simp [h0, h.ne', coeff_eq_zero_of_natDegree_lt h]

end Polynomial

end POLY
