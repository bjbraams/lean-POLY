/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Logic.Relation
public import POLY.Composition.Basic

import Mathlib.Tactic.ComputeDegree
import POLY.Composition.Decomposition
import POLY.Composition.Engstrom
import POLY.Composition.Luroth

/-!
# Ritt's first theorem

Let `F` be a field and `f ∈ F[x]` with `char F ∤ deg f`. **Ritt's first theorem** says that any
two complete decompositions of `f` have the same length and the same multiset of degrees, and
that one is reached from the other by finitely many elementary moves on adjacent factors: the
insertion of a linear polynomial and its inverse (`(a, b) ↦ (a ∘ λ, λ⁻¹ ∘ b)`), and the
replacement of `(a, b)` by `(c, d)` with `a ∘ b = c ∘ d`, `deg a = deg d`, `deg b = deg c` and
`deg a`, `deg b` coprime. Under the same hypothesis an indecomposable polynomial stays
indecomposable over every extension field. Ritt's first theorem rests on Engstrom's theorem
(`POLY.RatFunc.engstrom`, in `POLY.Composition.Engstrom`).

The hypothesis on the characteristic cannot be dropped. In characteristic `p`,
`x^{p+1} ∘ (x^p + x) ∘ (x^p - x) = (x^{p²} - x^{p²-p+1} - x^p + x) ∘ x^{p+1}`, and for `p = 2`
all five factors are indecomposable over `𝔽₂`, so complete decompositions of lengths `3` and `2`
coexist; and `x⁴ + x² + x` is indecomposable over `𝔽₂` but equals
`(x² + cx)² + c⁻¹(x² + cx)` over `𝔽₈`, where `c³ + c + 1 = 0`.

Linear polynomials are those of degree `1`; the move `(a, b) ↦ (a ∘ λ, λ⁻¹ ∘ b)` is written
`(a, b) ↦ (a ∘ λ, d)` with `λ ∘ d = b`, which avoids the inverse.

## Main definitions

* `POLY.Polynomial.RittMove`: one elementary move between decompositions.

## Main results

* `POLY.Polynomial.ritt_first`: Ritt's first theorem.
* `POLY.Polynomial.reflTransGen_rittMove`: its chain form, proved by induction on the degree
  following Schinzel: if the last factors `G, H` generate the same field, then `H = L ∘ G` with
  `L` linear (`POLY.Polynomial.reflTransGen_rittMove_of_adjoin_eq`); otherwise Engstrom's theorem
  gives `f = E ∘ P₁ ∘ G = E ∘ P₂ ∘ H` with `(P₁, G) ↦ (P₂, H)` an elementary move
  (`POLY.Polynomial.reflTransGen_rittMove_of_adjoin_ne`).
* `POLY.Polynomial.RittMove.symm`, `POLY.Polynomial.length_eq_and_perm_of_reflTransGen`:
  elementary moves are reversible and preserve the length and the multiset of degrees.
* `POLY.Polynomial.Indecomposable.map`: indecomposability over extension fields.
* `POLY.Polynomial.ritt_counterexample_comp_eq`,
  `POLY.Polynomial.ritt_counterexample_isCompleteDecomposition`,
  `POLY.Polynomial.indecomposable_X_pow_four_add_X_sq_add_X`,
  `POLY.Polynomial.not_indecomposable_map_X_pow_four_add_X_sq_add_X`: the examples in
  characteristic `2`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Theorem 5 (Engstrom), p. 18, with Examples 1–2, p. 19; Theorem 6, p. 20, with
  Example 3, p. 21; Theorem 7 (Ritt's first theorem) and Definition 2, p. 21; Example 4, p. 23.
  In Schinzel's Example 3 the element `c` must satisfy `c³ + c + 1 = 0` and so lies in `𝔽₈`.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace Polynomial

variable {F : Type*} [Field F]

/-- One **elementary move** between two decompositions `g₁ ∘ ⋯ ∘ gᵣ` of the same polynomial,
acting on two adjacent factors `(a, b)`: either `(a, b) ↦ (a ∘ λ, d)` with `λ` linear and
`λ ∘ d = b`, or `(a, b) ↦ (c, d)` with `a ∘ b = c ∘ d`, `deg a = deg d`, `deg b = deg c` and
`gcd(deg a, deg b) = 1` (Schinzel, Theorem 7 and Definition 2, p. 21). -/
inductive RittMove : List F[X] → List F[X] → Prop
  /-- Insert a linear polynomial and its inverse between two adjacent factors. -/
  | linear (l₁ l₂ : List F[X]) (a b c d : F[X]) (hc : c.natDegree = 1) (hd : c.comp d = b) :
      RittMove (l₁ ++ a :: b :: l₂) (l₁ ++ a.comp c :: d :: l₂)
  /-- Replace two adjacent factors of coprime degrees by a decomposition with the degrees
  swapped. -/
  | swap (l₁ l₂ : List F[X]) (a b c d : F[X]) (h : a.comp b = c.comp d)
      (had : a.natDegree = d.natDegree) (hbc : b.natDegree = c.natDegree)
      (hcop : Nat.Coprime a.natDegree b.natDegree) :
      RittMove (l₁ ++ a :: b :: l₂) (l₁ ++ c :: d :: l₂)

/-- An elementary move does not change the composition of a decomposition. -/
theorem RittMove.compList_eq {l l' : List F[X]} (h : RittMove l l') :
    compList l' = compList l := by
  induction h with
  | linear l₁ l₂ a b c d hc hd =>
    induction l₁ with
    | nil => simp [← hd, comp_assoc]
    | cons g l₁ ih => simp [ih]
  | swap l₁ l₂ a b c d h had hbc hcop =>
    induction l₁ with
    | nil => simp [← comp_assoc, h]
    | cons g l₁ ih => simp [ih]

/-- An elementary move can be undone by an elementary move. -/
theorem RittMove.symm {l l' : List F[X]} (h : RittMove l l') : RittMove l' l := by
  induction h with
  | linear l₁ l₂ a b c d hc hd =>
    obtain ⟨c', hc', hcc', hc'c⟩ := exists_comp_eq_X_of_natDegree_eq_one hc
    have := RittMove.linear l₁ l₂ (a.comp c) d c' b hc' (by rw [← hd, ← comp_assoc, hc'c, X_comp])
    rwa [comp_assoc, hcc', comp_X] at this
  | swap l₁ l₂ a b c d h had hbc hcop =>
    exact RittMove.swap l₁ l₂ c d a b h.symm hbc.symm had.symm
      (by rw [← hbc, ← had]; exact hcop.symm)

/-- Chains of elementary moves can be reversed. -/
theorem reflTransGen_rittMove_symm {l l' : List F[X]} (h : Relation.ReflTransGen RittMove l l') :
    Relation.ReflTransGen RittMove l' l := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head hbc.symm

/-- An elementary move on a decomposition is also one after appending further factors. -/
theorem RittMove.append_right {l l' : List F[X]} (h : RittMove l l') (t : List F[X]) :
    RittMove (l ++ t) (l' ++ t) := by
  induction h with
  | linear l₁ l₂ a b c d hc hd =>
    simpa only [List.append_assoc, List.cons_append] using
      RittMove.linear l₁ (l₂ ++ t) a b c d hc hd
  | swap l₁ l₂ a b c d h had hbc hcop =>
    simpa only [List.append_assoc, List.cons_append] using
      RittMove.swap l₁ (l₂ ++ t) a b c d h had hbc hcop

/-- Chains of elementary moves are compatible with appending further factors. -/
theorem reflTransGen_rittMove_append_right {l l' : List F[X]}
    (h : Relation.ReflTransGen RittMove l l') (t : List F[X]) :
    Relation.ReflTransGen RittMove (l ++ t) (l' ++ t) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hbc.append_right t)

/-- An elementary move preserves the number of factors. -/
theorem RittMove.length_eq {l l' : List F[X]} (h : RittMove l l') : l.length = l'.length := by
  cases h <;> simp

/-- An elementary move permutes the degrees of the factors. -/
theorem RittMove.perm {l l' : List F[X]} (h : RittMove l l') :
    (l.map natDegree).Perm (l'.map natDegree) := by
  cases h with
  | linear l₁ l₂ a b c d hc hd =>
    have hb : b.natDegree = d.natDegree := by rw [← hd, natDegree_comp, hc, one_mul]
    simp [natDegree_comp, hc, hb]
  | swap l₁ l₂ a b c d h had hbc hcop =>
    simp only [List.map_append, List.map_cons, had, hbc]
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)

/-- A chain of elementary moves preserves the number of factors and permutes their degrees. -/
theorem length_eq_and_perm_of_reflTransGen {l l' : List F[X]}
    (h : Relation.ReflTransGen RittMove l l') :
    l.length = l'.length ∧ (l.map natDegree).Perm (l'.map natDegree) := by
  induction h with
  | refl => exact ⟨rfl, List.Perm.refl _⟩
  | tail _ hbc ih => exact ⟨ih.1.trans hbc.length_eq, ih.2.trans hbc.perm⟩

/-- The last factor of a complete decomposition `l ++ [G]` of `f` is indecomposable, `l` is a
complete decomposition of its composition `p`, and `f = p ∘ G`. -/
theorem IsCompleteDecomposition.of_append_singleton {f G : F[X]} {l : List F[X]}
    (h : IsCompleteDecomposition f (l ++ [G])) :
    Indecomposable G ∧ IsCompleteDecomposition (compList l) l ∧ f = (compList l).comp G := by
  rw [isCompleteDecomposition_iff] at h
  exact ⟨h.1 G (List.mem_append_right _ (List.mem_singleton_self G)),
    isCompleteDecomposition_iff.mpr ⟨fun a ha ↦ h.1 a (List.mem_append_left _ ha), rfl⟩,
    by rw [← h.2, compList_append_singleton]⟩

/-- If `f = p ∘ G` with `deg G ≥ 2` and `char F ∤ deg f`, then `deg p < deg f` and
`char F ∤ deg p`. -/
theorem natDegree_lt_of_eq_comp {f p G : F[X]} (hf : (f.natDegree : F) ≠ 0) (hfG : f = p.comp G)
    (hG : 2 ≤ G.natDegree) : p.natDegree < f.natDegree ∧ (p.natDegree : F) ≠ 0 := by
  have hd : f.natDegree = p.natDegree * G.natDegree := by rw [hfG, natDegree_comp]
  have hp : (p.natDegree : F) ≠ 0 := by
    intro h0; apply hf; rw [hd, Nat.cast_mul, h0, zero_mul]
  have hp0 : 0 < p.natDegree := Nat.pos_of_ne_zero fun h ↦ hp (by rw [h, Nat.cast_zero])
  exact ⟨by rw [hd]; nlinarith, hp⟩

/-- Either the list is empty or it ends with a last element. -/
private theorem eq_nil_or_eq_append_singleton (l : List F[X]) :
    l = [] ∨ ∃ l' b, l = l' ++ [b] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', b, by rw [h, List.concat_eq_append]⟩

/-- **Case 1 of Ritt's first theorem**: the last factors `G, H` generate the same field, so
`H = L ∘ G` with `L` linear (Schinzel, proof of Theorem 7, Case 1, pp. 21–22). -/
theorem reflTransGen_rittMove_of_adjoin_eq {f G H : F[X]} {gs hs : List F[X]}
    (ih : ∀ p : F[X], p.natDegree < f.natDegree → (p.natDegree : F) ≠ 0 → ∀ gs hs : List F[X],
      IsCompleteDecomposition p gs → IsCompleteDecomposition p hs →
        Relation.ReflTransGen RittMove gs hs) (hf : (f.natDegree : F) ≠ 0)
    (hg : IsCompleteDecomposition f (gs ++ [G]))
    (hh : IsCompleteDecomposition f (hs ++ [H]))
    (hhs : hs ≠ []) (hGH : F⟮algebraMap F[X] (_root_.RatFunc F) G⟯ =
      F⟮algebraMap F[X] (_root_.RatFunc F) H⟯) :
    Relation.ReflTransGen RittMove (gs ++ [G]) (hs ++ [H]) := by
  obtain ⟨hGi, hgs, hfG⟩ := hg.of_append_singleton
  obtain ⟨-, -, hfH⟩ := hh.of_append_singleton
  have hG2 := hGi.two_le_natDegree
  obtain ⟨L, hL, hHL⟩ := (POLY.RatFunc.adjoin_polynomial_eq_iff G H).mp hGH
  have hcancel : compList gs = (compList hs).comp L :=
    comp_right_cancel (by rw [← hfG, hfH, hHL, comp_assoc]) (by omega)
  obtain ⟨hs', H', rfl⟩ := ((eq_nil_or_eq_append_singleton hs).resolve_left hhs)
  rw [isCompleteDecomposition_iff] at hh
  have hH' : Indecomposable H' := hh.1 H' (by simp)
  have hd2 : IsCompleteDecomposition (compList gs) (hs' ++ [H'.comp L]) := by
    refine isCompleteDecomposition_iff.mpr ⟨fun a ha ↦ ?_, ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact hh.1 a (by simp [ha])
      · rw [List.mem_singleton.mp ha]; exact hH'.comp_of_natDegree_eq_one hL
    · rw [compList_append_singleton, hcancel, compList_append_singleton, comp_assoc]
  obtain ⟨hlt, hc⟩ := natDegree_lt_of_eq_comp hf hfG hG2
  have IH := ih _ hlt hc _ _ hgs hd2
  obtain ⟨L', hL', hLL', hL'L⟩ := exists_comp_eq_X_of_natDegree_eq_one hL
  have hmove := RittMove.linear hs' [] (H'.comp L) G L' (L.comp G) hL'
    (by rw [← comp_assoc, hL'L, X_comp])
  rw [comp_assoc, hLL', comp_X, ← hHL] at hmove
  refine (reflTransGen_rittMove_append_right IH [G]).tail ?_
  simpa only [List.append_assoc, List.singleton_append] using hmove

/-- **Case 2 of Ritt's first theorem**: the last factors `G, H` generate different fields;
then `f = E ∘ P₁ ∘ G = E ∘ P₂ ∘ H` with `(P₁, G) ↦ (P₂, H)` an elementary move (Schinzel, proof
of Theorem 7, Case 2, pp. 22–23). -/
theorem reflTransGen_rittMove_of_adjoin_ne {f G H : F[X]} {gs hs : List F[X]}
    (ih : ∀ p : F[X], p.natDegree < f.natDegree → (p.natDegree : F) ≠ 0 → ∀ gs hs : List F[X],
      IsCompleteDecomposition p gs → IsCompleteDecomposition p hs →
        Relation.ReflTransGen RittMove gs hs) (hf : (f.natDegree : F) ≠ 0)
    (hg : IsCompleteDecomposition f (gs ++ [G]))
    (hh : IsCompleteDecomposition f (hs ++ [H]))
    (hGH : F⟮algebraMap F[X] (_root_.RatFunc F) G⟯ ≠
      F⟮algebraMap F[X] (_root_.RatFunc F) H⟯) :
    Relation.ReflTransGen RittMove (gs ++ [G]) (hs ++ [H]) := by
  obtain ⟨hGi, hgs, hfG⟩ := hg.of_append_singleton
  obtain ⟨hHi, hhs, hfH⟩ := hh.of_append_singleton
  have hG2 := hGi.two_le_natDegree
  have hH2 := hHi.two_le_natDegree
  have hf0 : 0 < f.natDegree := Nat.pos_of_ne_zero fun h ↦ hf (by rw [h, Nat.cast_zero])
  obtain ⟨P₁, P₂, E, hP, hP₁i, hP₂i, hd₁, hd₂, hcop, hfE⟩ :=
    POLY.RatFunc.exists_comp_eq_comp_of_adjoin_ne hGi hHi hGH hf0 hf
      (hfG ▸ POLY.RatFunc.comp_mem_adjoin _ _) (hfH ▸ POLY.RatFunc.comp_mem_adjoin _ _)
  have hg' : compList gs = E.comp P₁ :=
    comp_right_cancel (by rw [← hfG, hfE, comp_assoc]) (by omega)
  have hh' : compList hs = E.comp P₂ :=
    comp_right_cancel (by rw [← hfH, hfE, hP, comp_assoc]) (by omega)
  obtain ⟨hlt₁, hc₁⟩ := natDegree_lt_of_eq_comp hf hfG hG2
  obtain ⟨hlt₂, hc₂⟩ := natDegree_lt_of_eq_comp hf hfH hH2
  have hcop' : Nat.Coprime P₁.natDegree G.natDegree := by rw [hd₁]; exact hcop.symm
  rcases Nat.lt_or_ge E.natDegree 2 with hE | hE
  · have hE1 : E.natDegree = 1 := by
      have : 0 < E.natDegree := by
        have := congrArg natDegree hfE
        rw [natDegree_comp] at this
        exact Nat.pos_of_mul_pos_right (this ▸ hf0)
      omega
    rw [hg'] at hgs
    rw [hh'] at hhs
    rw [hgs.eq_singleton (hP₁i.comp_left_of_natDegree_eq_one hE1),
      hhs.eq_singleton (hP₂i.comp_left_of_natDegree_eq_one hE1)]
    refine .single ?_
    simpa using RittMove.swap [] [] (E.comp P₁) G (E.comp P₂) H
      (by rw [comp_assoc, comp_assoc, hP]) (by rw [natDegree_comp, hE1, one_mul, hd₁])
      (by rw [natDegree_comp, hE1, one_mul, hd₂])
      (by rw [natDegree_comp, hE1, one_mul]; exact hcop')
  obtain ⟨cs, hcs⟩ := exists_isCompleteDecomposition hE
  rw [isCompleteDecomposition_iff] at hcs
  have hd : ∀ P : F[X], Indecomposable P → IsCompleteDecomposition (E.comp P) (cs ++ [P]) :=
    fun P hPi ↦ isCompleteDecomposition_iff.mpr ⟨fun a ha ↦ by
      rcases List.mem_append.mp ha with ha | ha
      · exact hcs.1 a ha
      · rw [List.mem_singleton.mp ha]; exact hPi, by rw [compList_append_singleton, hcs.2]⟩
  have IH₁ := ih _ hlt₁ hc₁ _ _ hgs (hg' ▸ hd P₁ hP₁i)
  have IH₂ := ih _ hlt₂ hc₂ _ _ hhs (hh' ▸ hd P₂ hP₂i)
  have hmove := RittMove.swap cs [] P₁ G P₂ H hP hd₁ hd₂.symm hcop'
  refine ((reflTransGen_rittMove_append_right IH₁ [G]).tail ?_).trans
    (reflTransGen_rittMove_append_right (reflTransGen_rittMove_symm IH₂) [H])
  simpa only [List.append_assoc, List.singleton_append] using hmove

/-- **Ritt's first theorem, chain form.** If `char F ∤ deg f`, any two complete decompositions
of `f` are connected by a chain of elementary moves (Schinzel, Theorem 7, p. 21). -/
theorem reflTransGen_rittMove {f : F[X]} (hf : (f.natDegree : F) ≠ 0) {gs hs : List F[X]}
    (hg : IsCompleteDecomposition f gs) (hh : IsCompleteDecomposition f hs) :
    Relation.ReflTransGen RittMove gs hs := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f gs hs with
  | _ n ih =>
  have ih' : ∀ p : F[X], p.natDegree < f.natDegree → (p.natDegree : F) ≠ 0 →
      ∀ gs hs : List F[X], IsCompleteDecomposition p gs → IsCompleteDecomposition p hs →
        Relation.ReflTransGen RittMove gs hs :=
    fun p hlt hc gs' hs' h₁ h₂ ↦ ih _ (hn ▸ hlt) hc h₁ h₂ rfl
  have hnil : ∀ {l l' : List F[X]}, IsCompleteDecomposition f l →
      IsCompleteDecomposition f l' → l = [] → l' = [] := by
    rintro l l' hl hl' rfl
    by_contra hne
    have := hl'.two_le_natDegree hne
    rw [isCompleteDecomposition_nil_iff.mp hl, natDegree_X] at this
    omega
  rcases eq_nil_or_eq_append_singleton gs with rfl | ⟨gs', G, rfl⟩
  · rw [hnil hg hh rfl]
  rcases eq_nil_or_eq_append_singleton hs with rfl | ⟨hs', H, rfl⟩
  · exact absurd (hnil hh hg rfl) (by simp)
  have hsingle : ∀ {l l' : List F[X]} {G : F[X]}, IsCompleteDecomposition f ([] ++ [G]) →
      IsCompleteDecomposition f l' → l' = [] ++ [G] := by
    intro l l' G hl hl'
    have hfG : f = G := by rw [← (isCompleteDecomposition_iff.mp hl).2]; simp
    rw [hl'.eq_singleton (hfG ▸ (hl.of_append_singleton).1), hfG]
    rfl
  rcases eq_or_ne gs' [] with rfl | hgs'
  · rw [hsingle (l := []) hg hh]
  rcases eq_or_ne hs' [] with rfl | hhs'
  · rw [hsingle (l := []) hh hg]
  by_cases hGH : F⟮algebraMap F[X] (_root_.RatFunc F) G⟯ = F⟮algebraMap F[X] (_root_.RatFunc F) H⟯
  · exact reflTransGen_rittMove_of_adjoin_eq ih' hf hg hh hhs' hGH
  · exact reflTransGen_rittMove_of_adjoin_ne ih' hf hg hh hGH

/-- **Ritt's first theorem.** Let `f ∈ F[x]` with `char F ∤ deg f`. Any two complete
decompositions `f = g₁ ∘ ⋯ ∘ gᵣ = h₁ ∘ ⋯ ∘ hₛ` have the same length, their degree sequences are
permutations of each other, and the second is reached from the first by finitely many
elementary moves (Schinzel, Theorem 7, p. 21). -/
theorem ritt_first {f : F[X]} (hf : (f.natDegree : F) ≠ 0) {gs hs : List F[X]}
    (hg : IsCompleteDecomposition f gs) (hh : IsCompleteDecomposition f hs) :
    gs.length = hs.length ∧ (gs.map natDegree).Perm (hs.map natDegree) ∧
      Relation.ReflTransGen RittMove gs hs := by
  have h := reflTransGen_rittMove hf hg hh
  exact ⟨(length_eq_and_perm_of_reflTransGen h).1, (length_eq_and_perm_of_reflTransGen h).2, h⟩

/-- **Indecomposability over extension fields.** If `f ∈ F[x]` is indecomposable over `F` and
`char F ∤ deg f`, then `f` is indecomposable over every extension field `K` of `F`
(Schinzel, Theorem 6, p. 20). -/
theorem Indecomposable.map {f : F[X]} (hf : Indecomposable f) (hdeg : (f.natDegree : F) ≠ 0)
    (K : Type*) [Field K] [Algebra F K] :
    Indecomposable (f.map (algebraMap F K)) := by
  have hf2 := hf.two_le_natDegree
  have hn : (f.map (algebraMap F K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap F K).injective f
  refine indecomposable_iff.mpr ⟨hn ▸ hf2, fun G H hGH ↦ ?_⟩
  have hdeg' : f.natDegree = G.natDegree * H.natDegree := by rw [← hn, hGH, natDegree_comp]
  rcases Nat.eq_zero_or_pos H.natDegree with h0 | hH
  · rw [h0, mul_zero] at hdeg'; omega
  obtain ⟨g, h, hgh, hg, hh⟩ := exists_comp_of_map_eq_comp (algebraMap F K) hdeg hGH hH
  rw [← hg, ← hh]
  exact hf.natDegree_le_one_or hgh

/-! ### The examples in characteristic `2` -/

/-- In characteristic `p`,
`x^{p+1} ∘ (x^p + x) ∘ (x^p - x) = (x^{p²} - x^{p²-p+1} - x^p + x) ∘ x^{p+1}`
(Schinzel, Example 4, p. 23). -/
theorem ritt_counterexample_comp_eq (p : ℕ) [Fact p.Prime] :
    (X ^ (p + 1) : (ZMod p)[X]).comp ((X ^ p + X).comp (X ^ p - X)) =
      (X ^ (p ^ 2) - X ^ (p ^ 2 - p + 1) - X ^ p + X).comp (X ^ (p + 1)) := by
  have hp := (Fact.out : p.Prime).two_le
  have e : (p + 1) * (p ^ 2 - p + 1) = p ^ 3 + 1 := by
    zify [show p ≤ p ^ 2 by nlinarith]
    ring
  simp only [add_comp, sub_comp, pow_comp, X_comp, ← pow_mul, e]
  rw [sub_pow_char, ← pow_mul,
    show (X ^ (p * p) - X ^ p + (X ^ p - X) : (ZMod p)[X]) = X ^ (p * p) - X by ring,
    pow_succ, sub_pow_char, ← pow_mul]
  ring

/-- Over `𝔽₂`, the coefficients of `g ∘ h` for `deg g ≤ 2`, using `h² = h(x²)`. -/
theorem coeff_comp_of_natDegree_le_two {g : (ZMod 2)[X]} (hg : g.natDegree ≤ 2) (h : (ZMod 2)[X])
    (n : ℕ) :
    (g.comp h).coeff n = g.coeff 2 * (if 2 ∣ n then h.coeff (n / 2) else 0) +
      g.coeff 1 * h.coeff n + g.coeff 0 * (if n = 0 then 1 else 0) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' g (Nat.lt_succ_of_le hg)]
  have h2 : h ^ 2 = expand (ZMod 2) 2 h := (ZMod.expand_card h).symm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_comp, mul_comp, C_comp,
    pow_comp, X_comp, pow_zero, pow_one, one_comp, h2, coeff_add, coeff_C_mul, coeff_expand two_pos,
    coeff_one]
  ring

/-- A nontrivial decomposition of a quartic has two quadratic factors. -/
theorem natDegree_eq_two_of_comp_eq_of_natDegree_eq_four {f g h : (ZMod 2)[X]}
    (hf : f.natDegree = 4) (hfgh : f = g.comp h) (hg : ¬ g.natDegree ≤ 1)
    (hh : ¬ h.natDegree ≤ 1) :
    g.natDegree = 2 ∧ h.natDegree = 2 := by
  rw [hfgh, natDegree_comp] at hf
  have : g.natDegree ≤ 2 := by nlinarith
  have : h.natDegree ≤ 2 := by nlinarith
  constructor <;> nlinarith

/-- `x⁴ - x³ - x² + x` is indecomposable over `𝔽₂`: a composition of two quadratics has no `x³`
term in characteristic `2` (Schinzel, Example 4, p. 23). -/
theorem indecomposable_X_pow_four_sub_X_pow_three_sub_X_sq_add_X :
    Indecomposable (X ^ 4 - X ^ 3 - X ^ 2 + X : (ZMod 2)[X]) := by
  have hf : (X ^ 4 - X ^ 3 - X ^ 2 + X : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  refine indecomposable_iff.mpr ⟨by omega, fun g h hfgh ↦ ?_⟩
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hg, hh⟩ := natDegree_eq_two_of_comp_eq_of_natDegree_eq_four hf hfgh hc.1 hc.2
  have e := congrArg (fun p ↦ p.coeff 3) hfgh
  simp only [coeff_comp_of_natDegree_le_two hg.le] at e
  rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < 3)] at e
  simp [coeff_X_pow, coeff_X] at e

/-- Over `𝔽₂` the polynomial `(x³ ∘ (x² + x) ∘ (x² - x))` has the complete decompositions
`[x³, x² + x, x² - x]` and `[x⁴ - x³ - x² + x, x³]`, of lengths `3` and `2`; Ritt's first
theorem fails without its hypothesis `char F ∤ deg f` (Schinzel, Example 4, p. 23). -/
theorem ritt_counterexample_isCompleteDecomposition :
    IsCompleteDecomposition ((X ^ 3 : (ZMod 2)[X]).comp ((X ^ 2 + X).comp (X ^ 2 - X)))
        [X ^ 3, X ^ 2 + X, X ^ 2 - X] ∧
      IsCompleteDecomposition ((X ^ 3 : (ZMod 2)[X]).comp ((X ^ 2 + X).comp (X ^ 2 - X)))
        [X ^ 4 - X ^ 3 - X ^ 2 + X, X ^ 3] := by
  have h3 : Indecomposable (X ^ 3 : (ZMod 2)[X]) :=
    indecomposable_of_prime_natDegree (by rw [natDegree_X_pow]; exact Nat.prime_three)
  refine ⟨isCompleteDecomposition_iff.mpr ⟨?_, by simp⟩, isCompleteDecomposition_iff.mpr ⟨?_, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl)
    · exact h3
    · exact indecomposable_of_prime_natDegree (by
        rw [show (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 by compute_degree!]; exact Nat.prime_two)
    · exact indecomposable_of_prime_natDegree (by
        rw [show (X ^ 2 - X : (ZMod 2)[X]).natDegree = 2 by compute_degree!]; exact Nat.prime_two)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl)
    · exact indecomposable_X_pow_four_sub_X_pow_three_sub_X_sq_add_X
    · exact h3
  · rw [compList_cons, compList_singleton]
    exact (ritt_counterexample_comp_eq 2).symm

/-- `x⁴ + x² + x` is indecomposable over `𝔽₂` (Schinzel, Example 3, p. 21). -/
theorem indecomposable_X_pow_four_add_X_sq_add_X :
    Indecomposable (X ^ 4 + X ^ 2 + X : (ZMod 2)[X]) := by
  have hf : (X ^ 4 + X ^ 2 + X : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  refine indecomposable_iff.mpr ⟨by omega, fun g h hfgh ↦ ?_⟩
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hg, hh⟩ := natDegree_eq_two_of_comp_eq_of_natDegree_eq_four hf hfgh hc.1 hc.2
  have e4 := congrArg (fun p ↦ p.coeff 4) hfgh
  have e2 := congrArg (fun p ↦ p.coeff 2) hfgh
  have e1 := congrArg (fun p ↦ p.coeff 1) hfgh
  simp only [coeff_comp_of_natDegree_le_two hg.le] at e4 e2 e1
  rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < 4)] at e4
  have key : ∀ a b d e : ZMod 2, 1 = a * d → 1 = a * e + b * d → 1 = b * e → False := by decide
  exact key (g.coeff 2) (g.coeff 1) (h.coeff 2) (h.coeff 1)
    (by simpa [coeff_X_pow, coeff_X] using e4)
    (by simpa [coeff_X_pow, coeff_X] using e2) (by simpa [coeff_X_pow, coeff_X] using e1)

/-- If `c` lies in a field of characteristic `2` and `c³ + c + 1 = 0`, then
`x⁴ + x² + x = (x² + cx)² + c⁻¹ (x² + cx)` (Schinzel, Example 3, p. 21, with `c ∈ 𝔽₈`). -/
theorem X_pow_four_add_X_sq_add_X_eq_comp {K : Type*} [Field K] [CharP K 2] {c : K}
    (hc : c ^ 3 + c + 1 = 0) :
    (X ^ 4 + X ^ 2 + X : K[X]) = (X ^ 2 + C c⁻¹ * X).comp (X ^ 2 + C c * X) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have key : c ^ 2 + c⁻¹ = 1 := by
    field_simp
    linear_combination hc - c * h2
  have h2' : (2 : K[X]) = 0 := by rw [← map_ofNat C 2, h2, C_0]
  have key' : C c ^ 2 + C c⁻¹ = 1 := by simpa using congrArg C key
  have hinv : C c⁻¹ * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
  simp only [add_comp, pow_comp, mul_comp, X_comp, C_comp]
  linear_combination (-(C c * X ^ 3)) * h2' - X ^ 2 * key' - X * hinv

/-- `𝔽₈` contains a root of `x³ + x + 1`: a nonzero `c ≠ 1` satisfies `c⁷ = 1`, and
`x⁶ + ⋯ + 1 = (x³ + x + 1)(x³ + x² + 1)` in characteristic `2`; if `c` is a root of the second
factor then `c⁻¹` is a root of the first. -/
theorem exists_galoisField_two_three_pow_three_add_add_one_eq_zero :
    ∃ c : GaloisField 2 3, c ^ 3 + c + 1 = 0 := by
  classical
  have hcard : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by norm_num)
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hcard' : Fintype.card (GaloisField 2 3) = 8 := by rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨c, hc0, hc1⟩ : ∃ c : GaloisField 2 3, c ≠ 0 ∧ c ≠ 1 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have : (Finset.univ : Finset (GaloisField 2 3)) ⊆ {0, 1} := fun c _ ↦ by
      by_cases h : c = 0
      · simp [h]
      · simp [hcon c h]
    have := Finset.card_le_card this
    rw [Finset.card_univ, hcard'] at this
    exact absurd (this.trans Finset.card_le_two) (by norm_num)
  have h8 : c ^ 8 = c := by rw [← hcard']; exact FiniteField.pow_card c
  have h2 : (2 : GaloisField 2 3) = 0 := by exact_mod_cast CharP.cast_eq_zero (GaloisField 2 3) 2
  have hprod : (c ^ 3 + c + 1) * (c ^ 3 + c ^ 2 + 1) = 0 := by
    have h7 : (c - 1) * ((c ^ 3 + c + 1) * (c ^ 3 + c ^ 2 + 1)) = 0 := by
      apply mul_left_cancel₀ hc0
      linear_combination h8 + c ^ 4 * (c - 1) * h2
    exact (mul_eq_zero.mp h7).resolve_left (sub_ne_zero.mpr hc1)
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨c, h⟩
  · refine ⟨c⁻¹, ?_⟩
    field_simp
    linear_combination h

/-- `x⁴ + x² + x` decomposes over `𝔽₈`, although it is indecomposable over `𝔽₂`; the
hypothesis `char F ∤ deg f` cannot be dropped from `POLY.Polynomial.Indecomposable.map`
(Schinzel, Example 3, p. 21). -/
theorem not_indecomposable_map_X_pow_four_add_X_sq_add_X :
    ¬ Indecomposable ((X ^ 4 + X ^ 2 + X : (ZMod 2)[X]).map
      (algebraMap (ZMod 2) (GaloisField 2 3))) := by
  obtain ⟨c, hc⟩ := exists_galoisField_two_three_pow_three_add_add_one_eq_zero
  intro hI
  have hmap : (X ^ 4 + X ^ 2 + X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 3)) =
      X ^ 4 + X ^ 2 + X := by simp
  rw [hmap] at hI
  rcases hI.natDegree_le_one_or (X_pow_four_add_X_sq_add_X_eq_comp hc) with h | h
  · rw [show (X ^ 2 + C c⁻¹ * X : (GaloisField 2 3)[X]).natDegree = 2 by compute_degree!] at h
    omega
  · rw [show (X ^ 2 + C c * X : (GaloisField 2 3)[X]).natDegree = 2 by compute_degree!] at h
    omega

end Polynomial

end POLY
