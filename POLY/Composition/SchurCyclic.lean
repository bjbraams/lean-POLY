/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Schur's theorem on primitive groups with a regular cyclic subgroup

Let a group `G` act on `ℤ/n` and contain an element `c` acting as the translation `x ↦ x + 1`.
The orbits of the stabilizer `G₀` of `0` are the basic sets of Schur's ring; this file works with
them directly. **Schur's theorem** (1933): if `n` is composite and the action is primitive, then
it is doubly transitive.

The proof follows Schur's method in the form of Evdokimov–Ponomarenko.

1. For `g ∈ G` and `a, b ∈ ℤ/n` the difference `g b - g a` is the image of `b - a` under an
   element of `G₀` (`exists_mem_stabilizer_smul_sub_eq`). Hence every `G₀`-invariant set `T`
   generates a subgroup that is a block (`isBlock_closure`).
2. In the group algebra `𝔽_p[ℤ/n]` the products of `G₀`-invariant elements are `G₀`-invariant,
   and by the Frobenius `(∑_{t ∈ T} t)^p = ∑_{t ∈ T} p t`. Hence the number of `t ∈ T` with
   `p t = z` is, modulo `p`, a `G₀`-invariant function of `z`. If `p ∣ n`, the points where it is
   nonzero modulo `p` generate a subgroup inside `p (ℤ/n) ≠ ℤ/n`, a block; by primitivity this
   number vanishes modulo `p` for `z ≠ 0` (`card_filter_nsmul_eq_zero`).
3. Let `p` be the least prime factor of `n`, `P` the subgroup of order `p`, and `X` the
   `G₀`-orbit of a generator of `P`. By step 2, `X \ P` is a union of cosets of `P`. Counting
   the pairs `u, u - g` in `X` for `g ∈ X ∩ P` and for `g ∈ X \ P` (the number does not depend
   on `g ∈ X`) gives `X ∩ P = P \ {0}` and shows that `X ∪ {0}` is a subgroup, hence a block,
   hence everything.

## Main results

* `POLY.ZModAction.exists_mem_stabilizer_smul_sub_eq`: differences are moved by `G₀`.
* `POLY.ZModAction.isBlock_closure`: a `G₀`-invariant set generates a block.
* `POLY.ZModAction.card_filter_nsmul_eq_zero`: Schur's congruence.
* `POLY.ZModAction.isMultiplyPretransitive_two_of_not_prime`: **Schur's theorem**.

## References

* I. Schur, *Zur Theorie der einfach transitiven Permutationsgruppen*, S.-B. Preuss. Akad. Wiss.,
  Phys.-Math. Kl. (1933), 598–623.
* H. Wielandt, *Finite Permutation Groups*, Academic Press (1964), Theorem 25.3.
* S. Evdokimov and I. Ponomarenko, *A new look at the Burnside–Schur theorem*, Bull. London
  Math. Soc. 37 (2005), 535–546 (arXiv:math/0310373), Lemma 2.1 and Theorem 3.1.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Appendix C, Theorem 4, p. 496.
-/

public section

open MulAction

open scoped Pointwise

namespace POLY

namespace ZModAction

variable {n : ℕ} {G : Type*} [Group G] [MulAction G (ZMod n)] {c : G}

/-- Powers of a translation by `1` translate by their exponent. -/
theorem pow_smul_eq_add (hc : ∀ x : ZMod n, c • x = x + 1) (k : ℕ) (x : ZMod n) :
    (c ^ k) • x = x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, ih, hc, Nat.cast_succ, add_assoc]

variable [NeZero n]

/-- The translation by `a ∈ ℤ/n` is realized by `c ^ a.val`. -/
theorem pow_val_smul_eq_add (hc : ∀ x : ZMod n, c • x = x + 1) (a x : ZMod n) :
    (c ^ a.val) • x = x + a := by
  rw [pow_smul_eq_add hc, ZMod.natCast_zmod_val]

/-- The inverse of the translation by `a` translates by `-a`. -/
theorem inv_pow_val_smul_eq_sub (hc : ∀ x : ZMod n, c • x = x + 1) (a x : ZMod n) :
    (c ^ a.val)⁻¹ • x = x - a := by
  rw [inv_smul_eq_iff, pow_val_smul_eq_add hc, sub_add_cancel]

/-- **Differences are moved by the point stabilizer**: for `g ∈ G` and `a, b ∈ ℤ/n` there is
`h ∈ G₀` with `h (b - a) = g b - g a`. -/
theorem exists_mem_stabilizer_smul_sub_eq (hc : ∀ x : ZMod n, c • x = x + 1) (g : G)
    (a b : ZMod n) :
    ∃ h ∈ stabilizer G (0 : ZMod n), h • (b - a) = g • b - g • a := by
  refine ⟨(c ^ (g • a).val)⁻¹ * g * c ^ a.val, ?_, ?_⟩ <;>
    simp only [mem_stabilizer_iff, mul_smul, pow_val_smul_eq_add hc,
      inv_pow_val_smul_eq_sub hc, zero_add, sub_self, sub_add_cancel]

/-- A `G₀`-invariant set of differences is respected by all of `G`: if `x - y ∈ T` then
`g x - g y ∈ T`. -/
theorem smul_sub_smul_mem (hc : ∀ x : ZMod n, c • x = x + 1) {T : Set (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) (g : G) {x y : ZMod n}
    (hxy : x - y ∈ T) : g • x - g • y ∈ T := by
  obtain ⟨h, hh, hgh⟩ := exists_mem_stabilizer_smul_sub_eq hc g y x
  exact hgh ▸ hT h hh _ hxy

omit [NeZero n] in
/-- An element of `G₀` fixes `0`. -/
theorem smul_zero_of_mem_stabilizer {h : G} (hh : h ∈ stabilizer G (0 : ZMod n)) :
    h • (0 : ZMod n) = 0 :=
  hh

/-- The key property of the subgroup generated by a `G₀`-invariant set `T`: for `k` in it and
`g ∈ G`, also `g k - g 0` lies in it. -/
theorem smul_sub_smul_zero_mem_closure (hc : ∀ x : ZMod n, c • x = x + 1) {T : Set (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) {k : ZMod n}
    (hk : k ∈ AddSubgroup.closure T) (g : G) :
    g • k - g • (0 : ZMod n) ∈ AddSubgroup.closure T := by
  induction hk using AddSubgroup.closure_induction generalizing g with
  | mem x hx =>
    exact AddSubgroup.subset_closure (smul_sub_smul_mem hc hT g (by rwa [sub_zero]))
  | zero => rw [sub_self]; exact zero_mem _
  | add a b _ _ iha ihb =>
    obtain ⟨h, hh, hgh⟩ := exists_mem_stabilizer_smul_sub_eq hc g a (a + b)
    have hb := ihb h
    rw [add_sub_cancel_left] at hgh
    rw [smul_zero_of_mem_stabilizer hh, sub_zero, hgh] at hb
    rw [← sub_add_sub_cancel _ (g • a)]
    exact add_mem hb (iha g)
  | neg a _ iha =>
    obtain ⟨h, hh, hgh⟩ := exists_mem_stabilizer_smul_sub_eq hc g (-a) 0
    have ha := iha h
    rw [zero_sub, neg_neg] at hgh
    rw [smul_zero_of_mem_stabilizer hh, sub_zero, hgh] at ha
    rw [← neg_sub]
    exact neg_mem ha

/-- Membership in a translate of the subgroup generated by a `G₀`-invariant set: `y ∈ g • B` iff
`y - g 0 ∈ B`. -/
theorem mem_smul_closure_iff (hc : ∀ x : ZMod n, c • x = x + 1) {T : Set (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) (g : G) (y : ZMod n) :
    y ∈ g • (AddSubgroup.closure T : Set (ZMod n)) ↔
      y - g • (0 : ZMod n) ∈ AddSubgroup.closure T := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]
  constructor
  · intro hy
    simpa using smul_sub_smul_zero_mem_closure hc hT hy g
  · intro hy
    obtain ⟨h, hh, hgh⟩ := exists_mem_stabilizer_smul_sub_eq hc g⁻¹ (g • 0) y
    have := smul_sub_smul_zero_mem_closure hc hT hy h
    rwa [smul_zero_of_mem_stabilizer hh, sub_zero, hgh, inv_smul_smul, sub_zero] at this

/-- **A `G₀`-invariant set generates a block.** -/
theorem isBlock_closure (hc : ∀ x : ZMod n, c • x = x + 1) {T : Set (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) :
    IsBlock G (AddSubgroup.closure T : Set (ZMod n)) := by
  rw [isBlock_iff_smul_eq_smul_of_nonempty]
  rintro g₁ g₂ ⟨x, hx₁, hx₂⟩
  rw [mem_smul_closure_iff hc hT] at hx₁ hx₂
  ext y
  rw [mem_smul_closure_iff hc hT, mem_smul_closure_iff hc hT]
  have hd : g₁ • (0 : ZMod n) - g₂ • 0 ∈ AddSubgroup.closure T := by
    simpa using sub_mem hx₂ hx₁
  constructor
  · intro hy
    simpa using add_mem hy hd
  · intro hy
    simpa using sub_mem hy hd

section Congruence

open AddMonoidAlgebra

omit [NeZero n] in
/-- An invariant set is invariant in both directions: `h z ∈ T ↔ z ∈ T` for `h ∈ G₀`. -/
theorem smul_mem_iff_of_invariant {T : Set (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) {h : G}
    (hh : h ∈ stabilizer G (0 : ZMod n)) (z : ZMod n) : h • z ∈ T ↔ z ∈ T :=
  ⟨fun hz ↦ by simpa using hT h⁻¹ (inv_mem hh) _ hz, hT h hh z⟩

/-- **Products of `G₀`-invariant elements of the group algebra are `G₀`-invariant**: the
transitivity module of Schur is closed under multiplication. -/
theorem coeff_mul_smul_eq {R : Type*} [CommSemiring R] (hc : ∀ x : ZMod n, c • x = x + 1)
    {F₁ F₂ : AddMonoidAlgebra R (ZMod n)}
    (h₁ : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ z, F₁.coeff (h • z) = F₁.coeff z)
    (h₂ : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ z, F₂.coeff (h • z) = F₂.coeff z)
    {h : G} (hh : h ∈ stabilizer G (0 : ZMod n)) (z : ZMod n) :
    (F₁ * F₂).coeff (h • z) = (F₁ * F₂).coeff z := by
  rw [coeff_mul_apply_left, coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp), ← Equiv.sum_comp (MulAction.toPerm h)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  obtain ⟨h', hh', e⟩ := exists_mem_stabilizer_smul_sub_eq hc h b z
  rw [MulAction.toPerm_apply, h₁ h hh, neg_add_eq_sub, ← e, h₂ h' hh', neg_add_eq_sub]

omit [NeZero n] in
/-- The indicator `∑_{t ∈ T} t` of a `G₀`-invariant set in the group algebra is
`G₀`-invariant. -/
theorem coeff_sum_single_smul_eq {R : Type*} [CommSemiring R] {T : Finset (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) {h : G}
    (hh : h ∈ stabilizer G (0 : ZMod n)) (z : ZMod n) :
    (∑ t ∈ T, single t (1 : R)).coeff (h • z) = (∑ t ∈ T, single t (1 : R)).coeff z := by
  have := smul_mem_iff_of_invariant (T := (T : Set (ZMod n))) hT hh z
  simp only [Finset.mem_coe] at this
  simp [coeff_sum, coeff_single, Finsupp.single_apply, this]

/-- Powers of `G₀`-invariant elements of the group algebra are `G₀`-invariant. -/
theorem coeff_pow_smul_eq {R : Type*} [CommSemiring R] (hc : ∀ x : ZMod n, c • x = x + 1)
    {F : AddMonoidAlgebra R (ZMod n)}
    (hF : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ z, F.coeff (h • z) = F.coeff z) (k : ℕ)
    {h : G} (hh : h ∈ stabilizer G (0 : ZMod n)) (z : ZMod n) :
    (F ^ k).coeff (h • z) = (F ^ k).coeff z := by
  induction k generalizing h z with
  | zero =>
    have h0 : ∀ x ∈ ({0} : Finset (ZMod n)), ∀ g ∈ stabilizer G (0 : ZMod n), g • x ∈
        ({0} : Finset (ZMod n)) := by
      simp +contextual
    have := coeff_sum_single_smul_eq (R := R) (fun g hg x hx ↦ h0 x hx g hg) hh z
    rwa [Finset.sum_singleton, ← one_def] at this
  | succ k ih => exact coeff_mul_smul_eq hc (fun _ hg x ↦ ih hg x) hF hh z

/-- **Schur's congruence**: for a `G₀`-invariant set `T` and a prime `p`, the number of `t ∈ T`
with `p t = z` is, modulo `p`, constant on the `G₀`-orbits. -/
theorem card_filter_nsmul_smul_eq (hc : ∀ x : ZMod n, c • x = x + 1) (p : ℕ) [Fact p.Prime]
    {T : Finset (ZMod n)} (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) {h : G}
    (hh : h ∈ stabilizer G (0 : ZMod n)) (z : ZMod n) :
    ((T.filter fun t ↦ p • t = h • z).card : ZMod p) = ((T.filter fun t ↦ p • t = z).card) := by
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod n)) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (ZMod p) _) p
  have hpow : (∑ t ∈ T, single t (1 : ZMod p)) ^ p = ∑ t ∈ T, single (p • t) 1 := by
    rw [sum_pow_char]
    simp only [single_pow, one_pow]
  have hcoeff : ∀ w, ((∑ t ∈ T, single t (1 : ZMod p)) ^ p).coeff w =
      ((T.filter fun t ↦ p • t = w).card : ZMod p) := by
    intro w
    rw [hpow, coeff_sum, Finset.sum_apply', Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  rw [← hcoeff, ← hcoeff]
  exact coeff_pow_smul_eq hc (fun _ hg x ↦ coeff_sum_single_smul_eq hT hg x) p hh z

end Congruence

section Schur

open Finset

/-- **Schur's congruence, vanishing form.** If the action is primitive, `p` is a prime dividing
`n` and `T` is `G₀`-invariant, then for `z ≠ 0` the number of `t ∈ T` with `p t = z` is divisible
by `p` (Evdokimov–Ponomarenko, Lemma 2.1). -/
theorem card_filter_nsmul_eq_zero [IsPreprimitive G (ZMod n)] (hc : ∀ x : ZMod n, c • x = x + 1)
    {p : ℕ} [Fact p.Prime] (hpn : p ∣ n) {T : Finset (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) {z : ZMod n} (hz : z ≠ 0) :
    ((T.filter fun t ↦ p • t = z).card : ZMod p) = 0 := by
  by_contra hne
  let S : Set (ZMod n) := {w | ((T.filter fun t ↦ p • t = w).card : ZMod p) ≠ 0}
  have hS : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ S, h • x ∈ S := fun h hh x hx ↦ by
    simpa only [S, Set.mem_ofPred_eq, card_filter_nsmul_smul_eq hc p hT hh] using hx
  rcases (isBlock_closure hc hS).subsingleton_or_eq_univ with hsub | huniv
  · exact hz (hsub (AddSubgroup.subset_closure hne) (zero_mem _))
  · have h1 : (1 : ZMod n) ∈ AddSubgroup.closure S := by
      rw [← SetLike.mem_coe, huniv]
      exact Set.mem_univ _
    have hle : AddSubgroup.closure S ≤ (AddMonoidHom.mulLeft (p : ZMod n)).range := by
      rw [AddSubgroup.closure_le]
      intro w hw
      obtain ⟨t, ht⟩ := Finset.card_pos.1
        (Nat.pos_of_ne_zero fun h0 ↦ hw (by rw [h0, Nat.cast_zero]))
      exact ⟨t, by simpa [nsmul_eq_mul] using (Finset.mem_filter.1 ht).2⟩
    obtain ⟨t, ht⟩ := hle h1
    have ht' : (p : ZMod n) * t = 1 := ht
    have := congrArg (ZMod.castHom hpn (ZMod p)) ht'
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_one] at this
    exact zero_ne_one this

/-- The kernel of multiplication by `p`, as a finset, has `p` elements when it is a subgroup of
order `p`. -/
theorem card_filter_nsmul_eq_zero_eq {p : ℕ} {P : AddSubgroup (ZMod n)}
    (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p) :
    (univ.filter fun x : ZMod n ↦ p • x = 0).card = p := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ (hP x).symm)).trans hPc

/-- **`X \ P` is a union of cosets of `P`**: if `z` lies in a `G₀`-invariant set `X` but not in
the subgroup `P` of order `p`, then so does `z + q` for every `q ∈ P`. -/
theorem add_mem_of_nsmul_ne_zero [IsPreprimitive G (ZMod n)] (hc : ∀ x : ZMod n, c • x = x + 1)
    {p : ℕ} [Fact p.Prime] (hpn : p ∣ n) {P : AddSubgroup (ZMod n)}
    (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p) {X : Finset (ZMod n)}
    (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X) {z : ZMod n} (hz : z ∈ X)
    (hzP : p • z ≠ 0) {q : ZMod n} (hq : p • q = 0) : z + q ∈ X := by
  set F := X.filter fun t ↦ p • t = p • z
  have hPf := card_filter_nsmul_eq_zero_eq hP hPc
  have h0 : (F.card : ZMod p) = 0 := card_filter_nsmul_eq_zero hc hpn hX hzP
  have hsub : F ⊆ (univ.filter fun x : ZMod n ↦ p • x = 0).map (addLeftEmbedding z) := by
    intro t ht
    refine mem_map.2 ⟨t - z, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
    rw [smul_sub, (mem_filter.1 ht).2, sub_self]
  have hcard : F.card ≤ p := by
    have := card_le_card hsub
    rwa [card_map, hPf] at this
  have hpos : 0 < F.card := card_pos.2 ⟨z, mem_filter.2 ⟨hz, rfl⟩⟩
  have hF : F.card = p :=
    le_antisymm hcard (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).1 h0))
  have heq := eq_of_subset_of_card_le hsub (by rw [card_map, hPf, hF])
  have hmem : z + q ∈ F := heq ▸ mem_map.2 ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩
  exact (mem_filter.1 hmem).1

/-- **Schur's intersection numbers**: for a `G₀`-invariant set `X`, the number of `u ∈ X` with
`u - g ∈ X` is constant on the `G₀`-orbits of `g`. -/
theorem card_filter_sub_smul_mem (hc : ∀ x : ZMod n, c • x = x + 1) {X : Finset (ZMod n)}
    (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X) {h : G}
    (hh : h ∈ stabilizer G (0 : ZMod n)) (g : ZMod n) :
    (X.filter fun u ↦ u - h • g ∈ X).card = (X.filter fun u ↦ u - g ∈ X).card := by
  have hX' : ∀ k ∈ stabilizer G (0 : ZMod n), ∀ x ∈ (X : Set (ZMod n)),
      k • x ∈ (X : Set (ZMod n)) := hX
  symm
  refine card_nbij' (h • ·) (h⁻¹ • ·) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [coe_filter, Set.mem_ofPred_eq] at hu ⊢
    exact ⟨hX h hh u hu.1, smul_sub_smul_mem hc hX' h hu.2⟩
  · intro u hu
    simp only [coe_filter, Set.mem_ofPred_eq] at hu ⊢
    refine ⟨hX h⁻¹ (inv_mem hh) u hu.1, ?_⟩
    simpa using smul_sub_smul_mem hc hX' h⁻¹ hu.2
  · intro u _
    simp
  · intro u _
    simp

/-- Lower bound for Schur's intersection numbers at `g ∈ X ∩ P`: the points of `X \ P` and the
`u ∈ X ∩ P` with `u - g ∈ X` all have `u - g ∈ X`. -/
theorem card_add_card_le_card_filter_sub_mem [IsPreprimitive G (ZMod n)]
    (hc : ∀ x : ZMod n, c • x = x + 1) {p : ℕ} [Fact p.Prime] (hpn : p ∣ n)
    {P : AddSubgroup (ZMod n)} (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p)
    {X : Finset (ZMod n)} (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X)
    {g : ZMod n} (hgP : p • g = 0) :
    (X.filter fun u ↦ p • u ≠ 0).card +
        ((X.filter fun u ↦ p • u = 0).filter fun u ↦ u - g ∈ X).card ≤
      (X.filter fun u ↦ u - g ∈ X).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun u hu ↦ ?_
    simp only [mem_union, mem_filter] at hu ⊢
    rcases hu with ⟨hu, hpu⟩ | ⟨⟨hu, _⟩, hug⟩
    · refine ⟨hu, ?_⟩
      simpa [sub_eq_add_neg] using add_mem_of_nsmul_ne_zero hc hpn hP hPc hX hu hpu
        (q := -g) (by rw [smul_neg, hgP, neg_zero])
    · exact ⟨hu, hug⟩
  · exact disjoint_left.2 fun u h₁ h₂ ↦
      (mem_filter.1 h₁).2 (mem_filter.1 (mem_filter.1 h₂).1).2

/-- `|X ∩ P| + |P \ X| = |P| = p`. -/
theorem card_filter_add_card_filter_notMem {p : ℕ} {P : AddSubgroup (ZMod n)}
    (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p) (X : Finset (ZMod n)) :
    (X.filter fun u ↦ p • u = 0).card + (univ.filter fun w ↦ p • w = 0 ∧ w ∉ X).card = p := by
  have h := card_filter_add_card_filter_not (s := univ.filter fun w : ZMod n ↦ p • w = 0) (· ∈ X)
  rw [card_filter_nsmul_eq_zero_eq hP hPc] at h
  refine Eq.trans ?_ h
  congr 2 <;> ext w <;> simp [and_comm]

/-- The map `u ↦ u - g` sends the `u ∈ X ∩ P` with `u - g ∉ X` injectively into `P \ X`, for
`g ∈ P`. -/
theorem card_filter_sub_notMem_le {p : ℕ} {X : Finset (ZMod n)} {g : ZMod n}
    (hgP : p • g = 0) :
    ((X.filter fun u ↦ p • u = 0).filter fun u ↦ u - g ∉ X).card ≤
      (univ.filter fun w ↦ p • w = 0 ∧ w ∉ X).card := by
  refine card_le_card_of_injOn (· - g) (fun u hu ↦ ?_) (fun u _ v _ h ↦ sub_left_injective h)
  simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hu ⊢
  exact ⟨by rw [smul_sub, hu.1.2, hgP, sub_self], hu.2⟩

/-- **Lower bound for Schur's intersection numbers**: for `g ∈ P`,
`|X \ P| + 2 |X ∩ P| ≤ |{u ∈ X : u - g ∈ X}| + p`. -/
theorem card_add_two_mul_card_le [IsPreprimitive G (ZMod n)] (hc : ∀ x : ZMod n, c • x = x + 1)
    {p : ℕ} [Fact p.Prime] (hpn : p ∣ n) {P : AddSubgroup (ZMod n)}
    (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p) {X : Finset (ZMod n)}
    (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X) {g : ZMod n}
    (hgP : p • g = 0) :
    (X.filter fun u ↦ p • u ≠ 0).card + 2 * (X.filter fun u ↦ p • u = 0).card ≤
      (X.filter fun u ↦ u - g ∈ X).card + p := by
  have h₁ := card_add_card_le_card_filter_sub_mem hc hpn hP hPc hX hgP
  have h₂ := card_filter_add_card_filter_not (s := X.filter fun u ↦ p • u = 0) (fun u ↦ u - g ∈ X)
  have h₃ := card_filter_sub_notMem_le (X := X) hgP
  have h₄ := card_filter_add_card_filter_notMem hP hPc X
  omega

/-- **Equality case at `g ∈ X ∩ P`**: if the intersection number at `g ∈ P` is as small as
possible, then `w + g ∈ X` for every `w ∈ P \ X`. -/
theorem add_mem_of_card_filter_sub_mem_le [IsPreprimitive G (ZMod n)]
    (hc : ∀ x : ZMod n, c • x = x + 1) {p : ℕ} [Fact p.Prime] (hpn : p ∣ n)
    {P : AddSubgroup (ZMod n)} (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p)
    {X : Finset (ZMod n)} (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X)
    {g : ZMod n} (hgP : p • g = 0)
    (hA : (X.filter fun u ↦ u - g ∈ X).card + p ≤
      2 * (X.filter fun u ↦ p • u = 0).card + (X.filter fun u ↦ p • u ≠ 0).card)
    {w : ZMod n} (hw : p • w = 0) (hwX : w ∉ X) : w + g ∈ X := by
  have h₁ := card_add_card_le_card_filter_sub_mem hc hpn hP hPc hX hgP
  have h₂ := card_filter_add_card_filter_not (s := X.filter fun u ↦ p • u = 0) (fun u ↦ u - g ∈ X)
  have h₄ := card_filter_add_card_filter_notMem hP hPc X
  obtain ⟨u, hu, rfl⟩ := surj_on_of_inj_on_of_card_le
    (s := (X.filter fun u ↦ p • u = 0).filter fun u ↦ u - g ∉ X)
    (t := univ.filter fun w ↦ p • w = 0 ∧ w ∉ X) (fun u _ ↦ u - g)
    (fun u hu ↦ by
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨by rw [smul_sub, hu.1.2, hgP, sub_self], hu.2⟩)
    (fun _ _ _ _ h ↦ sub_left_injective h) (by omega) w
    (by simp only [mem_filter, mem_univ, true_and]; exact ⟨hw, hwX⟩)
  simpa using (mem_filter.1 (mem_filter.1 hu).1).1

/-- **Upper bound for Schur's intersection numbers** at `g ∈ X \ P`, with the coset `g + P`
inside the exceptional set. -/
theorem card_filter_sub_mem_add_card_le [IsPreprimitive G (ZMod n)]
    (hc : ∀ x : ZMod n, c • x = x + 1) {p : ℕ} [Fact p.Prime] (hpn : p ∣ n)
    {P : AddSubgroup (ZMod n)} (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p)
    {X : Finset (ZMod n)} (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X)
    {g : ZMod n} (hg : g ∈ X) (hgP : p • g ≠ 0) :
    (X.filter fun u ↦ u - g ∈ X).card +
        ((X.filter fun u ↦ p • u ≠ 0).filter
          fun u ↦ ¬(u - g ∈ X ∧ p • (u - g) ≠ 0)).card ≤
      ((X.filter fun u ↦ p • u = 0).filter fun u ↦ u - g ∈ X).card +
        (X.filter fun u ↦ p • u = 0).card + (X.filter fun u ↦ p • u ≠ 0).card ∧
    (univ.filter fun x : ZMod n ↦ p • x = 0).map (addLeftEmbedding g) ⊆
      (X.filter fun u ↦ p • u ≠ 0).filter fun u ↦ ¬(u - g ∈ X ∧ p • (u - g) ≠ 0) := by
  constructor
  · have hsub : (X.filter fun u ↦ u - g ∈ X) ⊆
        ((X.filter fun u ↦ p • u = 0).filter fun u ↦ u - g ∈ X) ∪
          ((X.filter fun u ↦ p • u ≠ 0).filter fun u ↦ u - g ∈ X ∧ p • (u - g) = 0) ∪
          ((X.filter fun u ↦ p • u ≠ 0).filter fun u ↦ u - g ∈ X ∧ p • (u - g) ≠ 0) := by
      intro u hu
      simp only [mem_union, mem_filter] at hu ⊢
      by_cases hpu : p • u = 0 <;> by_cases hpug : p • (u - g) = 0 <;> simp_all
    have h₁ := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h₂ : ((X.filter fun u ↦ p • u ≠ 0).filter
        fun u ↦ u - g ∈ X ∧ p • (u - g) = 0).card ≤ (X.filter fun u ↦ p • u = 0).card := by
      refine card_le_card_of_injOn (· - g) (fun u hu ↦ ?_) (fun u _ v _ h ↦ sub_left_injective h)
      simp only [coe_filter, Set.mem_ofPred_eq] at hu ⊢
      exact hu.2
    have h₃ := card_filter_add_card_filter_not (s := X.filter fun u ↦ p • u ≠ 0)
      (fun u ↦ u - g ∈ X ∧ p • (u - g) ≠ 0)
    omega
  · intro u hu
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hu
    simp only [mem_filter, mem_univ, true_and] at hq
    simp only [addLeftEmbedding_apply, mem_filter, smul_add, hq, add_zero, add_sub_cancel_left,
      ne_eq, not_true_eq_false, and_false, not_false_eq_true, and_true]
    exact ⟨add_mem_of_nsmul_ne_zero hc hpn hP hPc hX hg hgP hq, hgP⟩

/-- **Equality case at `g ∈ X \ P`**: if the intersection number at `g ∉ P` is as large as
possible, then `u - g ∈ X` for all `u ∈ X ∩ P`, and for all `u ∈ X \ P` with `u - g ∉ P`. -/
theorem sub_mem_of_le_card_filter_sub_mem [IsPreprimitive G (ZMod n)]
    (hc : ∀ x : ZMod n, c • x = x + 1) {p : ℕ} [Fact p.Prime] (hpn : p ∣ n)
    {P : AddSubgroup (ZMod n)} (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p)
    {X : Finset (ZMod n)} (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X)
    {g : ZMod n} (hg : g ∈ X) (hgP : p • g ≠ 0)
    (hA : 2 * (X.filter fun u ↦ p • u = 0).card + (X.filter fun u ↦ p • u ≠ 0).card ≤
      (X.filter fun u ↦ u - g ∈ X).card + p) :
    (∀ u ∈ X, p • u = 0 → u - g ∈ X) ∧
      ∀ u ∈ X, p • u ≠ 0 → p • (u - g) ≠ 0 → u - g ∈ X := by
  obtain ⟨h₁, h₂⟩ := card_filter_sub_mem_add_card_le hc hpn hP hPc hX hg hgP
  have h₃ := card_le_card h₂
  rw [card_map, card_filter_nsmul_eq_zero_eq hP hPc] at h₃
  have h₄ := card_le_card (filter_subset (fun u ↦ u - g ∈ X) (X.filter fun u ↦ p • u = 0))
  refine ⟨fun u hu hpu ↦ @filter_card_eq _ (X.filter fun u ↦ p • u = 0) (fun u ↦ u - g ∈ X) _
    (by omega) u (mem_filter.2 ⟨hu, hpu⟩),
    fun u hu hpu hpug ↦ ?_⟩
  have heq := eq_of_subset_of_card_le h₂
    (by rw [card_map, card_filter_nsmul_eq_zero_eq hP hPc]; omega)
  by_contra hug
  have hmem : u ∈ (X.filter fun u ↦ p • u ≠ 0).filter
      fun u ↦ ¬(u - g ∈ X ∧ p • (u - g) ≠ 0) := by
    simp only [mem_filter]
    exact ⟨⟨hu, hpu⟩, fun h ↦ hug h.1⟩
  rw [← heq] at hmem
  obtain ⟨q, hq, rfl⟩ := mem_map.1 hmem
  simp only [mem_filter, mem_univ, true_and] at hq
  exact hpug (by rw [addLeftEmbedding_apply, add_sub_cancel_left, hq])

/-- If `w + g ∈ X` for all `g ∈ X ∩ P` and `w ∈ P \ X`, then `P \ X` is a subgroup of `P`;
as `P` has prime order and `X ∩ P` contains a generator `m` of `P`, the set `P \ X` is `{0}`. -/
theorem mem_of_nsmul_eq_zero {p : ℕ} [hp : Fact p.Prime] {P : AddSubgroup (ZMod n)}
    (hP : ∀ x, x ∈ P ↔ p • x = 0) (hPc : Nat.card P = p) {X : Finset (ZMod n)} {m : ZMod n}
    (hmP : p • m = 0) (hmX : m ∈ X)
    (hE : ∀ g ∈ X, p • g = 0 → ∀ w, p • w = 0 → w ∉ X → w + g ∈ X)
    {q : ZMod n} (hq : p • q = 0) (hq0 : q ≠ 0) : q ∈ X := by
  by_contra hqX
  let W : Set (ZMod n) := {w | p • w = 0 ∧ w ∉ X}
  have hW : ∀ a ∈ W, ∀ b ∈ W, a + -b ∈ W := by
    rintro a ⟨ha, haX⟩ b ⟨hb, hbX⟩
    rw [← sub_eq_add_neg]
    have hab : p • (a - b) = 0 := by rw [smul_sub, ha, hb, sub_self]
    refine ⟨hab, fun habX ↦ haX ?_⟩
    simpa using hE (a - b) habX hab b hb hbX
  let W' := AddSubgroup.ofSub W ⟨q, hq, hqX⟩ hW
  have hord : addOrderOf q = p := by
    have hd := P.addOrderOf_dvd_natCard ((hP q).2 hq)
    rw [hPc] at hd
    rcases (Nat.dvd_prime hp.out).1 hd with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h) hq0
    · exact h
  have hzm : AddSubgroup.zmultiples q = P :=
    AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.2 ((hP q).2 hq))
      (by rw [Nat.card_zmultiples, hord, hPc])
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hzm ▸ (hP m).2 hmP)
  have : m ∈ W' := hk ▸ W'.zsmul_mem (show q ∈ W' from ⟨hq, hqX⟩) k
  exact this.2 hmX

/-- **The combinatorial core of Schur's theorem.** Let the action be primitive, `p` a prime
dividing `n`, `P` the subgroup of order `p` (with `1 ∉ P`), and `X` the `G₀`-orbit of a nonzero
`m ∈ P`. Then `X` consists of all nonzero elements. -/
theorem mem_of_ne_zero [IsPreprimitive G (ZMod n)] (hc : ∀ x : ZMod n, c • x = x + 1) {p : ℕ}
    [Fact p.Prime] (hpn : p ∣ n) {P : AddSubgroup (ZMod n)} (hP : ∀ x, x ∈ P ↔ p • x = 0)
    (hPc : Nat.card P = p) (h1P : p • (1 : ZMod n) ≠ 0) {X : Finset (ZMod n)}
    (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X) {m : ZMod n}
    (hXorb : ∀ x ∈ X, ∃ h ∈ stabilizer G (0 : ZMod n), h • m = x) (hmP : p • m = 0)
    (hmX : m ∈ X) (h0X : (0 : ZMod n) ∉ X) {x : ZMod n} (hx : x ≠ 0) : x ∈ X := by
  have hX' : ∀ k ∈ stabilizer G (0 : ZMod n), ∀ x ∈ (X : Set (ZMod n)),
      k • x ∈ (X : Set (ZMod n)) := hX
  have hm0 : m ≠ 0 := fun h ↦ h0X (h ▸ hmX)
  have hA : ∀ y ∈ X, (X.filter fun u ↦ u - y ∈ X).card = (X.filter fun u ↦ u - m ∈ X).card := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := hXorb y hy
    exact card_filter_sub_smul_mem hc hX hh m
  obtain ⟨z, hz, hzP⟩ : ∃ z ∈ X, p • z ≠ 0 := by
    by_contra! hall
    have hsub : AddSubgroup.closure (X : Set (ZMod n)) ≤ P :=
      (AddSubgroup.closure_le _).2 fun y hy ↦ (hP y).2 (hall y hy)
    rcases (isBlock_closure hc hX').subsingleton_or_eq_univ with hs | hu
    · exact hm0 (hs (AddSubgroup.subset_closure hmX) (zero_mem _))
    · exact h1P ((hP 1).1 (hsub (by rw [← SetLike.mem_coe, hu]; exact Set.mem_univ _)))
  have hup : (X.filter fun u ↦ u - z ∈ X).card + p ≤
      2 * (X.filter fun u ↦ p • u = 0).card + (X.filter fun u ↦ p • u ≠ 0).card := by
    obtain ⟨h₁, h₂⟩ := card_filter_sub_mem_add_card_le hc hpn hP hPc hX hz hzP
    have h₃ := card_le_card h₂
    rw [card_map, card_filter_nsmul_eq_zero_eq hP hPc] at h₃
    have h₄ := card_le_card (filter_subset (fun u ↦ u - z ∈ X) (X.filter fun u ↦ p • u = 0))
    omega
  have hlow := card_add_two_mul_card_le hc hpn hP hPc hX hmP
  have hPX : ∀ q, p • q = 0 → q ≠ 0 → q ∈ X := fun q hq hq0 ↦
    mem_of_nsmul_eq_zero hP hPc hmP hmX (fun g hg hgP w hw hwX ↦
      add_mem_of_card_filter_sub_mem_le hc hpn hP hPc hX hgP
        (by rw [hA g hg, ← hA z hz]; exact hup) hw hwX) hq hq0
  have hE (g : ZMod n) (hg : g ∈ X) (hgP : p • g ≠ 0) :=
    sub_mem_of_le_card_filter_sub_mem hc hpn hP hPc hX hg hgP (by rw [hA g hg]; omega)
  have hF (y : ZMod n) (hy : y ∈ X) (hyP : p • y ≠ 0) (q : ZMod n) (hq : p • q = 0) :=
    add_mem_of_nsmul_ne_zero hc hpn hP hPc hX hy hyP hq
  -- `V = X ∪ {0}` is closed under subtraction.
  let V : Set (ZMod n) := insert 0 (X : Set (ZMod n))
  have hVX : ∀ y ∈ V, y ≠ 0 → y ∈ X := fun y hy hy0 ↦ (Set.mem_insert_iff.1 hy).resolve_left hy0
  have hV : ∀ a ∈ V, ∀ b ∈ V, a + -b ∈ V := by
    intro a ha b hb
    rw [← sub_eq_add_neg]
    by_cases hab : p • (a - b) = 0
    · by_cases hab0 : a - b = 0
      · exact Or.inl hab0
      · exact Or.inr (hPX _ hab hab0)
    refine Or.inr ?_
    have hne : p • a ≠ p • b := fun h ↦ hab (by rw [smul_sub, h, sub_self])
    by_cases hpb : p • b = 0
    · have hpa : p • a ≠ 0 := hpb ▸ hne
      simpa [sub_eq_add_neg] using hF a (hVX a ha (by rintro rfl; simp at hpa)) hpa (-b)
        (by rw [smul_neg, hpb, neg_zero])
    have hbX := hVX b hb (by rintro rfl; simp at hpb)
    by_cases hpa : p • a = 0
    · have hmb := (hE b hbX hpb).1 m hmX hmP
      have hpmb : p • (m - b) ≠ 0 := by rw [smul_sub, hmP, zero_sub, neg_ne_zero]; exact hpb
      simpa using hF (m - b) hmb hpmb (a - m) (by rw [smul_sub, hpa, hmP, sub_self])
    · exact (hE b hbX hpb).2 a (hVX a ha (by rintro rfl; simp at hpa)) hpa hab
  have hVinv : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ y ∈ V, h • y ∈ V := by
    rintro h hh y (rfl | hy)
    · exact Or.inl (smul_zero_of_mem_stabilizer hh)
    · exact Or.inr (hX h hh y hy)
  let V' := AddSubgroup.ofSub V ⟨0, Set.mem_insert _ _⟩ hV
  have hcl : AddSubgroup.closure V ≤ V' := (AddSubgroup.closure_le _).2 subset_rfl
  rcases (isBlock_closure hc hVinv).subsingleton_or_eq_univ with hs | hu
  · exact absurd (hs (AddSubgroup.subset_closure (Set.mem_insert_of_mem _ hmX))
      (AddSubgroup.subset_closure (Set.mem_insert _ _))) hm0
  · exact hVX x (hcl (by rw [← SetLike.mem_coe, hu]; exact Set.mem_univ _)) hx

/-- **Double transitivity from the point stabilizer**: if the `G₀`-orbit of some `m` contains all
nonzero elements, then the action is doubly transitive. -/
theorem isMultiplyPretransitive_two_of_forall (hc : ∀ x : ZMod n, c • x = x + 1) {m : ZMod n}
    (hm : ∀ x, x ≠ 0 → ∃ h ∈ stabilizer G (0 : ZMod n), h • m = x) :
    IsMultiplyPretransitive G (ZMod n) 2 := by
  rw [is_two_pretransitive_iff]
  intro a b a' b' hab hab'
  obtain ⟨h₁, hh₁, e₁⟩ := hm (b - a) (sub_ne_zero.2 hab.symm)
  obtain ⟨h₂, hh₂, e₂⟩ := hm (b' - a') (sub_ne_zero.2 hab'.symm)
  have e₁' : h₁⁻¹ • (b - a) = m := by rw [inv_smul_eq_iff, e₁]
  refine ⟨c ^ a'.val * h₂ * h₁⁻¹ * (c ^ a.val)⁻¹, ?_, ?_⟩
  · simp only [mul_smul, inv_pow_val_smul_eq_sub hc, sub_self,
      smul_zero_of_mem_stabilizer (inv_mem hh₁), smul_zero_of_mem_stabilizer hh₂,
      pow_val_smul_eq_add hc, zero_add]
  · simp only [mul_smul, inv_pow_val_smul_eq_sub hc, e₁', e₂, pow_val_smul_eq_add hc,
      sub_add_cancel]

/-- **Schur's theorem** (1933): a primitive group of composite degree `n` containing an
`n`-cycle is doubly transitive. Here the group acts on `ℤ/n` and contains the translation
`x ↦ x + 1`. -/
theorem isMultiplyPretransitive_two_of_not_prime [IsPreprimitive G (ZMod n)]
    (hc : ∀ x : ZMod n, c • x = x + 1) (hn1 : 1 < n) (hn : ¬ n.Prime) :
    IsMultiplyPretransitive G (ZMod n) 2 := by
  classical
  set p := n.minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := Nat.minFac_dvd n
  obtain ⟨k, hk⟩ := hpn
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hkn : k < n := by have := hp.two_le; nlinarith
  have hpn' : p < n := by
    refine lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hn ?_
    rw [← h]
    exact hp
  have hm0 : (k : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ absurd (Nat.le_of_dvd hk0 h) (by omega)
  let P := AddSubgroup.zmultiples (k : ZMod n)
  have hP : ∀ x, x ∈ P ↔ p • x = 0 := by
    intro x
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨j, rfl⟩
      rw [smul_comm, nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_self, smul_zero]
    · intro hx
      have h1 : ((p * x.val : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id, ← nsmul_eq_mul, hx]
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 : p * k ∣ p * x.val := by rw [← hk]; exact h1
      obtain ⟨j, hj⟩ := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
      refine ⟨j, ?_⟩
      rw [natCast_zsmul, nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ← hj, ZMod.natCast_zmod_val]
  have hPc : Nat.card P = p := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by omega), hk,
      Nat.gcd_eq_right (dvd_mul_left k p), Nat.mul_div_cancel _ hk0]
  have h1P : p • (1 : ZMod n) ≠ 0 := by
    rw [nsmul_eq_mul, mul_one, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ absurd (Nat.le_of_dvd hp.pos h) (by omega)
  let X : Finset (ZMod n) :=
    univ.filter fun x ↦ ∃ h ∈ stabilizer G (0 : ZMod n), h • (k : ZMod n) = x
  have hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X := by
    intro h hh x hx
    obtain ⟨h', hh', rfl⟩ := (mem_filter.1 hx).2
    exact mem_filter.2 ⟨mem_univ _, h * h', mul_mem hh hh', mul_smul _ _ _⟩
  have hmX : (k : ZMod n) ∈ X := mem_filter.2 ⟨mem_univ _, 1, one_mem _, one_smul _ _⟩
  have h0X : (0 : ZMod n) ∉ X := by
    intro h0
    obtain ⟨h, hh, e⟩ := (mem_filter.1 h0).2
    exact hm0 (by rwa [← smul_zero_of_mem_stabilizer hh, smul_left_cancel_iff] at e)
  refine isMultiplyPretransitive_two_of_forall hc (m := (k : ZMod n)) fun x hx ↦ ?_
  have := mem_of_ne_zero hc ⟨k, hk⟩ hP hPc h1P hX (fun y hy ↦ (mem_filter.1 hy).2)
    ((hP _).1 (AddSubgroup.mem_zmultiples _)) hmX h0X hx
  exact (mem_filter.1 this).2

end Schur

end ZModAction

end POLY
