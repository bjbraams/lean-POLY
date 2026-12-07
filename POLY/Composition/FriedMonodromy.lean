/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.RingTheory.Polynomial.Dickson
public import POLY.Composition.LocalMonodromy

import POLY.Composition.CriticalValues
import TauCeti.FieldTheory.GaloisGroups.Orbits
import POLY.Composition.Dickson

/-!
# The prime-degree case of Fried's theorem

Let `L` be algebraically closed and `f ∈ L[x]` of prime degree `p`, with `char L = 0` or
`char L > p`. Suppose that in the monodromy group `G_f` every element fixing two roots fixes all
of them, which by Burnside's theorem is the case when `G_f` is not doubly transitive. The
elements of `G_f` attached to the points `t = c` (`POLY.Polynomial.exists_gal_pow_smul_eq_self_iff`)
then show that for every `c` the polynomial `f - c` is either a `p`-th power or has exactly one
simple root and all its multiple roots of the same multiplicity (Schinzel, proof of Theorem 10,
p. 57). For `p ≥ 5` the classification of such polynomials (Schinzel, Lemma 3, p. 54,
`POLY.Polynomial.exists_dickson_of_rootMultiplicity`) makes `f` a Dickson polynomial up to
linear changes; for `p = 3` a critical value with a double root gives an element of `G_f` that
fixes one root and swaps the other two, so `G_f` is doubly transitive; for `p = 2` the group is
doubly transitive outright.

## Main results

* `POLY.Polynomial.isMultiplyPretransitive_or_exists_dickson`: in prime degree, the monodromy
  group is doubly transitive or `f` is a linear transform of `Dₚ(x, a)`, with `a = 0` when
  `p = 3`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.5, Lemma 3, p. 54, and the proof of Theorem 10, pp. 56–57.
-/

public section

open Polynomial MulAction

namespace POLY

section GroupTheory

variable {G α : Type*} [Group G] [MulAction G α]

/-- A transitive action is doubly transitive when the stabilizer of one point `a` is transitive
on the other points. -/
theorem isMultiplyPretransitive_two_of_stabilizer [IsPretransitive G α] (a : α)
    (h : ∀ b c : α, b ≠ a → c ≠ a → ∃ g : G, g • a = a ∧ g • b = c) :
    IsMultiplyPretransitive G α 2 := by
  rw [is_two_pretransitive_iff]
  intro a₁ b₁ a₂ b₂ hab₁ hab₂
  obtain ⟨h₁, hh₁⟩ := exists_smul_eq G a₁ a
  obtain ⟨h₂, hh₂⟩ := exists_smul_eq G a₂ a
  have hb₁ : h₁ • b₁ ≠ a := fun hb ↦ hab₁ (smul_left_cancel h₁ (hh₁.trans hb.symm))
  have hb₂ : h₂ • b₂ ≠ a := fun hb ↦ hab₂ (smul_left_cancel h₂ (hh₂.trans hb.symm))
  obtain ⟨k, hka, hkb⟩ := h _ _ hb₁ hb₂
  refine ⟨h₂⁻¹ * k * h₁, ?_, ?_⟩
  · rw [mul_smul, mul_smul, hh₁, hka, ← hh₂, inv_smul_smul]
  · rw [mul_smul, mul_smul, hkb, inv_smul_smul]

variable [Finite α]

/-- A transitive action on two points is doubly transitive. -/
theorem isMultiplyPretransitive_two_of_card_eq_two [IsPretransitive G α] (hα : Nat.card α = 2) :
    IsMultiplyPretransitive G α 2 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨a⟩ : Nonempty α := Nat.card_pos_iff.1 (by omega) |>.1
  refine isMultiplyPretransitive_two_of_stabilizer a fun b c hb hc ↦ ⟨1, one_smul G a, ?_⟩
  rw [one_smul]
  by_contra hbc
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hb, Ne.symm hc]),
      Finset.card_pair hbc]
  have := Finset.card_le_univ ({a, b, c} : Finset α)
  rw [h3, Fintype.card_eq_nat_card, hα] at this
  omega

/-- A transitive action on three points containing an element that fixes one point and moves
another is doubly transitive. -/
theorem isMultiplyPretransitive_two_of_card_eq_three [IsPretransitive G α]
    (hα : Nat.card α = 3) {g : G} {a b : α} (ha : g • a = a) (hb : g • b ≠ b) :
    IsMultiplyPretransitive G α 2 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hab : b ≠ a := fun h ↦ hb (h ▸ ha)
  have hgb : g • b ≠ a := fun h ↦ hab (smul_left_cancel g (h.trans ha.symm))
  -- every point other than `a` is `b` or `g • b`
  have hcases : ∀ x : α, x ≠ a → x = b ∨ x = g • b := by
    intro x hx
    by_contra! hne
    have h4 : ({a, b, g • b, x} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hab, Ne.symm hgb, Ne.symm hx]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hb, Ne.symm hne.1]),
        Finset.card_pair (Ne.symm hne.2)]
    have := Finset.card_le_univ ({a, b, g • b, x} : Finset α)
    rw [h4, Fintype.card_eq_nat_card, hα] at this
    omega
  -- `g` swaps `b` and `g • b`
  have hgg : g • g • b = b := by
    rcases hcases (g • g • b) (fun h ↦ hgb (smul_left_cancel g (h.trans ha.symm))) with h | h
    · exact h
    · exact absurd (smul_left_cancel g h) hb
  refine isMultiplyPretransitive_two_of_stabilizer a fun x y hx hy ↦ ?_
  rcases hcases x hx with rfl | rfl <;> rcases hcases y hy with rfl | rfl
  exacts [⟨1, one_smul G a, one_smul G _⟩, ⟨g, ha, rfl⟩, ⟨g, ha, hgg⟩,
    ⟨1, one_smul G a, one_smul G _⟩]

end GroupTheory

namespace Polynomial

variable {L : Type*} [Field L]

/-- A polynomial with a root of multiplicity equal to its degree is a constant multiple of a
power of a linear polynomial. -/
theorem exists_eq_C_mul_X_sub_C_pow {F : L[X]} (hF : F ≠ 0) {ξ : L}
    (h : F.rootMultiplicity ξ = F.natDegree) :
    ∃ α : L, α ≠ 0 ∧ F = C α * (X - C ξ) ^ F.natDegree := by
  obtain ⟨g, hg, -⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF ξ
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hF hg
  have hdeg := congrArg natDegree hg
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hg0, natDegree_pow, natDegree_X_sub_C,
    mul_one, h] at hdeg
  have hg' := eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)
  refine ⟨g.coeff 0, fun h0 ↦ hg0 (by rw [hg', h0, map_zero]), ?_⟩
  rw [h] at hg
  nth_rw 1 [hg]
  rw [mul_comm, ← hg']

section LocalElement

/-! In this section `g` acts on a set `α` with a map `π : α → L` onto the roots of `F`, such that
`g ^ k` fixes `y` exactly when `k` is divisible by the multiplicity of `π y`, as provided by
`POLY.Polynomial.exists_gal_pow_smul_eq_self_iff`; and in the ambient group an element fixing two
points fixes all. -/

variable {G α : Type*} [Group G] [MulAction G α] {F : L[X]} {g : G} {π : α → L}

/-- If `F` has two distinct simple roots, then all its roots are simple. -/
theorem rootMultiplicity_eq_one_of_two_simple (hF : F ≠ 0)
    (hfix : ∀ g : G, ∀ a b : α, a ≠ b → g • a = a → g • b = b → ∀ x : α, g • x = x)
    (hπs : ∀ ξ, F.IsRoot ξ → ∃ y, π y = ξ)
    (hπp : ∀ y (k : ℕ), g ^ k • y = y ↔ F.rootMultiplicity (π y) ∣ k)
    {ξ₁ ξ₂ : L} (hne : ξ₁ ≠ ξ₂) (h₁ : F.rootMultiplicity ξ₁ = 1) (h₂ : F.rootMultiplicity ξ₂ = 1)
    {ξ : L} (hξ : F.IsRoot ξ) : F.rootMultiplicity ξ = 1 := by
  obtain ⟨y₁, rfl⟩ := hπs ξ₁ ((rootMultiplicity_pos hF).1 (by omega))
  obtain ⟨y₂, rfl⟩ := hπs ξ₂ ((rootMultiplicity_pos hF).1 (by omega))
  obtain ⟨y, rfl⟩ := hπs ξ hξ
  have hfix₁ : g • y₁ = y₁ := by simpa using (hπp y₁ 1).2 (by rw [h₁])
  have hfix₂ : g • y₂ = y₂ := by simpa using (hπp y₂ 1).2 (by rw [h₂])
  have hall := hfix g y₁ y₂ (fun h ↦ hne (congrArg π h)) hfix₁ hfix₂
  exact Nat.dvd_one.1 ((hπp y 1).1 (by rw [pow_one]; exact hall y))

/-- The multiplicity of every root of `F` divides the multiplicity of a multiple root. -/
theorem rootMultiplicity_dvd_of_one_lt
    (hfix : ∀ g : G, ∀ a b : α, a ≠ b → g • a = a → g • b = b → ∀ x : α, g • x = x)
    (hπs : ∀ ξ, F.IsRoot ξ → ∃ y, π y = ξ)
    (hπp : ∀ y (k : ℕ), g ^ k • y = y ↔ F.rootMultiplicity (π y) ∣ k)
    {ξ₁ : L} (h₁ : 1 < F.rootMultiplicity ξ₁) {ξ : L} (hξ : F.IsRoot ξ) :
    F.rootMultiplicity ξ ∣ F.rootMultiplicity ξ₁ := by
  have hF : F ≠ 0 := fun h ↦ by rw [h, rootMultiplicity_zero] at h₁; omega
  obtain ⟨y₁, rfl⟩ := hπs ξ₁ ((rootMultiplicity_pos hF).1 (by omega))
  obtain ⟨y, rfl⟩ := hπs ξ hξ
  set e := F.rootMultiplicity (π y₁)
  have hmove : g • y₁ ≠ y₁ := fun h ↦ by
    have := (hπp y₁ 1).1 (by rw [pow_one]; exact h)
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  have hfix₁ : g ^ e • y₁ = y₁ := (hπp y₁ e).2 dvd_rfl
  have hfix₂ : g ^ e • g • y₁ = g • y₁ := by
    rw [smul_smul, ← pow_succ, pow_succ', mul_smul, hfix₁]
  exact (hπp y e).1 (hfix _ _ _ (Ne.symm hmove) hfix₁ hfix₂ y)

/-- **The shape of a critical fibre** (Schinzel, proof of Theorem 10, p. 57). If `F` has prime
degree, is not a constant multiple of a power of a linear polynomial, and has a multiple root,
then it has exactly one simple root and all its multiple roots have the same multiplicity. -/
theorem existsUnique_and_eq_of_one_lt [IsAlgClosed L] (hF : F ≠ 0) (hp : F.natDegree.Prime)
    (hpow : ∀ ξ, F.rootMultiplicity ξ ≠ F.natDegree)
    (hfix : ∀ g : G, ∀ a b : α, a ≠ b → g • a = a → g • b = b → ∀ x : α, g • x = x)
    (hπs : ∀ ξ, F.IsRoot ξ → ∃ y, π y = ξ)
    (hπp : ∀ y (k : ℕ), g ^ k • y = y ↔ F.rootMultiplicity (π y) ∣ k)
    {ξ₀ : L} (hξ₀ : 1 < F.rootMultiplicity ξ₀) :
    (∃! ξ, F.rootMultiplicity ξ = 1) ∧
      ∀ ξ₁ ξ₂, 1 < F.rootMultiplicity ξ₁ → 1 < F.rootMultiplicity ξ₂ →
        F.rootMultiplicity ξ₁ = F.rootMultiplicity ξ₂ := by
  classical
  have hroot : ∀ ξ, 0 < F.rootMultiplicity ξ → F.IsRoot ξ :=
    fun ξ h ↦ (rootMultiplicity_pos hF).1 h
  have hdvd := fun {ξ₁} h₁ {ξ} hξ ↦
    rootMultiplicity_dvd_of_one_lt (g := g) hfix hπs hπp (ξ₁ := ξ₁) h₁ (ξ := ξ) hξ
  have heq : ∀ ξ₁ ξ₂, 1 < F.rootMultiplicity ξ₁ → 1 < F.rootMultiplicity ξ₂ →
      F.rootMultiplicity ξ₁ = F.rootMultiplicity ξ₂ := fun ξ₁ ξ₂ h₁ h₂ ↦
    Nat.dvd_antisymm (hdvd h₂ (hroot ξ₁ (by omega))) (hdvd h₁ (hroot ξ₂ (by omega)))
  refine ⟨?_, heq⟩
  obtain ⟨η, hη⟩ : ∃ η, F.rootMultiplicity η = 1 := by
    by_contra! hno
    -- all roots then have the multiplicity of `ξ₀`, which divides the prime degree
    have hall : ∀ ξ ∈ F.roots.toFinset, F.rootMultiplicity ξ = F.rootMultiplicity ξ₀ :=
      fun ξ hξ ↦ by
        have := (rootMultiplicity_pos hF).2 ((mem_roots hF).1 (Multiset.mem_toFinset.1 hξ))
        exact heq ξ ξ₀ (by have := hno ξ; omega) hξ₀
    have hsum := sum_rootMultiplicity_eq_natDegree F
    rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul] at hsum
    rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ hsum) with h1 | h1
    · omega
    · exact hpow ξ₀ h1
  refine ⟨η, hη, fun η' hη' ↦ by_contra fun hne ↦ ?_⟩
  have := rootMultiplicity_eq_one_of_two_simple hF hfix hπs hπp hne hη' hη (hroot ξ₀ (by omega))
  omega

end LocalElement

/-- **Fried's theorem in prime degree.** Let `f` over an algebraically closed field have prime
degree `p`, with `char L = 0` or `char L > p`, and suppose that in the monodromy group every
element fixing two roots fixes all roots. Then the monodromy group is doubly transitive, or `p`
is odd and `f = α Dₚ(x + b, a) + c` with `α ≠ 0`, where `a = 0` when `p = 3`. -/
theorem isMultiplyPretransitive_or_exists_dickson [IsAlgClosed L] {f : L[X]}
    (hp : f.natDegree.Prime) (hchar : ringChar L = 0 ∨ f.natDegree < ringChar L)
    (hsep : (monodromyPoly f).Separable)
    (hfix : ∀ g : (monodromyPoly f).Gal, ∀ a b : (monodromyPoly f).rootSet
      (monodromyPoly f).SplittingField, a ≠ b → g • a = a → g • b = b →
        ∀ x : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField, g • x = x) :
    IsMultiplyPretransitive (monodromyPoly f).Gal
        ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) 2 ∨
      (Odd f.natDegree ∧ ∃ α a b c : L, α ≠ 0 ∧ (f.natDegree = 3 → a = 0) ∧
        f = C α * (dickson 1 a f.natDegree).comp (X + C b) + C c) := by
  classical
  set n := f.natDegree
  have hn2 := hp.two_le
  have hirr := irreducible_monodromyPoly (f := f) (by omega)
  have : IsPretransitive (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) :=
    _root_.Polynomial.Gal.galActionAux_isPretransitive hirr
  have hcard : Nat.card ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) = n := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep (SplittingField.splits _),
      natDegree_monodromyPoly]
  rcases eq_or_ne n 2 with h2 | h2
  · exact Or.inl (isMultiplyPretransitive_two_of_card_eq_two (hcard.trans h2))
  have hodd : Odd n := hp.odd_of_ne_two h2
  have hfact := factorial_ne_zero_of_ringChar (n := n) hchar
  have hloc := fun c ↦ exists_gal_pow_smul_eq_self_iff (f := f) (by omega) hfact c
  have hF0 : ∀ c : L, f - C c ≠ 0 := fun c h ↦ by
    have := natDegree_sub_C (p := f) (a := c)
    rw [h, natDegree_zero] at this
    omega
  -- the case of an `n`-th power
  by_cases hpow : ∃ c ξ, (f - C c).rootMultiplicity ξ = n
  · obtain ⟨c, ξ, hξ⟩ := hpow
    obtain ⟨α, hα, hfα⟩ := exists_eq_C_mul_X_sub_C_pow (hF0 c) (hξ.trans natDegree_sub_C.symm)
    refine Or.inr ⟨hodd, α, 0, -ξ, c, hα, fun _ ↦ rfl, ?_⟩
    have hfα' : f - C c = C α * (X - C ξ) ^ n := by rw [hfα, natDegree_sub_C]
    rw [dickson_one_zero (by omega), pow_comp, X_comp, C_neg, ← sub_eq_add_neg]
    exact eq_add_of_sub_eq hfα'
  push Not at hpow
  -- the shape of each `f - c`
  have hshape : ∀ c : L, (∃ ξ, 1 < (f - C c).rootMultiplicity ξ) →
      (∃! ξ, (f - C c).rootMultiplicity ξ = 1) ∧
        ∀ ξ₁ ξ₂, 1 < (f - C c).rootMultiplicity ξ₁ → 1 < (f - C c).rootMultiplicity ξ₂ →
          (f - C c).rootMultiplicity ξ₁ = (f - C c).rootMultiplicity ξ₂ := fun c ⟨ξ₀, hξ₀⟩ ↦ by
    obtain ⟨g, π, -, hπs, hπp⟩ := hloc c
    exact existsUnique_and_eq_of_one_lt (hF0 c) (by rwa [natDegree_sub_C])
      (fun ξ ↦ by rw [natDegree_sub_C]; exact hpow c ξ) hfix hπs hπp hξ₀
  rcases eq_or_ne n 3 with h3 | h3
  · -- `p = 3`: an element fixing a simple root and moving a double root
    have hd' := natDegree_derivative_of_ringChar (by omega) hchar
    have hdeg : (derivative f).degree ≠ 0 := by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega)), hd']
      exact_mod_cast (by omega : n - 1 ≠ 0)
    obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root (derivative f) hdeg
    have hmult : 1 < (f - C (f.eval ξ)).rootMultiplicity ξ :=
      (one_lt_rootMultiplicity_iff_isRoot (hF0 _)).2 ⟨by rw [IsRoot, eval_sub, eval_C, sub_self],
        by rw [derivative_sub, derivative_C, sub_zero]; exact hξ⟩
    obtain ⟨⟨η, hη, -⟩, -⟩ := hshape _ ⟨ξ, hmult⟩
    obtain ⟨g, π, -, hπs, hπp⟩ := hloc (f.eval ξ)
    obtain ⟨yη, hyη⟩ := hπs η ((rootMultiplicity_pos (hF0 _)).1 (by omega))
    obtain ⟨yξ, hyξ⟩ := hπs ξ ((rootMultiplicity_pos (hF0 _)).1 (by omega))
    have h1 : g • yη = yη := by simpa using (hπp yη 1).2 (by rw [hyη, hη])
    have h2 : g • yξ ≠ yξ := fun h ↦ by
      have := (hπp yξ 1).1 (by rw [pow_one]; exact h)
      rw [hyξ] at this
      exact absurd (Nat.le_of_dvd one_pos this) (by omega)
    exact Or.inl (isMultiplyPretransitive_two_of_card_eq_three (hcard.trans h3) h1 h2)
  · obtain ⟨-, α, a, b, c, hα, hf⟩ := exists_dickson_of_rootMultiplicity (by
      have := hp.two_le; omega) hchar hshape
    exact Or.inr ⟨hodd, α, a, b, c, hα, fun h ↦ absurd h h3, hf⟩

end Polynomial

end POLY
