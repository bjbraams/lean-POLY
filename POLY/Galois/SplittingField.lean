/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.SplittingField.IsSplittingField

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Splitting fields: extension of isomorphisms and the degree bound

Mathlib constructs a splitting field of every polynomial over a field, embeds a splitting field
into every extension over which the polynomial splits (`Polynomial.IsSplittingField.lift`), and
identifies any two splitting fields over the base field (`Polynomial.IsSplittingField.algEquiv`).
This file states the two remaining claims of the classical theorem on splitting fields:

* an isomorphism `σ : K ≃ K'` of fields extends to an isomorphism `L ≃ L'` between a splitting
  field `L` of `f` over `K` and a splitting field `L'` of `σ(f)` over `K'`;
* the degree `[L : K]` of a splitting field of `f` divides `(deg f)!`, without any separability
  hypothesis.

For separable `f` the degree bound follows from TauCeti's
`Polynomial.natCard_gal_dvd_factorial_natDegree`; in general it is proved by induction on the
degree, adjoining one root at a time: for an irreducible `f` of degree `n`, `[K(α) : K] = n` and
`[L : K(α)] ∣ (n - 1)!`; for `f = gh` with `g`, `h` nonconstant, `[L : K] ∣ (deg g)! (deg h)!`.
The extension of `σ` makes `L'` a `K`-algebra through `σ`, so that `L'` and `L` are splitting
fields of `f` over `K`, identified by Mathlib's `Polynomial.IsSplittingField.algEquiv`.

## Main results

* `POLY.Polynomial.IsSplittingField.exists_ringEquiv_extend`: extension of `σ`.
* `POLY.Polynomial.IsSplittingField.of_map_eq_mul`: splitting fields in a tower.
* `POLY.Polynomial.IsSplittingField.finrank_dvd_factorial_natDegree`: `[L : K] ∣ (deg f)!`.

## References

* S. Lang, *Algebra*, revised 3rd ed., Springer GTM 211 (2002), Chapter V, Theorem 3.1, p. 236,
  and Exercise V.8, p. 253.
* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), Lemma 9.5 and Theorem 9.6,
  pp. 130–131, Definition 17.6 and Theorem 17.8, p. 196.
* S. Roman, *Field Theory*, 2nd ed., Springer GTM 158 (2006), Theorem 2.9.1, p. 63.
-/

public section

open Polynomial IntermediateField

namespace POLY

namespace Polynomial

namespace IsSplittingField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Extension of isomorphisms to splitting fields.** Let `σ : K ≃ K'` be an isomorphism of
fields, `L` a splitting field of `f` over `K` and `L'` a splitting field of `σ(f)` over `K'`.
Then `σ` extends to an isomorphism `τ : L ≃ L'`, that is, `τ` agrees with `σ` on `K`
(Lang, Chapter V, Theorem 3.1, p. 236; Stewart, Theorem 9.6, p. 131, and p. 196). -/
theorem exists_ringEquiv_extend {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (σ : K ≃+* K') (f : K[X]) [IsSplittingField K L f]
    [IsSplittingField K' L' (f.map (σ : K →+* K'))] :
    ∃ τ : L ≃+* L', ∀ x : K, τ (algebraMap K L x) = algebraMap K' L' (σ x) := by
  let : Algebra K L' := ((algebraMap K' L').comp (σ : K →+* K')).toAlgebra
  have hmap : f.map (algebraMap K L') = (f.map (σ : K →+* K')).map (algebraMap K' L') := by
    rw [Polynomial.map_map]; rfl
  have hrange : Set.range (algebraMap K L') = Set.range (algebraMap K' L') := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨σ x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨σ.symm x, by simp [RingHom.algebraMap_toAlgebra]⟩
  have : IsSplittingField K L' f := by
    refine ⟨hmap ▸ IsSplittingField.splits L' _, ?_⟩
    have hroot : f.rootSet L' = (f.map (σ : K →+* K')).rootSet L' := by
      rw [rootSet, rootSet, aroots, aroots, hmap]
    apply Subalgebra.toSubring_injective
    rw [Algebra.adjoin_eq_ring_closure, hroot, hrange, ← Algebra.adjoin_eq_ring_closure,
      IsSplittingField.adjoin_rootSet, Algebra.top_toSubring, Algebra.top_toSubring]
  refine ⟨((IsSplittingField.algEquiv L f).trans (IsSplittingField.algEquiv L' f).symm).toRingEquiv,
    fun x ↦ ?_⟩
  simp only [AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
  rfl

/-- **Splitting fields in a tower.** Let `L` be a splitting field of `f ≠ 0` over `K` and `E` an
intermediate field over which `f = r q`, where all roots of `r` in `L` lie in `E`. Then `L` is a
splitting field of `q` over `E`. -/
theorem of_map_eq_mul {f : K[X]} (hf : f ≠ 0) [IsSplittingField K L f]
    {E : IntermediateField K L} {r q : E[X]} (hfac : f.map (algebraMap K E) = r * q)
    (hr : ∀ x ∈ r.rootSet L, x ∈ E) : IsSplittingField E L q := by
  have hmap : f.map (algebraMap K L) = (r * q).map (algebraMap E L) := by
    rw [← hfac, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hr0 : r ≠ 0 := by rintro rfl; simp_all
  have hq0 : q ≠ 0 := by rintro rfl; simp_all
  refine ⟨(IsSplittingField.splits L f).of_dvd (map_ne_zero hf) ?_, ?_⟩
  · rw [hmap, Polynomial.map_mul]
    exact dvd_mul_left _ _
  · apply Subalgebra.restrictScalars_injective K
    rw [Subalgebra.restrictScalars_top, eq_top_iff, ← IsSplittingField.adjoin_rootSet L f,
      Algebra.adjoin_le_iff]
    intro x hx
    rw [mem_rootSet] at hx
    have hx' : aeval x r * aeval x q = 0 := by
      rw [← map_mul, ← hfac, aeval_map_algebraMap]
      exact hx.2
    rcases mul_eq_zero.1 hx' with h | h
    · have hxE := hr x ((mem_rootSet).2 ⟨hr0, h⟩)
      exact Subalgebra.algebraMap_mem (Algebra.adjoin E _) (⟨x, hxE⟩ : E)
    · exact Algebra.subset_adjoin ((mem_rootSet).2 ⟨hq0, h⟩)

/-- The inductive step of `finrank_dvd_factorial_natDegree` for a polynomial `f` with an
irreducible factor `g` of the same degree: adjoin a root `α` of `g`, so that
`[K(α) : K] = deg f` and `L` is a splitting field over `K(α)` of `f / (x - α)`. -/
private theorem finrank_dvd_factorial_of_irreducible {f g : K[X]} (hf : f ≠ 0)
    [IsSplittingField K L f]
    (hg : Irreducible g) (hgf : g ∣ f) (hdeg : g.natDegree = f.natDegree)
    (ih : ∀ (E : IntermediateField K L) (q : E[X]), q.natDegree = f.natDegree - 1 →
      IsSplittingField E L q → Module.finrank E L ∣ (f.natDegree - 1).factorial) :
    Module.finrank K L ∣ f.natDegree.factorial := by
  have hspl : (g.map (algebraMap K L)).Splits :=
    (IsSplittingField.splits L f).of_dvd (map_ne_zero hf) (Polynomial.map_dvd _ hgf)
  obtain ⟨α, hα⟩ := hspl.exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree hg.ne_zero]
    exact_mod_cast (Irreducible.natDegree_pos hg).ne')
  have hαg : aeval α g = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hint : IsIntegral K α := IsAlgebraic.isIntegral ⟨g, hg.ne_zero, hαg⟩
  have hdegE : Module.finrank K K⟮α⟯ = f.natDegree := by
    rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible hg hαg,
      natDegree_mul_leadingCoeff_inv _ hg.ne_zero, hdeg]
  set α' : K⟮α⟯ := ⟨α, mem_adjoin_simple_self K α⟩
  have hroot : (f.map (algebraMap K K⟮α⟯)).IsRoot α' := by
    obtain ⟨h, rfl⟩ := hgf
    apply (algebraMap K⟮α⟯ L).injective
    rw [eval_map_algebraMap, ← aeval_algebraMap_apply, map_zero, map_mul]
    exact mul_eq_zero_of_left hαg _
  have hfac := (mul_divByMonic_eq_iff_isRoot).2 hroot
  have hq := ih K⟮α⟯ (f.map (algebraMap K K⟮α⟯) /ₘ (X - C α')) (by
    rw [natDegree_divByMonic _ (monic_X_sub_C α'), natDegree_map, natDegree_X_sub_C]) (
    of_map_eq_mul hf hfac.symm (fun x hx ↦ by
      rw [mem_rootSet, map_sub, aeval_X, aeval_C, sub_eq_zero] at hx
      rw [hx.2]
      exact α'.2))
  rw [← Module.finrank_mul_finrank K K⟮α⟯ L, hdegE]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (hdeg ▸ (Irreducible.natDegree_pos hg).ne')
  rw [hm, Nat.add_sub_cancel] at hq
  rw [hm, Nat.factorial_succ]
  exact Nat.mul_dvd_mul_left _ hq

/-- The inductive step of `finrank_dvd_factorial_natDegree` for a product `gh`: the splitting
field `E` of `g` inside `L` satisfies `[E : K] ∣ (deg g)!`, and `L` is a splitting field of `h`
over `E`, so `[L : E] ∣ (deg h)!`. -/
private theorem finrank_dvd_factorial_mul {g h : K[X]} (hgh : g * h ≠ 0)
    [IsSplittingField K L (g * h)]
    (ihg : ∀ (E : IntermediateField K L), IsSplittingField K E g →
      Module.finrank K E ∣ g.natDegree.factorial)
    (ihh : ∀ (E : IntermediateField K L), IsSplittingField E L (h.map (algebraMap K E)) →
      Module.finrank E L ∣ h.natDegree.factorial) :
    Module.finrank K L ∣ (g * h).natDegree.factorial := by
  have hspl : (g.map (algebraMap K L)).Splits :=
    (IsSplittingField.splits L (g * h)).of_dvd (map_ne_zero hgh)
      (Polynomial.map_dvd _ (dvd_mul_right g h))
  set E := adjoin K (g.rootSet L)
  have hE := ihg E (adjoin_rootSet_isSplittingField hspl)
  have hL := ihh E (of_map_eq_mul hgh (Polynomial.map_mul _) fun x hx ↦ by
    rw [mem_rootSet, aeval_map_algebraMap] at hx
    exact subset_adjoin K _ ((mem_rootSet).2 ⟨fun h0 ↦ hx.1 (by rw [h0, Polynomial.map_zero]),
      hx.2⟩))
  rw [← Module.finrank_mul_finrank K E L, natDegree_mul (left_ne_zero_of_mul hgh)
    (right_ne_zero_of_mul hgh)]
  refine (Nat.mul_dvd_mul hE hL).trans ?_
  simpa using Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right g.natDegree h.natDegree)

universe v in
/-- `finrank_dvd_factorial_natDegree` when `K` and `L` lie in the same universe, by strong
induction on the degree. -/
private theorem finrank_dvd_factorial_aux (n : ℕ) : ∀ (K L : Type v) [Field K] [Field L]
    [Algebra K L] (f : K[X]), f.natDegree = n → IsSplittingField K L f →
      Module.finrank K L ∣ n.factorial := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K L _ _ _ f hn _
  obtain rfl | hpos := n.eq_zero_or_pos
  · have hs : f.Splits := by rw [eq_C_of_natDegree_eq_zero hn]; simp
    rw [Subalgebra.bot_eq_top_iff_finrank_eq_one.1 ((IsSplittingField.splits_iff L f).1 hs).symm]
    exact one_dvd _
  have hf0 : f ≠ 0 := by rintro rfl; simp at hn; omega
  obtain ⟨g, hg, h, rfl⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos f (hn ▸ hpos)) hf0
  have hdeg := natDegree_mul (left_ne_zero_of_mul hf0) (right_ne_zero_of_mul hf0)
  by_cases hh : h.natDegree = 0
  · subst hn
    refine finrank_dvd_factorial_of_irreducible hf0 hg (dvd_mul_right g h) (by omega)
      fun E q hq _ ↦ ?_
    exact ih _ (by omega) E L q hq ‹_›
  · subst hn
    refine finrank_dvd_factorial_mul hf0 (fun E _ ↦ ih _ ?_ K E g rfl ‹_›) (fun E _ ↦ ih _ ?_ E L _
      (natDegree_map _) ‹_›)
    · omega
    · have := hg.natDegree_pos
      omega

/-- **The degree of a splitting field divides `n!`.** If `L` is a splitting field of a
polynomial `f` of degree `n` over `K`, then `[L : K]` divides `n!`; no separability is assumed
(Lang, Exercise V.8, p. 253). For constant `f` the splitting field is `K` and both sides are
`1`. -/
theorem finrank_dvd_factorial_natDegree (f : K[X]) [IsSplittingField K L f] :
    Module.finrank K L ∣ f.natDegree.factorial := by
  have := finrank_dvd_factorial_aux f.natDegree (⊥ : IntermediateField K L) L
    (f.map (algebraMap K (⊥ : IntermediateField K L))) (natDegree_map _) inferInstance
  rwa [IntermediateField.finrank_bot'] at this

end IsSplittingField

end Polynomial

end POLY
