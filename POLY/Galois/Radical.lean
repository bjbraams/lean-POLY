/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import TauCeti.FieldTheory.GaloisGroups.Degree

/-!
# Radical extensions and Galois's theorem on solvability by radicals

An intermediate field `K` of an extension `Ω/F` is **radical** if there is a tower
`F = F₀ ⊆ F₁ ⊆ ⋯ ⊆ Fᵣ = K` with `Fᵢ = Fᵢ₋₁(βᵢ)` and `βᵢ^{nᵢ} ∈ Fᵢ₋₁` for integers `nᵢ ≥ 1`.
A nonzero polynomial `f ∈ F[x]` is **solvable by radicals** over `F` if a splitting field of `f`
is contained in a radical extension of `F`; equivalently, all roots of `f` in an algebraic
closure of `F` lie in a radical intermediate field.

**Galois's theorem**: in characteristic `0`, `f` is solvable by radicals exactly when its Galois
group is solvable. Mathlib proves one direction in the closure formulation: the field
`solvableByRad F Ω` is the smallest intermediate field closed under `n`-th roots, and an
irreducible polynomial with a root in it has a solvable Galois group
(`isSolvable_gal_of_irreducible`). This file defines radical towers, compares them with
`solvableByRad`, and states Galois's theorem in both directions, with its consequence that every
polynomial of degree at most `4` is solvable by radicals in characteristic `0`.

## Main definitions

* `POLY.IsRadicalTower K`: `K` is the top of a radical tower over `F`.
* `POLY.Polynomial.SolvableByRadicals f`: `f ≠ 0` and its roots in `AlgebraicClosure F` lie in a
  radical intermediate field.

## Main results

* `POLY.mem_solvableByRad_iff`: `x ∈ solvableByRad F Ω` iff `x` lies in a radical tower.
* `POLY.Polynomial.solvableByRadicals_iff_isSolvable`: Galois's theorem in characteristic `0`.
* `POLY.Polynomial.solvableByRadicals_of_natDegree_le_four`: degree at most `4`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), Theorem 15.8, p. 176, and Theorem
  18.21, p. 214.
* J.-P. Escofier, *Galois Theory*, Springer GTM 204 (2001), §12.1.2, p. 208, §12.2, p. 209, and
  §12.4, p. 210.
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorems 5.3.2 and 5.3.3, p. 201.
* S. Roman, *Field Theory*, 2nd ed., Springer GTM 158 (2006), Theorem 13.5.1, p. 276.
-/

public section

open Polynomial IntermediateField

namespace POLY

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- An intermediate field `K` of `Ω/F` is the top of a **radical tower**: there are
`β₀, …, β_{r-1} ∈ Ω` and integers `nᵢ ≥ 1` with `βᵢ^{nᵢ} ∈ F(β₀, …, βᵢ₋₁)` and
`K = F(β₀, …, β_{r-1})`. -/
def IsRadicalTower (K : IntermediateField F Ω) : Prop :=
  ∃ (r : ℕ) (β : Fin r → Ω) (m : Fin r → ℕ),
    (∀ i, m i ≠ 0 ∧ β i ^ m i ∈ adjoin F (β '' {j | j < i})) ∧ K = adjoin F (Set.range β)

/-- The defining property of a radical tower. -/
theorem isRadicalTower_iff {K : IntermediateField F Ω} :
    IsRadicalTower K ↔ ∃ (r : ℕ) (β : Fin r → Ω) (m : Fin r → ℕ),
      (∀ i, m i ≠ 0 ∧ β i ^ m i ∈ adjoin F (β '' {j | j < i})) ∧
        K = adjoin F (Set.range β) :=
  Iff.rfl

/-- The base field is the top of the empty radical tower. -/
theorem isRadicalTower_bot : IsRadicalTower (⊥ : IntermediateField F Ω) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- **Radical towers and `solvableByRad`.** An element of `Ω` lies in Mathlib's closure
`solvableByRad F Ω` exactly when it lies in the top of some radical tower over `F`. No
hypothesis on the characteristic is needed. -/
theorem mem_solvableByRad_iff {x : Ω} :
    x ∈ solvableByRad F Ω ↔ ∃ K : IntermediateField F Ω, IsRadicalTower K ∧ x ∈ K := by
  sorry

namespace Polynomial

/-- A polynomial `f ∈ F[x]` is **solvable by radicals** over `F` if `f ≠ 0` and all roots of `f`
in the algebraic closure of `F` lie in the top of a radical tower, that is, a splitting field
of `f` is contained in a radical extension of `F`. -/
def SolvableByRadicals (f : F[X]) : Prop :=
  f ≠ 0 ∧ ∃ K : IntermediateField F (AlgebraicClosure F),
    IsRadicalTower K ∧ f.rootSet (AlgebraicClosure F) ⊆ K

/-- The defining property of solvability by radicals. -/
theorem solvableByRadicals_iff {f : F[X]} :
    SolvableByRadicals f ↔ f ≠ 0 ∧ ∃ K : IntermediateField F (AlgebraicClosure F),
      IsRadicalTower K ∧ f.rootSet (AlgebraicClosure F) ⊆ K :=
  Iff.rfl

/-- **Galois's theorem on solvability by radicals.** In characteristic `0`, a nonzero polynomial
is solvable by radicals exactly when its Galois group is solvable (Stewart, Theorems 15.8,
p. 176, and 18.21, p. 214; Escofier, §12.4, p. 210; Prasolov, Theorems 5.3.2 and 5.3.3,
p. 201). -/
theorem solvableByRadicals_iff_isSolvable [CharZero F] {f : F[X]} (hf : f ≠ 0) :
    SolvableByRadicals f ↔ Group.IsSolvable f.Gal := by
  sorry

/-- **Polynomials of degree at most four are solvable by radicals** in characteristic `0`, since
the symmetric groups `Sₙ` with `n ≤ 4` are solvable (Stewart, Theorem 18.21, p. 214). The
solvability of the Galois group is TauCeti's `Polynomial.isSolvable_gal_of_natDegree_le_four`. -/
theorem solvableByRadicals_of_natDegree_le_four [CharZero F] {f : F[X]} (hf : f ≠ 0)
    (hdeg : f.natDegree ≤ 4) : SolvableByRadicals f :=
  (solvableByRadicals_iff_isSolvable hf).mpr
    (_root_.Polynomial.isSolvable_gal_of_natDegree_le_four hdeg)

end Polynomial

end POLY
