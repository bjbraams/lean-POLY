/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Semialgebraic.UniformQE
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

/-!
# Quantifier elimination over every real closed field

TauCeti proves that projection closure of semialgebraic sets
(`TauCeti.HasSemialgebraicProjections R`) is equivalent to the statement that every set definable
with parameters in the language of ordered rings is semialgebraic
(`TauCeti.hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic`), and derives
quantifier elimination with parameters from it. With the instance
`POLY.hasSemialgebraicProjections_of_isRealClosed` these hold over every ordered real closed field
(BPR Theorem 2.77; Tarski's theorem). This file records the resulting statements explicitly.
Quantifier elimination with parameters is the special case of the uniform quantifier elimination
`POLY.exists_isQF_formula_realize_iff` in which the parameters are free variables indexed by `R`.

The first-order structures are those of TauCeti: `FirstOrder.Ring.CompatibleRing R` interprets the
ring symbols by the field operations, and an ordered structure for
`Language.ring.sum Language.order` interprets `≤` by the order of `R`.

## Main results

* `POLY.isSemialgebraic_of_definable_of_isRealClosed`: a subset of `R ^ n` definable with
  parameters in the language of ordered rings is semialgebraic.
* `POLY.isSemialgebraic_iff_definable_of_isRealClosed`,
  `POLY.isSemialgebraic_iff_definable_ring_of_isRealClosed`: the semialgebraic sets are exactly
  the definable sets, in the language of ordered rings and in the language of rings.
* `POLY.exists_isQF_realize_iff_of_isRealClosed`: **quantifier elimination** with parameters for
  the theory of the ordered field `R`, a corollary of `POLY.exists_isQF_formula_realize_iff`.

## TauCeti declarations used

`TauCeti.hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic`,
`TauCeti.isSemialgebraic_iff_definable`, `TauCeti.isSemialgebraic_iff_definable_ring`.

## References

* S. Basu, R. Pollack, and M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 2.4, Theorem 2.77 (p. 69).
-/

public section

namespace POLY

open FirstOrder FirstOrder.Language TauCeti

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Ring.CompatibleRing R]

section OrderedRings

variable [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]

/-- Over an ordered real closed field, every subset of `R ^ n` definable with parameters in the
language of ordered rings is semialgebraic. This is the projection theorem
`POLY.isSemialgebraic_image_tail_of_isRealClosed` read through
`TauCeti.hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic`. -/
theorem isSemialgebraic_of_definable_of_isRealClosed {n : ℕ} {s : Set (Fin n → R)}
    (hs : (Set.univ : Set R).Definable (Language.ring.sum Language.order) s) :
    IsSemialgebraic s :=
  hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic.mp
    hasSemialgebraicProjections_of_isRealClosed n s hs

/-- Over an ordered real closed field, a subset of `σ → R` is semialgebraic if and only if it is
definable with parameters in the language of ordered rings. -/
theorem isSemialgebraic_iff_definable_of_isRealClosed {σ : Type*} {s : Set (σ → R)} :
    IsSemialgebraic s ↔ (Set.univ : Set R).Definable (Language.ring.sum Language.order) s :=
  isSemialgebraic_iff_definable

/-- **Quantifier elimination** over every ordered real closed field (BPR Theorem 2.77). Every
formula of ordered rings whose free variables `Sum.inl r` are assigned the parameters `r ∈ R` is
equivalent, under every assignment `v` of the remaining free variables, to a quantifier-free
formula with parameters. This is the uniform quantifier elimination
`POLY.exists_isQF_formula_realize_iff` read in `R`. -/
theorem exists_isQF_realize_iff_of_isRealClosed {σ : Type*}
    (φ : (Language.ring.sum Language.order).Formula (R ⊕ σ)) :
    ∃ ψ : (Language.ring.sum Language.order).Formula (R ⊕ σ), ψ.IsQF ∧
      ∀ v : σ → R, φ.Realize (Sum.elim id v) ↔ ψ.Realize (Sum.elim id v) := by
  obtain ⟨ψ, hψ, h⟩ := POLY.exists_isQF_formula_realize_iff φ
  exact ⟨ψ, hψ, fun v => h R _⟩

end OrderedRings

/-- **Tarski's theorem in the field language** over every ordered real closed field. A subset of
`σ → R` is semialgebraic if and only if it is definable with parameters in the language of rings;
the order is definable from the ring operations. -/
theorem isSemialgebraic_iff_definable_ring_of_isRealClosed {σ : Type*} {s : Set (σ → R)} :
    IsSemialgebraic s ↔ (Set.univ : Set R).Definable Language.ring s :=
  isSemialgebraic_iff_definable_ring

end POLY
