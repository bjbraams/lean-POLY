/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import POLY.Semialgebraic.Realizable
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Thom

/-!
# The Tarski–Seidenberg projection theorem over every real closed field

Let `R` be an ordered real closed field. The projection `Fin.tail : R ^ (n + 1) → R ^ n`
forgetting the coordinate `0` maps semialgebraic sets to semialgebraic sets. This is the
Tarski–Seidenberg theorem (Basu–Pollack–Roy, Theorem 2.76; Bochnak–Coste–Roy, Theorem 2.2.1), and
it yields the instance `TauCeti.HasSemialgebraicProjections R`, so that every result of TauCeti
stated under that hypothesis holds over every ordered real closed field.

The proof is algebraic and uniform in the field (BPR §2.4); no topology is used. A semialgebraic
set is a sign condition on finitely many polynomials
(`TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval`), so its projection is a finite union of
the sets of parameters `x` at which a sign condition `τ` is realized by the univariate family
`t ↦ Q i (x, t)`. By BPR Lemma 2.75
(`POLY.SignDetermination.exists_sign_eval_eq_iff_tarskiQuery`) realizability is decided by
finitely many Tarski queries and the signs of the members at `±∞`. The parameter space is
stratified by the set `A` of members that do not specialize to zero; on the stratum of `A`, the
sampling polynomial of the specialized family is the specialization of the fixed product
`∏ i ∈ A, Q i`. Tarski queries of specialized polynomial families are semialgebraic in the
parameters (`TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval`), and so are the signs of the
leading coefficients after a further stratification by the specialized degree.

## Main results

* `POLY.isSemialgebraic_setOf_sign_leadingCoeff_map_eval`,
  `POLY.isSemialgebraic_setOf_sign_leadingCoeff_mul_neg_one_pow_map_eval`: the signs at `+∞` and
  `-∞` of a specialized polynomial family are semialgebraic in the parameters.
* `POLY.isSemialgebraic_setOf_map_eval_ne_zero_iff_mem`: the strata of prescribed nonzero members.
* `POLY.isSemialgebraic_setOf_exists_sign_eval_map_eq`: **parametric realizability**. The
  parameters at which a sign condition is realized by a specialized family form a semialgebraic
  set (BPR Theorem 2.76, main step).
* `POLY.isSemialgebraic_image_tail_of_isRealClosed`: **Tarski–Seidenberg** over every ordered real
  closed field.
* `POLY.hasSemialgebraicProjections_of_isRealClosed`: the instance
  `TauCeti.HasSemialgebraicProjections R`.

## TauCeti declarations used

`TauCeti.IsSemialgebraic`, `TauCeti.HasSemialgebraicProjections`,
`TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval`, `TauCeti.IsSemialgebraic.biUnion`,
`TauCeti.IsSemialgebraic.iUnion`, `TauCeti.IsSemialgebraic.iInter`,
`TauCeti.isSemialgebraic_sign_eval_eq`, `TauCeti.isSemialgebraic_setOf_map_eval_eq_zero`,
`TauCeti.isSemialgebraic_setOf_natDegree_map_eval_eq`,
`TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval`,
`TauCeti.SignDetermination.sampleProduct_def`, `TauCeti.SignDetermination.fullInverse`.

## References

* S. Basu, R. Pollack, and M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 2.4, Lemma 2.75 and Theorem 2.76 (pp. 67–69).
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer (1998),
  Theorem 1.4.2 and Theorem 2.2.1.
-/

public section

namespace POLY

open Polynomial Set TauCeti TauCeti.SignDetermination
open scoped Matrix

section CommRing

variable {σ ι R : Type*} [CommRing R] [LinearOrder R]

/-- The sign of a polynomial `c d` in the parameters, with `d` the degree of the specialization
of a polynomial family, is semialgebraic in the parameters. -/
private theorem isSemialgebraic_setOf_sign_eval_natDegree_map_eval
    (P : (MvPolynomial σ R)[X]) (c : ℕ → MvPolynomial σ R) (ε : SignType) :
    IsSemialgebraic {x : σ → R |
      SignType.sign (MvPolynomial.eval x (c (P.map (MvPolynomial.eval x)).natDegree)) = ε} := by
  have hset : {x : σ → R |
        SignType.sign (MvPolynomial.eval x (c (P.map (MvPolynomial.eval x)).natDegree)) = ε} =
      ⋃ d ∈ Iic P.natDegree, {x : σ → R | (P.map (MvPolynomial.eval x)).natDegree = d} ∩
        {x | SignType.sign (MvPolynomial.eval x (c d)) = ε} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Iic, exists_prop]
    constructor
    · intro h
      exact ⟨_, natDegree_map_le, rfl, h⟩
    · rintro ⟨d, -, rfl, h⟩
      exact h
  rw [hset]
  exact .biUnion (finite_Iic _) fun d _ =>
    (isSemialgebraic_setOf_natDegree_map_eval_eq P d).inter (isSemialgebraic_sign_eval_eq _ ε)

/-- The parameters at which the leading coefficient of the specialization of a polynomial family
has a prescribed sign form a semialgebraic set. This is the sign of the specialization at `+∞`. -/
theorem isSemialgebraic_setOf_sign_leadingCoeff_map_eval
    (P : (MvPolynomial σ R)[X]) (ε : SignType) :
    IsSemialgebraic
      {x : σ → R | SignType.sign (P.map (MvPolynomial.eval x)).leadingCoeff = ε} := by
  convert isSemialgebraic_setOf_sign_eval_natDegree_map_eval P P.coeff ε using 4
  rw [leadingCoeff, coeff_map]

/-- The parameters at which the specialization `p` of a polynomial family has
`sign (p.leadingCoeff * (-1) ^ p.natDegree)` equal to `ε` form a semialgebraic set. This is the
sign of the specialization at `-∞`. -/
theorem isSemialgebraic_setOf_sign_leadingCoeff_mul_neg_one_pow_map_eval
    (P : (MvPolynomial σ R)[X]) (ε : SignType) :
    IsSemialgebraic {x : σ → R | SignType.sign ((P.map (MvPolynomial.eval x)).leadingCoeff *
      (-1) ^ (P.map (MvPolynomial.eval x)).natDegree) = ε} := by
  convert isSemialgebraic_setOf_sign_eval_natDegree_map_eval P
    (fun d => P.coeff d * (-1) ^ d) ε using 4
  rw [leadingCoeff, coeff_map]
  congr 1
  simp

/-- The parameters at which exactly the members indexed by `A` of a finite polynomial family have
nonzero specializations form a semialgebraic set. -/
theorem isSemialgebraic_setOf_map_eval_ne_zero_iff_mem [Finite ι]
    (Q : ι → (MvPolynomial σ R)[X]) (A : Set ι) :
    IsSemialgebraic {x : σ → R | ∀ i, (Q i).map (MvPolynomial.eval x) ≠ 0 ↔ i ∈ A} := by
  classical
  have hset : {x : σ → R | ∀ i, (Q i).map (MvPolynomial.eval x) ≠ 0 ↔ i ∈ A} =
      ⋂ i, {x | (Q i).map (MvPolynomial.eval x) ≠ 0 ↔ i ∈ A} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
  rw [hset]
  refine .iInter fun i => ?_
  by_cases hi : i ∈ A
  · simpa only [hi, iff_true, compl_ofPred] using
      (isSemialgebraic_setOf_map_eval_eq_zero (Q i)).compl
  · simpa only [hi, iff_false, not_not] using isSemialgebraic_setOf_map_eval_eq_zero (Q i)

end CommRing

variable {σ ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- On the stratum where exactly the members indexed by `A` are nonzero, the sampling polynomial
of the specialized family is the specialization of `∏ i ∈ A, Q i`. -/
private theorem sampleProduct_map_eval [Fintype ι] {Q : ι → (MvPolynomial σ R)[X]}
    {A : Finset ι} {x : σ → R} (hA : ∀ i, (Q i).map (MvPolynomial.eval x) ≠ 0 ↔ i ∈ A) :
    sampleProduct (fun i => (Q i).map (MvPolynomial.eval x)) =
      (∏ i ∈ A, Q i).map (MvPolynomial.eval x) := by
  classical
  rw [sampleProduct_def, Polynomial.map_prod]
  congr 1
  ext i
  simp [hA]

/-- On the stratum where exactly the members indexed by `A` are nonzero, realizability of a sign
condition is decided by Tarski queries of fixed polynomial families, specialized, and by the signs
of the specialized members at `±∞` (BPR Lemma 2.75 with parameters). -/
private theorem exists_sign_eval_map_eq_iff [Fintype ι] [DecidableEq ι]
    (Q : ι → (MvPolynomial σ R)[X]) (τ : ι → SignType) {A : Finset ι} {x : σ → R}
    (hA : ∀ i, (Q i).map (MvPolynomial.eval x) ≠ 0 ↔ i ∈ A) :
    (∃ t : R, ∀ i, SignType.sign (((Q i).map (MvPolynomial.eval x)).eval t) = τ i) ↔
      0 < (fullInverse ι *ᵥ fun e : ι → Fin 3 => (tarskiQuery
          (((∏ i ∈ A, Q i) * derivative (∏ i ∈ A, Q i)).map (MvPolynomial.eval x))
          ((∏ j, Q j ^ (e j).val).map (MvPolynomial.eval x)) : ℚ)) τ ∨
        (∀ j, SignType.sign ((Q j).map (MvPolynomial.eval x)).leadingCoeff = τ j) ∨
        (∀ j, SignType.sign (((Q j).map (MvPolynomial.eval x)).leadingCoeff *
          (-1) ^ ((Q j).map (MvPolynomial.eval x)).natDegree) = τ j) := by
  rw [SignDetermination.exists_sign_eval_eq_iff_tarskiQuery, sampleProduct_map_eval hA,
    Polynomial.map_mul, ← Polynomial.derivative_map]
  simp only [Polynomial.map_prod, Polynomial.map_pow]

/-- **Parametric realizability** (BPR Theorem 2.76, main step). For a finite family `Q` of
polynomials in one variable `t` whose coefficients are polynomials in the parameters `x`, and a
sign condition `τ`, the parameters `x` for which some `t` realizes `τ` form a semialgebraic set. -/
theorem isSemialgebraic_setOf_exists_sign_eval_map_eq [Finite ι]
    (Q : ι → (MvPolynomial σ R)[X]) (τ : ι → SignType) :
    IsSemialgebraic {x : σ → R |
      ∃ t : R, ∀ i, SignType.sign (((Q i).map (MvPolynomial.eval x)).eval t) = τ i} := by
  classical
  have := Fintype.ofFinite ι
  let S (A : Finset ι) : Set (σ → R) :=
    {x | ∀ i, (Q i).map (MvPolynomial.eval x) ≠ 0 ↔ i ∈ (A : Set ι)}
  let G (A : Finset ι) : (MvPolynomial σ R)[X] := (∏ i ∈ A, Q i) * derivative (∏ i ∈ A, Q i)
  let H (e : ι → Fin 3) : (MvPolynomial σ R)[X] := ∏ j, Q j ^ (e j).val
  let Φ : ((ι → Fin 3) → ℤ) → Prop := fun v => 0 < (fullInverse ι *ᵥ fun e => (v e : ℚ)) τ
  have hset : {x : σ → R |
        ∃ t : R, ∀ i, SignType.sign (((Q i).map (MvPolynomial.eval x)).eval t) = τ i} =
      ⋃ A : Finset ι, S A ∩ ({x | Φ fun e => tarskiQuery ((G A).map (MvPolynomial.eval x))
          ((H e).map (MvPolynomial.eval x))} ∪
        ((⋂ j, {x | SignType.sign ((Q j).map (MvPolynomial.eval x)).leadingCoeff = τ j}) ∪
          ⋂ j, {x | SignType.sign (((Q j).map (MvPolynomial.eval x)).leadingCoeff *
            (-1) ^ ((Q j).map (MvPolynomial.eval x)).natDegree) = τ j})) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_union, mem_iInter, Finset.mem_coe,
      S, G, H, Φ]
    constructor
    · intro h
      have hA (i : ι) : (Q i).map (MvPolynomial.eval x) ≠ 0 ↔
          i ∈ Finset.univ.filter fun i => (Q i).map (MvPolynomial.eval x) ≠ 0 := by simp
      exact ⟨_, hA, (exists_sign_eval_map_eq_iff Q τ hA).mp h⟩
    · rintro ⟨A, hA, h⟩
      exact (exists_sign_eval_map_eq_iff Q τ hA).mpr h
  rw [hset]
  exact .iUnion fun A => (isSemialgebraic_setOf_map_eval_ne_zero_iff_mem Q _).inter
    ((isSemialgebraic_setOf_tarskiQuery_map_eval (G A) H Φ).union
      ((IsSemialgebraic.iInter fun j =>
          isSemialgebraic_setOf_sign_leadingCoeff_map_eval (Q j) (τ j)).union
        (.iInter fun j =>
          isSemialgebraic_setOf_sign_leadingCoeff_mul_neg_one_pow_map_eval (Q j) (τ j))))

/-- **The Tarski–Seidenberg theorem** over every ordered real closed field (BPR Theorem 2.76,
BCR Theorem 2.2.1). The projection of a semialgebraic subset of `R ^ (n + 1)` forgetting the
coordinate `0` is semialgebraic. -/
theorem isSemialgebraic_image_tail_of_isRealClosed {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) : IsSemialgebraic (Fin.tail '' s) := by
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  have hset : Fin.tail '' {y | Φ fun i => SignType.sign (MvPolynomial.eval y (p i))} =
      ⋃ τ ∈ {τ : Fin m → SignType | Φ τ}, {x : Fin n → R | ∃ t : R, ∀ i,
        SignType.sign (((MvPolynomial.finSuccEquiv R n (p i)).map
          (MvPolynomial.eval x)).eval t) = τ i} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_iUnion, exists_prop,
      ← MvPolynomial.eval_eq_eval_mv_eval']
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, y 0, fun i => by rw [Fin.cons_self_tail]⟩
    · rintro ⟨τ, hτ, t, ht⟩
      exact ⟨Fin.cons t x, funext ht ▸ hτ, Fin.tail_cons _ _⟩
  rw [hset]
  exact .biUnion (toFinite _) fun τ _ => isSemialgebraic_setOf_exists_sign_eval_map_eq _ τ

/-- Semialgebraic sets over an ordered real closed field are closed under projection, by the
Tarski–Seidenberg theorem `POLY.isSemialgebraic_image_tail_of_isRealClosed`. -/
instance hasSemialgebraicProjections_of_isRealClosed : HasSemialgebraicProjections R :=
  ⟨isSemialgebraic_image_tail_of_isRealClosed⟩

end POLY
