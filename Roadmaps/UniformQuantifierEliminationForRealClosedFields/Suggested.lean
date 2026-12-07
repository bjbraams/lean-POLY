import Mathlib
import TauCeti.Data.List.PermanencesMinusVariations
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine
import TauCeti.RingTheory.Polynomial.Reductum
import TauCeti.RingTheory.Polynomial.Subresultant.Signed

/-!
# Uniform elimination for real closed fields: suggested statements

This file is not the roadmap: the roadmap is `README.md`, and this file is not an exhaustive
checklist. It states, against the pinned Mathlib and Tau Ceti, the statements of the README that
carry a Lean name, each with every conclusion the README attaches to it, together with the
definitions their statements need.

The headline theorems, each with `sorry`, are realizability on the line
`exists_sign_eval_eq_iff` with its Tarski-query form `exists_sign_eval_eq_iff_tarskiQuery`;
uniform Tarski queries `isUniformlySemialgebraic_tarskiQuery_map_eq`; the Tarski–Seidenberg
principle `isUniformlySemialgebraic_exists_sign_eval_map_eq` and the uniform projection
`IsUniformlySemialgebraic.exists_optionElim`; the Tarski–Seidenberg theorem over every ordered
real closed field `isSemialgebraic_image_tail_of_isRealClosed`, with the closure
`IsSemialgebraic.closure_of_isRealClosed`; the transfer of polynomial systems
`exists_sign_eval_map_iff` and the solvability of integer systems
`exists_sign_aeval_iff_of_isRealClosed`; and, for the extension of semialgebraic sets, the
independence of the description `semialgebraicExtension_setOf_sign_eval`, the transfer of
inclusions `semialgebraicExtension_subset_semialgebraicExtension_iff` and the commutation with
projections `semialgebraicExtension_image_tail`. The other statements with `sorry` are the
steps of these routes (signs beyond the roots of the sampling polynomial, the reduction of
Tarski queries to a monic polynomial, the conditions on parametric families) and the API of
the two owned predicates (invariance under homomorphisms, elimination of a finite block of
coordinates, and the Boolean, trace, composition and finite-set properties of the extension).

Fifteen statements are short and are proved here; they are API and not targets: for
`IsUniformlySemialgebraic`, `isUniformlySemialgebraic_sign`, `IsUniformlySemialgebraic.congr`,
`isUniformlySemialgebraic_const`, `IsUniformlySemialgebraic.combine`,
`IsUniformlySemialgebraic.not`, `IsUniformlySemialgebraic.and`, `IsUniformlySemialgebraic.or`,
`IsUniformlySemialgebraic.iInter`, `IsUniformlySemialgebraic.iUnion`,
`IsUniformlySemialgebraic.comp_aeval` and `IsUniformlySemialgebraic.isSemialgebraic`; the two
lemmas on `ULift`, `isStrictOrderedRing_ulift` and `isRealClosed_ulift`; and, from the admitted
statements of 6.3,
`isSemialgebraic_semialgebraicExtension` and `semialgebraicExtension_union`. The instance
`hasSemialgebraicProjections_of_isRealClosed` is the admitted theorem of 5.2.

The README's other targets are stated there in prose, each because it is a short step from a
Lean-named statement: the renaming of variables in 2.2 (the case `q = X ∘ g` of
`IsUniformlySemialgebraic.comp_aeval`); the vanishing and degree bounds of a specialized family
in 2.3 (the cases `s = univ` and `s = Ioi d` of `isUniformlySemialgebraic_forall_coeff_eq_zero`);
the stable elimination family of 4.1 (the finite union over all sign conditions of
`isUniformlySemialgebraic_exists_sign_eval_map_eq`); the evaluation of an integer polynomial in
the variables `Option σ` through `MvPolynomial.optionEquivLeft` and universal quantification in
4.2 (an induction on the polynomial, and complements of
`IsUniformlySemialgebraic.exists_optionElim`); parametric realizability over a fixed field in 5.2
(the route of `isSemialgebraic_image_tail_of_isRealClosed`); the interior and frontier in 5.3
(complements and differences of closures); definable sets, quantifier elimination with
parameters and images under semialgebraic maps over a fixed field in 5.4 (Tau Ceti's theorems
under the instance of 5.2); the homomorphism form of the Artin–Lang theorem in 6.1 (the case of
equations of `exists_sign_eval_map_iff`); the emptiness criterion in 6.3 (the case `t = ∅` of
`semialgebraicExtension_subset_semialgebraicExtension_iff`); and the extension of semialgebraic
maps in 6.4 (Layer 4 applied to the sentence saying that a set is a graph, as in the README).

Conventions. An ordered real closed field is
`[Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]`. Points of `R ^ n` are
functions `σ → R`; semialgebraic sets are Tau Ceti's `TauCeti.IsSemialgebraic` and projection
closure is `TauCeti.HasSemialgebraicProjections`. Integer
polynomials are `MvPolynomial σ ℤ`, evaluated at `x : σ → R` by `MvPolynomial.aeval x`; families
of univariate polynomials with parametric coefficients are `(MvPolynomial σ ℤ)[X]`, specialized by
`Polynomial.map (MvPolynomial.aeval x).toRingHom`. Signs are `SignType.sign`. Tarski queries are
Tau Ceti's `Polynomial.tarskiQuery p q`, the sum of the signs of `q` at the distinct roots of `p`.
The sampling polynomial is `TauCeti.SignDetermination.sampleProduct` and the inverse of the
Ben-Or–Kozen–Reif matrix is `TauCeti.SignDetermination.fullInverse`; signed principal subresultant
coefficients are `Polynomial.signedPsc`, truncations are `Polynomial.reductum` and sign
variations are `List.permanencesMinusVariations`. The definitions carry no `sorry`.

Supplier lemmas that a route uses and that the imports of this file provide are checked by
`#check` at the end of the layer that uses them. Supplier lemmas of Tau Ceti from modules that no
declaration here uses are named, with their files, in the docstrings of the statements whose
routes use them.

The declarations live in the namespace
`TauCetiRoadmap.UniformQuantifierEliminationForRealClosedFields`; in Tau Ceti they belong to the
namespace `TauCeti`. No definition is copied from another roadmap.
-/

noncomputable section

universe u v w

namespace TauCetiRoadmap.UniformQuantifierEliminationForRealClosedFields

open Polynomial hiding aeval
open TauCeti TauCeti.SignDetermination
open MvPolynomial (aeval)
open scoped Matrix

/-! ## Layer 1: sign conditions on the line -/

section Line

variable {R J : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Fintype J]

/-- 1.1. To the right of every root of the sampling polynomial `sampleProduct Q`, every member of
the family has the sign of its leading coefficient. The route uses Tau Ceti's
`Polynomial.exists_sign_atTop` (TauCeti/Algebra/Polynomial/Eval/Infinity.lean). -/
theorem sign_eval_eq_sign_leadingCoeff_of_forall_lt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, r < b) (j : J) :
    SignType.sign ((Q j).eval b) = SignType.sign (Q j).leadingCoeff := by
  sorry

/-- 1.1. To the left of every root of the sampling polynomial, every member `Q j` has the sign of
`(Q j).leadingCoeff * (-1) ^ (Q j).natDegree`. The route uses Tau Ceti's
`Polynomial.exists_sign_atBot` (TauCeti/Algebra/Polynomial/Eval/Infinity.lean). -/
theorem sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, b < r) (j : J) :
    SignType.sign ((Q j).eval b) =
      SignType.sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) := by
  sorry

/-- 1.2. **Realizability on the line** (adapted from Basu–Pollack–Roy, Lemma 2.75). A sign
condition `τ` on a finite family `Q` is realized at a point of `R` if and only if it is realized
at a root of `C * C'`, with `C = sampleProduct Q`, or it is the sign condition of the family at
`+∞` or at `-∞`. -/
theorem exists_sign_eval_eq_iff (Q : J → R[X]) (τ : J → SignType) :
    (∃ x : R, ∀ j, SignType.sign ((Q j).eval x) = τ j) ↔
      (∃ r ∈ (sampleProduct Q * derivative (sampleProduct Q)).roots.toFinset,
          ∀ j, SignType.sign ((Q j).eval r) = τ j) ∨
        (∀ j, SignType.sign (Q j).leadingCoeff = τ j) ∨
        (∀ j, SignType.sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  sorry

/-- 1.2. **Realizability by Tarski queries** (Basu–Pollack–Roy, Corollary 2.73 and Lemma 2.75).
The root clause of `exists_sign_eval_eq_iff` is the positivity of the `τ`-entry of the
Ben-Or–Kozen–Reif inverse applied to the Tarski queries of `C * C'` against the products
`∏ j, Q j ^ e j`, `e : J → Fin 3`. The route uses Tau Ceti's
`Polynomial.fullInverse_mulVec_tarskiQuery`
(TauCeti/Geometry/RealAlgebraic/SignDetermination/Roots.lean). -/
theorem exists_sign_eval_eq_iff_tarskiQuery [DecidableEq J] (Q : J → R[X]) (τ : J → SignType) :
    (∃ x : R, ∀ j, SignType.sign ((Q j).eval x) = τ j) ↔
      0 < (fullInverse J *ᵥ fun e : J → Fin 3 =>
          (tarskiQuery (sampleProduct Q * derivative (sampleProduct Q))
            (∏ j, Q j ^ (e j).val) : ℚ)) τ ∨
        (∀ j, SignType.sign (Q j).leadingCoeff = τ j) ∨
        (∀ j, SignType.sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  sorry

end Line

-- Route tools of Layer 1: the sampling polynomial and its sample points, constant signs between
-- roots, the reading of a positive count, and the sample-count form of realizability.
#check @TauCeti.SignDetermination.dvd_sampleProduct
#check @TauCeti.SignDetermination.exists_mem_signSamples_sign_eq
#check @Polynomial.signSamples
#check @Polynomial.sign_eval_const
#check @Finset.signCount_pos
#check @Polynomial.tarskiQuery_zero_left
#check @TauCeti.SignDetermination.fullInverse_mulVec_signSum_pos_iff

/-! ## Layer 2: uniformly semialgebraic families -/

section Uniform

variable {σ τ : Type*}

/-- A property of points `x : σ → R`, given for every ordered real closed field `R` of the
universe `u`: a term of `RealClosedPred σ`. -/
abbrev RealClosedPred (σ : Type*) : Type _ :=
  ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
    (σ → R) → Prop

/-- 2.1. A property `S` of points, given for every ordered real closed field, is *uniformly
semialgebraic* if one condition `Φ` on the signs of finitely many integer polynomials `p i`
decides it in every ordered real closed field. Tau Ceti's
`FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign` gives a description of this
shape for every quantifier-free formula of ordered rings. -/
def IsUniformlySemialgebraic (S : RealClosedPred.{u} σ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℤ) (Φ : (Fin m → SignType) → Prop),
    ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (x : σ → R), S R x ↔ Φ fun i => SignType.sign (aeval x (p i))

/-- 2.1. A condition on the signs of finitely many integer polynomials is uniformly
semialgebraic. -/
theorem isUniformlySemialgebraic_sign {ι : Type*} [Finite ι] (p : ι → MvPolynomial σ ℤ)
    (Φ : (ι → SignType) → Prop) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x => Φ fun i => SignType.sign (aeval x (p i)) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨m, p ∘ e.symm, fun s => Φ (s ∘ e), fun R _ _ _ _ x => by simp [Function.comp_def]⟩

/-- 2.1. A property agreeing in every field with a uniformly semialgebraic one is uniformly
semialgebraic. -/
theorem IsUniformlySemialgebraic.congr {S T : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S)
    (h : ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (x : σ → R), S R x ↔ T R x) :
    IsUniformlySemialgebraic T := by
  obtain ⟨m, p, Φ, hp⟩ := hS
  exact ⟨m, p, Φ, fun R _ _ _ _ x => (h R x).symm.trans (hp R x)⟩

/-- 2.1. A constant property is uniformly semialgebraic. -/
theorem isUniformlySemialgebraic_const (P : Prop) :
    IsUniformlySemialgebraic.{u} (σ := σ) fun _ _ _ _ _ _ => P :=
  ⟨0, Fin.elim0, fun _ => P, fun _ _ _ _ _ _ => Iff.rfl⟩

/-- 2.2. **Boolean combinations.** A fixed condition `F` on finitely many uniformly
semialgebraic properties is uniformly semialgebraic. -/
theorem IsUniformlySemialgebraic.combine {ι : Type*} [Finite ι] {S : ι → RealClosedPred.{u} σ}
    (hS : ∀ i, IsUniformlySemialgebraic (S i)) (F : (ι → Prop) → Prop) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => F fun i => S i R x := by
  choose m p Φ h using hS
  exact (isUniformlySemialgebraic_sign (ι := Σ i, Fin (m i)) (fun k => p k.1 k.2)
    fun s => F fun i => Φ i fun j => s ⟨i, j⟩).congr fun R _ _ _ _ x => by simp only [h]

/-- 2.2. Negation. -/
theorem IsUniformlySemialgebraic.not {S : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ¬ S R x :=
  IsUniformlySemialgebraic.combine (S := fun _ : Unit => S) (fun _ => hS) fun P => ¬ P ()

/-- 2.2. Conjunction. -/
theorem IsUniformlySemialgebraic.and {S T : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (hT : IsUniformlySemialgebraic T) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => S R x ∧ T R x :=
  IsUniformlySemialgebraic.combine (S := fun b : Bool => bif b then S else T)
    (fun b => by cases b <;> assumption) fun P => P true ∧ P false

/-- 2.2. Disjunction. -/
theorem IsUniformlySemialgebraic.or {S T : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (hT : IsUniformlySemialgebraic T) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => S R x ∨ T R x :=
  IsUniformlySemialgebraic.combine (S := fun b : Bool => bif b then S else T)
    (fun b => by cases b <;> assumption) fun P => P true ∨ P false

/-- 2.2. Finite conjunctions. -/
theorem IsUniformlySemialgebraic.iInter {ι : Type*} [Finite ι] {S : ι → RealClosedPred.{u} σ}
    (hS : ∀ i, IsUniformlySemialgebraic (S i)) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ∀ i, S i R x :=
  IsUniformlySemialgebraic.combine hS fun P => ∀ i, P i

/-- 2.2. Finite disjunctions. -/
theorem IsUniformlySemialgebraic.iUnion {ι : Type*} [Finite ι] {S : ι → RealClosedPred.{u} σ}
    (hS : ∀ i, IsUniformlySemialgebraic (S i)) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ∃ i, S i R x :=
  IsUniformlySemialgebraic.combine hS fun P => ∃ i, P i

/-- 2.2. **Substitution of integer polynomials.** If `S` is uniformly semialgebraic on `σ → R`,
so is `y ↦ S (fun i => q i (y))` on `τ → R` for integer polynomials `q i` in the variables `τ`. -/
theorem IsUniformlySemialgebraic.comp_aeval {S : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (q : σ → MvPolynomial τ ℤ) :
    IsUniformlySemialgebraic fun R _ _ _ _ (y : τ → R) => S R fun i => aeval y (q i) := by
  obtain ⟨m, p, Φ, h⟩ := hS
  exact ⟨m, fun i => MvPolynomial.bind₁ q (p i), Φ, fun R _ _ _ _ y => by
    simp only [h, MvPolynomial.aeval_bind₁]⟩

/-- 2.2. **Specialization.** In a fixed ordered real closed field, a uniformly semialgebraic
property defines a semialgebraic set, by `TauCeti.isSemialgebraic_setOf_sign_eval`. -/
theorem IsUniformlySemialgebraic.isSemialgebraic {S : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] :
    IsSemialgebraic {x : σ → R | S R x} := by
  obtain ⟨m, p, Φ, h⟩ := hS
  convert isSemialgebraic_setOf_sign_eval (fun i => (p i).map (Int.castRingHom R)) Φ using 3 with x
  rw [h R]
  simp only [MvPolynomial.aeval_def, algebraMap_int_eq, MvPolynomial.eval_map]

/-- 2.2. **Invariance under homomorphisms.** A ring homomorphism `f : R →+* R'` of ordered real
closed fields of the universe `u` preserves and reflects every uniformly semialgebraic
property. The route uses Tau Ceti's `RingHom.strictMono_of_isRealClosed`
(TauCeti/FieldTheory/RealClosure/Hom.lean). -/
theorem IsUniformlySemialgebraic.apply_comp_ringHom_iff {S : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) {R R' : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    [IsRealClosed R'] (f : R →+* R') (x : σ → R) :
    S R' (f ∘ x) ↔ S R x := by
  sorry

/-- 2.3. The parameters at which the coefficients of indices in `s` of a specialized integer
polynomial family vanish. -/
theorem isUniformlySemialgebraic_forall_coeff_eq_zero (P : (MvPolynomial σ ℤ)[X]) (s : Set ℕ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x => ∀ n ∈ s, aeval x (P.coeff n) = 0 := by
  sorry

/-- 2.3. The parameters at which the specialized family has degree exactly `d`; the zero
specialization has degree `0`. -/
theorem isUniformlySemialgebraic_natDegree_map_eq (P : (MvPolynomial σ ℤ)[X]) (d : ℕ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      (P.map (aeval x).toRingHom).natDegree = d := by
  sorry

/-- 2.3. The sign of the leading coefficient of the specialized family, its sign at `+∞`. -/
theorem isUniformlySemialgebraic_sign_leadingCoeff_map (P : (MvPolynomial σ ℤ)[X])
    (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      SignType.sign (P.map (aeval x).toRingHom).leadingCoeff = ε := by
  sorry

/-- 2.3. The sign of the specialized family at `-∞`. -/
theorem isUniformlySemialgebraic_sign_leadingCoeff_mul_neg_one_pow_map
    (P : (MvPolynomial σ ℤ)[X]) (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      SignType.sign ((P.map (aeval x).toRingHom).leadingCoeff *
        (-1) ^ (P.map (aeval x).toRingHom).natDegree) = ε := by
  sorry

/-- 2.3. A condition on the permanences minus variations of the values of a list of integer
polynomials. -/
theorem isUniformlySemialgebraic_permanencesMinusVariations (l : List (MvPolynomial σ ℤ))
    (c : ℤ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      (l.map (aeval x).toRingHom).permanencesMinusVariations = c := by
  sorry

end Uniform

-- Route tools of 2.3: the truncation of a family at its specialized degree, and sign variations
-- as a function of the signs.
#check @Polynomial.map_reductum_natDegree_map_add_one
#check @Polynomial.natDegree_reductum_natDegree_map_add_one
#check @List.permanencesMinusVariations_map_sign

/-! ## Layer 3: Tarski queries of parametric families -/

section TarskiQuery

variable {σ : Type*}

/-- 3.1. Where a coefficient specialization `f` sends `P` to a nonzero polynomial of degree `d`,
Tarski queries against `P` are those against the integral normalization of the reductum of `P`
below `d + 1`, with `Q` rescaled by its leading coefficient `a`; the normalization and the
rescaling are Mathlib's `Polynomial.integralNormalization` and `Polynomial.scaleRoots`. -/
theorem tarskiQuery_map_eq_integralNormalization {A R : Type*} [CommRing A] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] (f : A →+* R) {P : A[X]} (Q : A[X]) {d : ℕ}
    (hx : P.map f ≠ 0) (hd : (P.map f).natDegree = d) :
    tarskiQuery (P.map f) (Q.map f) =
      tarskiQuery ((P.reductum (d + 1)).integralNormalization.map f)
        ((C ((P.reductum (d + 1)).leadingCoeff ^ Q.natDegree) *
          Q.scaleRoots (P.reductum (d + 1)).leadingCoeff).map f) := by
  sorry

/-- 3.1. For a monic `P` and a coefficient specialization `f` into an ordered real closed field,
on the stratum where the remainder `(P' * Q) %ₘ P` specializes to degree `e`, the Tarski query of
the specializations is the permanences minus variations of the images under `f` of the signed
principal subresultant coefficients of `P` and that remainder, taken at the formal degrees
`P.natDegree` and `e`. The route uses Tau Ceti's
`Polynomial.tarskiQuery_eq_permanencesMinusVariations_signedPsc`
(TauCeti/RingTheory/Polynomial/Subresultant/CauchyIndex.lean). -/
theorem tarskiQuery_map_eq_of_monic {A R : Type*} [CommRing A] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (f : A →+* R) {P : A[X]} (hP : P.Monic) (Q : A[X])
    {e : ℕ} (he : (((derivative P * Q) %ₘ P).map f).natDegree = e) :
    tarskiQuery (P.map f) (Q.map f) =
      (((List.range (P.natDegree + 1)).reverse.map
        (signedPsc P ((derivative P * Q) %ₘ P) P.natDegree e)).map
          f).permanencesMinusVariations := by
  sorry

/-- 3.2. **Uniform Tarski queries.** The parameters at which a Tarski query of two specialized
integer polynomial families has a prescribed value form a uniformly semialgebraic family. -/
theorem isUniformlySemialgebraic_tarskiQuery_map_eq (P Q : (MvPolynomial σ ℤ)[X]) (c : ℤ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      tarskiQuery (P.map (aeval x).toRingHom) (Q.map (aeval x).toRingHom) = c := by
  sorry

/-- 3.2. Any condition on finitely many Tarski queries of specialized integer families is
uniformly semialgebraic. Over one ordered real closed field, for families with coefficients in
the field, this is Tau Ceti's `TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval`
(TauCeti/Geometry/RealAlgebraic/Semialgebraic/Thom.lean). -/
theorem isUniformlySemialgebraic_tarskiQuery_map {ι : Type*} [Finite ι]
    (P : (MvPolynomial σ ℤ)[X]) (Q : ι → (MvPolynomial σ ℤ)[X]) (Φ : (ι → ℤ) → Prop) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      Φ fun i => tarskiQuery (P.map (aeval x).toRingHom) ((Q i).map (aeval x).toRingHom) := by
  sorry

end TarskiQuery

-- Route tools of Layer 3: the Tarski query of an integral normalization, the sign of a rescaled
-- polynomial, specialization of signed subresultant coefficients, and the range of a query.
#check @Polynomial.tarskiQuery_integralNormalization
#check @Polynomial.sign_eval₂_C_pow_mul_scaleRoots
#check @Polynomial.signedPsc_map_map
#check @Polynomial.tarskiQuery_mem_Icc_natDegree

/-! ## Layer 4: uniform elimination -/

section Elimination

variable {σ ι : Type*}

/-- 4.1. **The Tarski–Seidenberg principle** (Bochnak–Coste–Roy, Theorem 1.4.2). For a finite
family `Q` of polynomials in one variable `t` whose coefficients are integer polynomials in the
parameters `x`, and a sign condition `τ`, the parameters at which some `t` realizes `τ` form a
uniformly semialgebraic family. -/
theorem isUniformlySemialgebraic_exists_sign_eval_map_eq [Finite ι]
    (Q : ι → (MvPolynomial σ ℤ)[X]) (τ : ι → SignType) :
    IsUniformlySemialgebraic.{u} fun R _ _ _ _ x =>
      ∃ t : R, ∀ i, SignType.sign (((Q i).map (aeval x).toRingHom).eval t) = τ i := by
  sorry

/-- 4.2. **Uniform projection** (Bochnak–Coste–Roy, Theorem 1.4.2; Basu–Pollack–Roy,
Theorem 2.76). Existential quantification over one coordinate preserves uniform
semialgebraicity. -/
theorem IsUniformlySemialgebraic.exists_optionElim {S : RealClosedPred.{u} (Option σ)}
    (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ∃ t : R, S R fun o => o.elim t x := by
  sorry

/-- 4.2. Existential quantification over finitely many coordinates preserves uniform
semialgebraicity. -/
theorem IsUniformlySemialgebraic.exists_sumElim {κ : Type*} [Finite κ]
    {S : RealClosedPred.{u} (σ ⊕ κ)} (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ (x : σ → R) => ∃ y : κ → R, S R (Sum.elim x y) := by
  sorry

end Elimination

-- Route tool of 4.2: evaluation at a point of `Option σ → R` through
-- `MvPolynomial.optionEquivLeft`, for coefficients in the ring of the point.
#check @MvPolynomial.optionEquivLeft_elim_eval

/-! ## Layer 5: semialgebraic geometry over a fixed real closed field -/

section FixedField

/-- 5.1. A polynomial with coefficients in a commutative ring `R` is the specialization of an
integer polynomial in the variables `σ ⊕ R`, at the points `Sum.elim x id`: the variable
`Sum.inr r` stands for the coefficient `r`. -/
theorem MvPolynomial.exists_aeval_sumElim_eq {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    ∃ p₀ : MvPolynomial (σ ⊕ R) ℤ, ∀ x : σ → R,
      MvPolynomial.eval x p = aeval (Sum.elim x id) p₀ := by
  sorry

variable {σ : Type*} {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R]

/-- 5.2. **The Tarski–Seidenberg theorem** over every ordered real closed field
(Basu–Pollack–Roy, Theorem 2.76; Bochnak–Coste–Roy, Theorem 2.2.1). The projection of a
semialgebraic subset of `R ^ (n + 1)` forgetting the coordinate `0` is semialgebraic. The route
uses Tau Ceti's `TauCeti.isSemialgebraic_setOf_map_eval_eq_zero` and
`TauCeti.isSemialgebraic_setOf_natDegree_map_eval_eq`
(TauCeti/Geometry/RealAlgebraic/Semialgebraic/RootCount.lean) and
`TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval`
(TauCeti/Geometry/RealAlgebraic/Semialgebraic/Thom.lean). -/
theorem isSemialgebraic_image_tail_of_isRealClosed {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) : IsSemialgebraic (Fin.tail '' s) := by
  sorry

/-- 5.2. Semialgebraic sets over an ordered real closed field are closed under projection. With
this instance Tau Ceti's conditional theorems `TauCeti.isSemialgebraic_iff_definable`,
`TauCeti.exists_isQF_realize_iff` and `TauCeti.IsSemialgebraicOn.isSemialgebraic_image`
(TauCeti/Geometry/RealAlgebraic/Semialgebraic/Image.lean) hold over every ordered real closed
field. -/
instance hasSemialgebraicProjections_of_isRealClosed : HasSemialgebraicProjections R :=
  ⟨isSemialgebraic_image_tail_of_isRealClosed⟩

/-- 5.3. **Closure** (Bochnak–Coste–Roy, Proposition 2.2.2). For the order topology on `R` and
the product topology on `σ → R` with `σ` finite, the closure of a semialgebraic set is
semialgebraic. Over `ℝ` with its metric topology this is Tau Ceti's
`TauCeti.IsSemialgebraic.closure`, with `TauCeti.IsSemialgebraic.interior` and
`TauCeti.IsSemialgebraic.frontier` (TauCeti/Geometry/RealAlgebraic/Semialgebraic/Topology.lean). -/
theorem IsSemialgebraic.closure_of_isRealClosed [TopologicalSpace R] [OrderTopology R]
    [Finite σ] {s : Set (σ → R)} (hs : IsSemialgebraic s) : IsSemialgebraic (closure s) := by
  sorry

end FixedField

-- Route tools of Layer 5: the description of a semialgebraic set by signs, a polynomial in
-- `n + 1` variables as a polynomial in the variable `0`, pullback along polynomial maps, and
-- the conditional theorems and translations of 5.4.
#check @TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval
#check @MvPolynomial.finSuccEquiv
#check @MvPolynomial.eval_eq_eval_mv_eval'
#check @TauCeti.IsSemialgebraic.preimage_eval
#check @TauCeti.isSemialgebraic_iff_definable
#check @TauCeti.exists_isQF_realize_iff
#check @FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign
#check @FirstOrder.Language.BoundedFormula.exists_isQF_realize_iff_sign

/-! ## Layer 6: transfer, solvability of integer systems and extension -/

section ULift

variable (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- 6.1. `ULift` of a strictly ordered field is a strictly ordered ring, for the order through
`ULift.down`. -/
theorem isStrictOrderedRing_ulift : IsStrictOrderedRing (ULift.{v} R) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    Iff.rfl Iff.rfl

/-- 6.1. `ULift` of an ordered real closed field is real closed: squares and roots of polynomials
of odd degree are transported along `ULift.ringEquiv`. -/
theorem isRealClosed_ulift [IsRealClosed R] : IsRealClosed (ULift.{v} R) := by
  have := isStrictOrderedRing_ulift.{u, v} R
  refine IsRealClosed.of_linearOrderedField (fun {x} hx => ?_) fun {f} hf => ?_
  · obtain ⟨r, hr⟩ := IsRealClosed.nonneg_iff_isSquare.mp (show (0 : R) ≤ x.down from hx)
    exact ⟨ULift.up r, ULift.ext hr⟩
  · let e : ULift.{v} R →+* R := ULift.ringEquiv.toRingHom
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := f.map e)
      (by rwa [Polynomial.natDegree_map_eq_of_injective ULift.ringEquiv.injective])
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hr
    refine ⟨ULift.up r, Polynomial.IsRoot.def.mpr (ULift.ringEquiv.injective ?_)⟩
    exact ((Polynomial.eval₂_at_apply (p := f) e (ULift.up r)).symm.trans hr).trans
      (map_zero e).symm

end ULift

section Transfer

variable {R : Type u} {R' : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R']

/-- 6.1. **Transfer of polynomial systems** (Bochnak–Coste–Roy, Proposition 4.1.1; the case of
existential formulas of Basu–Pollack–Roy, Theorem 2.80). For a ring homomorphism `f : R →+* R'`
of ordered real closed fields, a sign condition `Φ` on finitely many polynomials with coefficients
in `R` in finitely many unknowns is solvable in `R'` (coefficients mapped by `f`) if and only if
it is solvable in `R`. For one equation in one unknown this is Tau Ceti's
`Polynomial.roots_map_of_isRealClosed` (TauCeti/Algebra/Polynomial/RealClosed/Map.lean). -/
theorem exists_sign_eval_map_iff {κ ι : Type*} [Finite κ] [Finite ι] (f : R →+* R')
    (p : ι → MvPolynomial κ R) (Φ : (ι → SignType) → Prop) :
    (∃ y : κ → R', Φ fun i => SignType.sign (MvPolynomial.eval y ((p i).map f))) ↔
      ∃ y : κ → R, Φ fun i => SignType.sign (MvPolynomial.eval y (p i)) := by
  sorry

variable (R R') in
/-- 6.2. **Transfer of solvability of integer systems** (the case of existential formulas of
Basu–Pollack–Roy, Theorem 2.81). A sign
condition on finitely many integer polynomials in finitely many unknowns is solvable in one
ordered real closed field if and only if it is solvable in any other. -/
theorem exists_sign_aeval_iff_of_isRealClosed {κ ι : Type*} [Finite κ] [Finite ι]
    (p : ι → MvPolynomial κ ℤ) (Φ : (ι → SignType) → Prop) :
    (∃ y : κ → R, Φ fun i => SignType.sign (aeval y (p i))) ↔
      ∃ y : κ → R', Φ fun i => SignType.sign (aeval y (p i)) := by
  sorry

end Transfer

section Extension

variable {σ : Type*}

/-- 6.3. The **extension** of `s ⊆ R ^ σ` along a ring homomorphism `f : R →+* R'`: the points of
`R' ^ σ` satisfying, with coefficients mapped by `f`, some sign condition on finitely many
polynomials that describes `s` (Basu–Pollack–Roy, §2.5.3; Bochnak–Coste–Roy, Definition 5.1.2). A
set that is not semialgebraic has no such description, and its extension is empty. -/
def semialgebraicExtension {R R' : Type*} [CommRing R] [LinearOrder R] [CommRing R']
    [LinearOrder R'] (f : R →+* R') (s : Set (σ → R)) : Set (σ → R') :=
  {y | ∃ (m : ℕ) (p : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
    s = {x | Φ fun i => SignType.sign (MvPolynomial.eval x (p i))} ∧
      Φ fun i => SignType.sign (MvPolynomial.eval y ((p i).map f))}

variable {R : Type u} {R' : Type v} {R'' : Type w} [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
  [IsRealClosed R'] [Field R''] [LinearOrder R''] [IsStrictOrderedRing R''] [IsRealClosed R'']

/-- 6.3. **Independence of the description** (Bochnak–Coste–Roy, Proposition 5.1.1;
Basu–Pollack–Roy, Proposition 2.87). The extension of the set described by a sign condition is
described by the same sign condition with mapped coefficients. -/
theorem semialgebraicExtension_setOf_sign_eval {ι : Type*} [Finite ι] (f : R →+* R')
    (p : ι → MvPolynomial σ R) (Φ : (ι → SignType) → Prop) :
    semialgebraicExtension f {x | Φ fun i => SignType.sign (MvPolynomial.eval x (p i))} =
      {y | Φ fun i => SignType.sign (MvPolynomial.eval y ((p i).map f))} := by
  sorry

/-- 6.3. The extension of every set is semialgebraic. -/
theorem isSemialgebraic_semialgebraicExtension (f : R →+* R') (s : Set (σ → R)) :
    IsSemialgebraic (semialgebraicExtension f s) := by
  by_cases hs : ∃ (m : ℕ) (p : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
      s = {x | Φ fun i => SignType.sign (MvPolynomial.eval x (p i))}
  · obtain ⟨m, p, Φ, rfl⟩ := hs
    rw [semialgebraicExtension_setOf_sign_eval]
    exact isSemialgebraic_setOf_sign_eval _ Φ
  · have h : semialgebraicExtension f s = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun y hy => by obtain ⟨m, p, Φ, h, _⟩ := hy; exact hs ⟨m, p, Φ, h⟩
    rw [h]
    exact isSemialgebraic_empty

/-- 6.3. Extension commutes with complements (Bochnak–Coste–Roy, Proposition 5.1.3). -/
theorem semialgebraicExtension_compl (f : R →+* R') {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    semialgebraicExtension f sᶜ = (semialgebraicExtension f s)ᶜ := by
  sorry

/-- 6.3. Extension commutes with intersections (Bochnak–Coste–Roy, Proposition 5.1.3). -/
theorem semialgebraicExtension_inter (f : R →+* R') {s t : Set (σ → R)}
    (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    semialgebraicExtension f (s ∩ t) =
      semialgebraicExtension f s ∩ semialgebraicExtension f t := by
  sorry

/-- 6.3. Extension commutes with unions (Bochnak–Coste–Roy, Proposition 5.1.3). -/
theorem semialgebraicExtension_union (f : R →+* R') {s t : Set (σ → R)}
    (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    semialgebraicExtension f (s ∪ t) =
      semialgebraicExtension f s ∪ semialgebraicExtension f t := by
  rw [← compl_compl (s ∪ t), Set.compl_union,
    semialgebraicExtension_compl f (hs.compl.inter ht.compl),
    semialgebraicExtension_inter f hs.compl ht.compl, semialgebraicExtension_compl f hs,
    semialgebraicExtension_compl f ht, Set.compl_inter, compl_compl, compl_compl]

/-- 6.3. **Inclusions transfer** (Bochnak–Coste–Roy, Proposition 5.1.4). For semialgebraic `s`
and `t`, the extension of `s` is contained in that of `t` if and only if `s ⊆ t`. -/
theorem semialgebraicExtension_subset_semialgebraicExtension_iff (f : R →+* R')
    {s t : Set (σ → R)} (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    semialgebraicExtension f s ⊆ semialgebraicExtension f t ↔ s ⊆ t := by
  sorry

/-- 6.3. **The trace of the extension** (Bochnak–Coste–Roy, Remark 5.1.5). The points of `R ^ σ`
whose image lies in the extension of a semialgebraic `s` are the points of `s`. -/
theorem preimage_semialgebraicExtension (f : R →+* R') {s : Set (σ → R)}
    (hs : IsSemialgebraic s) :
    (fun x : σ → R => f ∘ x) ⁻¹' semialgebraicExtension f s = s := by
  sorry

/-- 6.3. Extension along a composite homomorphism is the extension of the extension, for every
set `s`: if `s` is not semialgebraic both sides are empty. -/
theorem semialgebraicExtension_comp (g : R' →+* R'') (f : R →+* R') (s : Set (σ → R)) :
    semialgebraicExtension (g.comp f) s =
      semialgebraicExtension g (semialgebraicExtension f s) := by
  sorry

/-- 6.3. The extension of a finite set is its image (Basu–Pollack–Roy, Exercise 2.16). -/
theorem semialgebraicExtension_of_finite [Finite σ] (f : R →+* R') {s : Set (σ → R)}
    (hs : s.Finite) :
    semialgebraicExtension f s = (fun x : σ → R => f ∘ x) '' s := by
  sorry

/-- 6.4. **Extension commutes with projection** (Bochnak–Coste–Roy, Proposition 5.2.1;
Basu–Pollack–Roy, Proposition 2.88). -/
theorem semialgebraicExtension_image_tail (f : R →+* R') {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) :
    semialgebraicExtension f (Fin.tail '' s) = Fin.tail '' semialgebraicExtension f s := by
  sorry

end Extension

-- Route tool of 6.3: composition of coefficient maps.
#check @MvPolynomial.map_map

end TauCetiRoadmap.UniformQuantifierEliminationForRealClosedFields
