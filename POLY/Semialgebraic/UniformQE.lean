/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Order.Ring.InjSurj
public import POLY.Semialgebraic.Projection
public import TauCeti.FieldTheory.RealClosure.Hom
public import TauCeti.ModelTheory.Algebra.OrderedRing.SignCondition
public import TauCeti.ModelTheory.Order

/-!
# Quantifier elimination for the theory of real closed fields

Every formula of the first-order language of ordered rings `Language.ring.sum Language.order`
is equivalent to a quantifier-free formula, one and the same in every ordered real closed field:
the theory of real closed fields admits quantifier elimination (Tarski; Bochnak–Coste–Roy,
Theorem 1.4.2 and Proposition 1.4.6; Basu–Pollack–Roy, Theorem 2.77; Marker, Theorem 3.3.15).
Formulas have no parameters here; parameters from a field are free variables with an assigned
value. The proof is by induction on formulas, eliminating one quantifier at a time by the uniform
Tarski–Seidenberg theorem `POLY.IsUniformlySemialgebraic.exists_optionElim`, and translating
between quantifier-free formulas and sign conditions on integer polynomials with TauCeti's
`FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign` and
`FirstOrder.Language.BoundedFormula.exists_isQF_realize_iff_sign`.

The consequences are the classical ones. A ring homomorphism between ordered real closed fields
is order preserving (`RingHom.strictMono_of_isRealClosed`), and the truth of a quantifier-free
formula, a sign condition on integer polynomials, is preserved by order-preserving ring
homomorphisms. Hence every formula is preserved (the **transfer principle**, BPR Theorem 2.80; the
theory is model complete), and a sentence, equivalent to a sign condition on integers, holds in
one real closed field if and only if it holds in all (**completeness**, BPR Theorem 2.81). The
fields may live in different universes: the uniform statements are proved in one universe and
carried to the others through `ULift`.

As for TauCeti's structures, a field `R` carries a `FirstOrder.Ring.CompatibleRing R` structure
and a structure for `Language.ring.sum Language.order` interpreting `≤` by the order of `R`.

## Main results

* `POLY.exists_isQF_boundedFormula_realize_iff`, `POLY.exists_isQF_formula_realize_iff`:
  **quantifier elimination** for real closed fields, uniformly in the field.
* `POLY.exists_realize_iff_sign_of_isRealClosed`: every formula is equivalent, in every ordered
  real closed field of either of two universes, to a sign condition on integer polynomials.
* `POLY.realize_boundedFormula_comp_ringHom_iff`, `POLY.realize_comp_ringHom_iff`: the
  **transfer principle** along ring homomorphisms of ordered real closed fields.
* `POLY.realize_sentence_iff_of_isRealClosed`: **completeness**. A sentence holds in one ordered
  real closed field if and only if it holds in any other.
* `POLY.exists_sign_aeval_sumElim_comp_iff`, `POLY.exists_sign_aeval_iff_of_isRealClosed`:
  transfer and completeness for finite systems of sign conditions on integer polynomials, without
  model theory.

## TauCeti declarations used

`FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign`,
`FirstOrder.Language.BoundedFormula.exists_isQF_realize_iff_sign`,
`FirstOrder.Language.orderedStructure_orderStructure`, `FirstOrder.Language.orderedStructure_sum`,
`RingHom.strictMono_of_isRealClosed`.

## References

* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer (1998),
  Theorem 1.4.2, Proposition 1.4.6 and Proposition 5.2.3 (pp. 17–20).
* S. Basu, R. Pollack, and M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 2.4, Theorems 2.77, 2.80 and 2.81 (pp. 69–71).
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer (2002),
  Section 3.3, Theorem 3.3.15 and Corollary 3.3.16.
* C. Cohen and A. Mahboubi, *Formal proofs in real algebraic geometry: from ordered fields to
  quantifier elimination*, Log. Methods Comput. Sci. 8 (2012), no. 1:02.
-/

public section

universe u v

namespace POLY

open FirstOrder FirstOrder.Language
open MvPolynomial (aeval)

variable {α : Type*} {n : ℕ}

/-! ### Elimination of quantifiers -/

/-- Every formula of ordered rings defines, in every ordered real closed field of the universe
`u`, a uniformly semialgebraic property of its free and bound variables. -/
private theorem exists_isUniformlySemialgebraic_realize
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) :
    ∃ S : RealClosedPred.{u} (α ⊕ Fin n), IsUniformlySemialgebraic S ∧
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [Ring.CompatibleRing R] [Language.order.Structure R]
        [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R) (xs : Fin n → R),
        φ.Realize v xs ↔ S R (Sum.elim v xs) := by
  have hqf {n : ℕ} {φ : (Language.ring.sum Language.order).BoundedFormula α n}
      (hφ : φ.IsQF) : ∃ S : RealClosedPred.{u} (α ⊕ Fin n), IsUniformlySemialgebraic S ∧
        ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
          [Ring.CompatibleRing R] [Language.order.Structure R]
          [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R) (xs : Fin n → R),
          φ.Realize v xs ↔ S R (Sum.elim v xs) := by
    obtain ⟨m, p, Φ, h⟩ := hφ.exists_realize_iff_sign
    exact ⟨_, isUniformlySemialgebraic_sign p Φ, fun R _ _ _ _ _ _ _ v xs => h R v xs⟩
  induction φ with
  | falsum => exact hqf BoundedFormula.isQF_bot
  | equal t₁ t₂ => exact hqf (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
  | rel r ts => exact hqf (BoundedFormula.IsAtomic.rel r ts).isQF
  | imp φ ψ ihφ ihψ =>
    obtain ⟨S, hS, h⟩ := ihφ
    obtain ⟨T, hT, h'⟩ := ihψ
    exact ⟨_, hS.combine₂ hT (· → ·), fun R _ _ _ _ _ _ _ v xs => by
      simp only [BoundedFormula.realize_imp, h R, h' R]⟩
  | @all n φ ih =>
    obtain ⟨S, hS, h⟩ := ih
    -- Single out the last bound variable as the coordinate `none` of `Option (α ⊕ Fin n)`.
    let g : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n) :=
      Sum.elim (some ∘ Sum.inl) (Fin.snoc (some ∘ Sum.inr) none)
    refine ⟨_, (hS.comp g).forall_optionElim, fun R _ _ _ _ _ _ _ v xs => ?_⟩
    simp only [BoundedFormula.realize_all, h R]
    refine forall_congr' fun a => iff_of_eq (congrArg _ ?_)
    ext (i | i)
    · rfl
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [g]

/-- Every formula of ordered rings is equivalent, in every ordered real closed field of the
universe `u`, to one fixed sign condition on finitely many integer polynomials in its free and
bound variables. -/
private theorem exists_realize_iff_sign_aux
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (α ⊕ Fin n) ℤ) (Φ : (Fin m → SignType) → Prop),
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [Ring.CompatibleRing R] [Language.order.Structure R]
        [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R) (xs : Fin n → R),
        φ.Realize v xs ↔ Φ fun i => SignType.sign (aeval (Sum.elim v xs) (p i)) := by
  obtain ⟨S, ⟨m, p, Φ, hS⟩, h⟩ := exists_isUniformlySemialgebraic_realize.{u} φ
  exact ⟨m, p, Φ, fun R _ _ _ _ _ _ _ v xs => (h R v xs).trans (hS R _)⟩

/-- **Quantifier elimination for real closed fields** (BCR Theorem 1.4.2, BPR Theorem 2.77,
Marker Theorem 3.3.15). Every formula of ordered rings, with free variables `α` and `n` bound
variables, is equivalent to a quantifier-free formula, the same in every ordered real closed
field of the universe `u`. -/
theorem exists_isQF_boundedFormula_realize_iff
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) :
    ∃ ψ : (Language.ring.sum Language.order).BoundedFormula α n, ψ.IsQF ∧
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [Ring.CompatibleRing R] [Language.order.Structure R]
        [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R) (xs : Fin n → R),
        φ.Realize v xs ↔ ψ.Realize v xs := by
  obtain ⟨m, p, Φ, h⟩ := exists_realize_iff_sign_aux.{u} φ
  obtain ⟨ψ, hψ, h'⟩ := BoundedFormula.exists_isQF_realize_iff_sign.{u} p Φ
  exact ⟨ψ, hψ, fun R _ _ _ _ _ _ _ v xs => (h R v xs).trans (h' R v xs).symm⟩

/-- **Quantifier elimination for real closed fields**, for formulas. Every formula of ordered
rings with free variables `α` is equivalent to a quantifier-free formula, the same in every
ordered real closed field of the universe `u`. -/
theorem exists_isQF_formula_realize_iff (φ : (Language.ring.sum Language.order).Formula α) :
    ∃ ψ : (Language.ring.sum Language.order).Formula α, ψ.IsQF ∧
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [Ring.CompatibleRing R] [Language.order.Structure R]
        [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R),
        φ.Realize v ↔ ψ.Realize v := by
  obtain ⟨ψ, hψ, h⟩ := exists_isQF_boundedFormula_realize_iff.{u} φ
  exact ⟨ψ, hψ, fun R _ _ _ _ _ _ _ v => h R v default⟩

/-- An order-preserving ring homomorphism preserves the signs of the values of integer
polynomials. -/
theorem sign_aeval_comp_of_strictMono {σ A B : Type*} [CommRing A] [LinearOrder A]
    [CommRing B] [LinearOrder B] (f : A →+* B) (hf : StrictMono f) (x : σ → A)
    (p : MvPolynomial σ ℤ) :
    SignType.sign (aeval (f ∘ x) p) = SignType.sign (aeval x p) := by
  rw [← hf.sign_comp]
  congr 1
  exact (MvPolynomial.comp_aeval_apply (f := x) f.toIntAlgHom p).symm

/-! ### Change of universe -/

section ULift

variable (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [IsRealClosed R] in
private theorem isStrictOrderedRing_ulift : IsStrictOrderedRing (ULift.{v} R) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    Iff.rfl Iff.rfl

attribute [local instance] isStrictOrderedRing_ulift

private theorem isRealClosed_ulift : IsRealClosed (ULift.{v} R) := by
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

attribute [local instance] isRealClosed_ulift

/-- The identification of `R` with `ULift R` is an isomorphism of structures of ordered rings,
for the given structures on `R` and the canonical structures on `ULift R`. -/
private def ulift_equiv [Ring.CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    letI := Ring.compatibleRingOfRing (ULift.{v} R)
    letI := orderStructure (ULift.{v} R)
    (Language.ring.sum Language.order).Equiv R (ULift.{v} R) :=
  letI := Ring.compatibleRingOfRing (ULift.{v} R)
  letI := orderStructure (ULift.{v} R)
  { Equiv.ulift.symm with
    map_fun' := by
      rintro n (f | f) x
      · cases f
        · exact congrArg ULift.up (Ring.CompatibleRing.funMap_add x)
        · exact congrArg ULift.up (Ring.CompatibleRing.funMap_mul x)
        · exact congrArg ULift.up (Ring.CompatibleRing.funMap_neg x)
        · exact congrArg ULift.up (Ring.CompatibleRing.funMap_zero x)
        · exact congrArg ULift.up (Ring.CompatibleRing.funMap_one x)
      · exact f.elim
    map_rel' := by
      rintro n (r | r) x
      · exact r.elim
      · cases r
        exact (relMap_leSymb (L := Language.ring.sum Language.order) _).trans
          (relMap_leSymb (L := Language.ring.sum Language.order) x).symm }

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- Truth of formulas is invariant under the identification of `R` with `ULift R`. -/
private theorem realize_ulift_iff [Ring.CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) (w : α → R) (xs : Fin n → R) :
    letI := Ring.compatibleRingOfRing (ULift.{v} R)
    letI := orderStructure (ULift.{v} R)
    φ.Realize (ULift.up ∘ w) (ULift.up ∘ xs) ↔ φ.Realize w xs :=
  letI := Ring.compatibleRingOfRing (ULift.{v} R)
  letI := orderStructure (ULift.{v} R)
  StrongHomClass.realize_boundedFormula (ulift_equiv.{u, v} R) φ

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- Truth of formulas is invariant under the identification of `R` with `ULift R`. -/
private theorem realize_formula_ulift_iff [Ring.CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    (φ : (Language.ring.sum Language.order).Formula α) (w : α → R) :
    letI := Ring.compatibleRingOfRing (ULift.{v} R)
    letI := orderStructure (ULift.{v} R)
    φ.Realize (ULift.up ∘ w) ↔ φ.Realize w :=
  letI := Ring.compatibleRingOfRing (ULift.{v} R)
  letI := orderStructure (ULift.{v} R)
  StrongHomClass.realize_formula (ulift_equiv.{u, v} R) φ

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- The identification of `R` with `ULift R` preserves the signs of the values of integer
polynomials. -/
private theorem sign_aeval_up {σ : Type*} (x : σ → R) (q : MvPolynomial σ ℤ) :
    SignType.sign (aeval (ULift.up.{v} ∘ x) q) = SignType.sign (aeval x q) := by
  let e : R →+* ULift.{v} R := ULift.ringEquiv.symm.toRingHom
  have he (a : R) : e a = ULift.up a := rfl
  have hx : ULift.up.{v} ∘ x = e ∘ x := rfl
  rw [hx, sign_aeval_comp_of_strictMono e (fun a b h => by rwa [he, he, ULift.up_lt])]

/-- A description of a formula by a sign condition, valid in every ordered real closed field of
the larger universe `max u v`, is valid in `R`. -/
private theorem realize_iff_sign_of_ulift [Ring.CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    {φ : (Language.ring.sum Language.order).BoundedFormula α n} {m : ℕ}
    {p : Fin m → MvPolynomial (α ⊕ Fin n) ℤ} {Φ : (Fin m → SignType) → Prop}
    (h : ∀ (R : Type (max u v)) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R] [Ring.CompatibleRing R] [Language.order.Structure R]
      [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R) (xs : Fin n → R),
      φ.Realize v xs ↔ Φ fun i => SignType.sign (aeval (Sum.elim v xs) (p i)))
    (w : α → R) (xs : Fin n → R) :
    φ.Realize w xs ↔ Φ fun i => SignType.sign (aeval (Sum.elim w xs) (p i)) := by
  let _ := Ring.compatibleRingOfRing (ULift.{v} R)
  let _ := orderStructure (ULift.{v} R)
  rw [← realize_ulift_iff.{u, v} R φ, h (ULift.{v} R)]
  have hcomp : Sum.elim (ULift.up.{v} ∘ w) (ULift.up ∘ xs) = ULift.up ∘ Sum.elim w xs := by
    ext (j | j) <;> rfl
  simp only [hcomp, sign_aeval_up]

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- A description of a formula as a solvable sign condition, valid in every ordered field of the
larger universe `max u v`, is valid in `R`. -/
private theorem realize_iff_exists_sign_of_ulift {σ κ ι : Type*} [Ring.CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]
    {φ : (Language.ring.sum Language.order).Formula σ} {p : ι → MvPolynomial (σ ⊕ κ) ℤ}
    {Φ : (ι → SignType) → Prop}
    (h : ∀ (R : Type (max u v)) [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]
      [LinearOrder R] [(Language.ring.sum Language.order).OrderedStructure R] (a : σ → R),
      φ.Realize a ↔ ∃ y : κ → R, Φ fun i => SignType.sign (aeval (Sum.elim a y) (p i)))
    (a : σ → R) :
    φ.Realize a ↔ ∃ y : κ → R, Φ fun i => SignType.sign (aeval (Sum.elim a y) (p i)) := by
  let _ := Ring.compatibleRingOfRing (ULift.{v} R)
  let _ := orderStructure (ULift.{v} R)
  refine (realize_formula_ulift_iff.{u, v} R φ a).symm.trans ((h (ULift.{v} R) _).trans ?_)
  refine ⟨fun ⟨y, hy⟩ => ⟨ULift.down ∘ y, ?_⟩, fun ⟨y, hy⟩ => ⟨ULift.up ∘ y, ?_⟩⟩
  · have hcomp : Sum.elim (ULift.up.{v} ∘ a) y = ULift.up ∘ Sum.elim a (ULift.down ∘ y) := by
      ext (j | j) <;> rfl
    simpa only [hcomp, sign_aeval_up] using hy
  · have hcomp : Sum.elim (ULift.up.{v} ∘ a) (ULift.up ∘ y) = ULift.up ∘ Sum.elim a y := by
      ext (j | j) <;> rfl
    simpa only [hcomp, sign_aeval_up] using hy

end ULift

/-- Every formula of ordered rings is equivalent to one fixed sign condition on finitely many
integer polynomials in its free and bound variables, in every ordered real closed field of either
of the universes `u` and `v`. -/
theorem exists_realize_iff_sign_of_isRealClosed
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (α ⊕ Fin n) ℤ) (Φ : (Fin m → SignType) → Prop),
      (∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [Ring.CompatibleRing R] [Language.order.Structure R]
        [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R) (xs : Fin n → R),
        φ.Realize v xs ↔ Φ fun i => SignType.sign (aeval (Sum.elim v xs) (p i))) ∧
      ∀ (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [Ring.CompatibleRing R] [Language.order.Structure R]
        [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R) (xs : Fin n → R),
        φ.Realize v xs ↔ Φ fun i => SignType.sign (aeval (Sum.elim v xs) (p i)) := by
  obtain ⟨m, p, Φ, h⟩ := exists_realize_iff_sign_aux.{max u v} φ
  exact ⟨m, p, Φ, fun R _ _ _ _ _ _ _ => realize_iff_sign_of_ulift.{u, v} R h,
    fun R _ _ _ _ _ _ _ => realize_iff_sign_of_ulift.{v, u} R h⟩

/-! ### Transfer and completeness -/

/-- The values of an integer polynomial without variables are integers, so their signs are the
same in every ordered ring. -/
private theorem sign_aeval_eq_of_isEmpty {σ K : Type*} [IsEmpty σ] [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : σ → K) (q : MvPolynomial σ ℤ) :
    SignType.sign (aeval x q) = SignType.sign (aeval (isEmptyElim : σ → ℤ) q) := by
  have hx : x = Int.castRingHom K ∘ (isEmptyElim : σ → ℤ) := funext isEmptyElim
  rw [hx, sign_aeval_comp_of_strictMono _ Int.cast_strictMono]

section Transfer

variable {R : Type u} {R' : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [Ring.CompatibleRing R] [Language.order.Structure R]
  [(Language.ring.sum Language.order).OrderedStructure R] [Field R'] [LinearOrder R']
  [IsStrictOrderedRing R'] [IsRealClosed R'] [Ring.CompatibleRing R']
  [Language.order.Structure R'] [(Language.ring.sum Language.order).OrderedStructure R']

/-- **The transfer principle** (BPR Theorem 2.80; model completeness of real closed fields). A
ring homomorphism `f : R →+* R'` of ordered real closed fields preserves and reflects the truth of
every formula of ordered rings: a formula holds of `v` in `R` if and only if it holds of `f ∘ v`
in `R'`. -/
theorem realize_boundedFormula_comp_ringHom_iff (f : R →+* R')
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) (v : α → R) (xs : Fin n → R) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  obtain ⟨m, p, Φ, h, h'⟩ := exists_realize_iff_sign_of_isRealClosed.{u, v} φ
  have hcomp : Sum.elim (f ∘ v) (f ∘ xs) = f ∘ Sum.elim v xs := by ext (j | j) <;> rfl
  simp only [h R, h' R', hcomp,
    sign_aeval_comp_of_strictMono f (RingHom.strictMono_of_isRealClosed f)]

/-- **The transfer principle** for formulas (BPR Theorem 2.80). A ring homomorphism
`f : R →+* R'` of ordered real closed fields preserves and reflects the truth of every formula of
ordered rings with parameters from `R`. -/
theorem realize_comp_ringHom_iff (f : R →+* R')
    (φ : (Language.ring.sum Language.order).Formula α) (v : α → R) :
    φ.Realize (f ∘ v) ↔ φ.Realize v := by
  have h := realize_boundedFormula_comp_ringHom_iff f φ v default
  rwa [Unique.eq_default (f ∘ default)] at h

/-- **Completeness of the theory of real closed fields** (BPR Theorem 2.81, Marker Corollary
3.3.16). A sentence of ordered rings holds in one ordered real closed field if and only if it
holds in any other, possibly of another universe. -/
theorem realize_sentence_iff_of_isRealClosed
    (φ : (Language.ring.sum Language.order).Sentence) : R ⊨ φ ↔ R' ⊨ φ := by
  obtain ⟨m, p, Φ, h, h'⟩ := exists_realize_iff_sign_of_isRealClosed.{u, v} φ
  have hR := funext fun i => sign_aeval_eq_of_isEmpty (Sum.elim default default : _ → R) (p i)
  have hR' := funext fun i => sign_aeval_eq_of_isEmpty (Sum.elim default default : _ → R') (p i)
  simp only [Sentence.Realize, Formula.Realize, h R, h' R', hR, hR']

end Transfer

/-! ### Sign conditions on integer polynomials -/

/-- A sign condition on integer polynomials in the variables `σ ⊕ κ` with `κ` finite is, after
existential quantification over `κ`, a formula of ordered rings in the variables `σ`. -/
private theorem exists_formula_realize_iff_exists_sign {σ κ ι : Type*} [Finite κ] [Finite ι]
    (p : ι → MvPolynomial (σ ⊕ κ) ℤ) (Φ : (ι → SignType) → Prop) :
    ∃ φ : (Language.ring.sum Language.order).Formula σ,
      ∀ (R : Type u) [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]
        [LinearOrder R] [(Language.ring.sum Language.order).OrderedStructure R] (a : σ → R),
        φ.Realize a ↔ ∃ y : κ → R, Φ fun i => SignType.sign (aeval (Sum.elim a y) (p i)) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨ψ, -, hψ⟩ := BoundedFormula.exists_isQF_realize_iff_sign.{u} (n := k)
    (fun i => MvPolynomial.rename (Sum.map id e) (p i)) Φ
  refine ⟨ψ.exs, fun R _ _ _ _ _ a => ?_⟩
  rw [BoundedFormula.realize_exs]
  refine (Equiv.arrowCongr e (Equiv.refl R)).symm.exists_congr fun xs => ?_
  rw [hψ R]
  refine iff_of_eq (congrArg Φ (funext fun i => ?_))
  rw [MvPolynomial.aeval_rename]
  congr 2
  ext (j | j) <;> simp

/-- **Transfer for systems of sign conditions** (BPR Theorem 2.80, polynomial form). Let
`f : R →+* R'` be a ring homomorphism of ordered real closed fields, `p` a finite family of
integer polynomials in the parameters `σ` and finitely many unknowns `κ`, and `a` parameters
in `R`. A sign condition `Φ` on the family is solvable in `R'` at the parameters `f ∘ a` if and
only if it is solvable in `R` at `a`. -/
theorem exists_sign_aeval_sumElim_comp_iff {σ κ ι : Type*} [Finite κ] [Finite ι]
    {R : Type u} {R' : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R']
    (f : R →+* R') (p : ι → MvPolynomial (σ ⊕ κ) ℤ) (Φ : (ι → SignType) → Prop)
    (a : σ → R) :
    (∃ y : κ → R', Φ fun i => SignType.sign (aeval (Sum.elim (f ∘ a) y) (p i))) ↔
      ∃ y : κ → R, Φ fun i => SignType.sign (aeval (Sum.elim a y) (p i)) := by
  let _ := Ring.compatibleRingOfRing R
  let _ := orderStructure R
  let _ := Ring.compatibleRingOfRing R'
  let _ := orderStructure R'
  obtain ⟨φ, hφ⟩ := exists_formula_realize_iff_exists_sign.{max u v} p Φ
  rw [← realize_iff_exists_sign_of_ulift.{v, u} R' hφ,
    ← realize_iff_exists_sign_of_ulift.{u, v} R hφ,
    realize_comp_ringHom_iff]

/-- **Completeness for systems of sign conditions** (BPR Theorem 2.81, polynomial form). A sign
condition on finitely many integer polynomials in finitely many unknowns is solvable in one
ordered real closed field if and only if it is solvable in any other, for instance in `ℝ`. -/
theorem exists_sign_aeval_iff_of_isRealClosed {κ ι : Type*} [Finite κ] [Finite ι]
    (R : Type u) (R' : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R']
    (p : ι → MvPolynomial κ ℤ) (Φ : (ι → SignType) → Prop) :
    (∃ y : κ → R, Φ fun i => SignType.sign (aeval y (p i))) ↔
      ∃ y : κ → R', Φ fun i => SignType.sign (aeval y (p i)) := by
  let _ := Ring.compatibleRingOfRing R
  let _ := orderStructure R
  let _ := Ring.compatibleRingOfRing R'
  let _ := orderStructure R'
  let p' (i : ι) : MvPolynomial (Empty ⊕ κ) ℤ := MvPolynomial.rename Sum.inr (p i)
  obtain ⟨φ, hφ⟩ := exists_formula_realize_iff_exists_sign.{max u v} p' Φ
  have h := realize_sentence_iff_of_isRealClosed (R := R) (R' := R') φ
  rw [Sentence.Realize, Sentence.Realize, realize_iff_exists_sign_of_ulift.{u, v} R hφ,
    realize_iff_exists_sign_of_ulift.{v, u} R' hφ] at h
  simpa only [p', MvPolynomial.aeval_rename, Sum.elim_comp_inr] using h

end POLY
