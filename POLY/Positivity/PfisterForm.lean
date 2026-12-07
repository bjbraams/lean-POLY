/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Ring.SumsOfSquares
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Semiring
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition

/-!
# Pfister forms and Pfister's argument

We work in TauCeti's commutative semiring `TauCeti.RegularFormClass K` of isometry classes of
regular quadratic forms over a field `K` with `2` invertible (orthogonal sum is addition, tensor
product is multiplication). A class *represents* `c ∈ K` if its forms take the value `c`.

The Pfister class `⟨⟨a₁, …, aₙ⟩⟩ = ⟨1, a₁⟩ ⊗ ⋯ ⊗ ⟨1, aₙ⟩` is written with the sign convention
of Bochnak–Coste–Roy and Prestel–Delzell; TauCeti's `TauCeti.pfisterFormClass` uses
`⟨1, -aᵢ⟩`. Pfister classes are *round*: every unit `d` they represent satisfies
`⟨d⟩ ⊗ φ ≅ φ`, so their nonzero values form a group. Prestel–Delzell's Lemma 3.4.9 moves a
represented unit `b` into a binary factor: `⟨⟨a₀, …, aₙ⟩⟩ ≅ ⟨⟨c₀, …, cₙ⟩⟩` with `b`
represented by `⟨1, c₀⟩`.

Pfister's argument then shows: if `1 + x²` never vanishes in `K` and every `n`-fold Pfister
class represents every `1 + x²`, then every sum of squares in `K` is a sum of `2ⁿ` squares.

## Main definitions

* `POLY.ClassRepresents x c`: the class `x` represents `c`.
* `POLY.pfisterProduct a`: the Pfister class `⟨⟨a₁, …, aₙ⟩⟩`.

## Main results

* `POLY.lineClass_add_lineClass`: the binary normal form `⟨a, b⟩ ≅ ⟨c, abc⟩` for a represented
  unit `c`, from TauCeti's `equivalent_binaryNormalForm_of_mem_unitValueSet`.
* `POLY.lineClass_mul_pfisterProduct`: Pfister classes are round.
* `POLY.ClassRepresents.mul_of_pfisterProduct`: their values are closed under multiplication.
* `POLY.pfisterSlotProperty`: Prestel–Delzell, Lemma 3.4.9.
* `POLY.classRepresents_pfisterProduct_one_of_isSumSq`: Pfister's argument.
* `POLY.classRepresents_pfisterProduct_one_iff`: `⟨⟨1, …, 1⟩⟩` represents exactly the sums of
  `2ⁿ` squares.

TauCeti supplies the isometry classes with their semiring structure, the anisotropy predicate
`TauCeti.RegularFormClass.Anisotropic`, universality of isotropic forms
(`QuadraticForm.represents_of_nondegenerate_of_not_anisotropic`) and the binary normal form.

## References

* A. Prestel, C. N. Delzell, *Positive Polynomials*, Theorem 3.4.6, p. 69, Lemma 3.4.9,
  p. 70, and the proof of Theorem 3.4.8, pp. 71–72.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Lemma 6.4.9, Theorem 6.4.11 and
  Corollary 6.4.12, pp. 117–118.
-/

public section

open TauCeti QuadraticMap

namespace POLY

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- The isometry class of the one-dimensional form `⟨a⟩`. -/
abbrev lineClass (a : Kˣ) : RegularFormClass K :=
  Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩

/-- A class of regular forms *represents* `c` if one, equivalently every, presented form in it
takes the value `c`. -/
def ClassRepresents (x : RegularFormClass K) (c : K) : Prop :=
  Quotient.liftOn x (fun p => ∃ v, presentedForm p v = c) fun _ _ h =>
    propext ⟨fun ⟨v, hv⟩ => ⟨h.some v, (h.some.map_app v).trans hv⟩,
      fun ⟨v, hv⟩ => ⟨h.some.symm v, (h.some.symm.map_app v).trans hv⟩⟩

omit [Invertible (2 : K)] in
private theorem represents_iff_exists {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (c : K) : Represents Q c ↔ ∃ v, Q v = c :=
  (represents_iff Q c).trans Set.mem_range

omit [Invertible (2 : K)] in
/-- A class represents `c` exactly when a presented form in it takes the value `c`. -/
@[simp]
theorem classRepresents_mk (p : RegularFormPresentation K) (c : K) :
    ClassRepresents (Quotient.mk (regularFormSetoid K) p) c ↔ ∃ v, presentedForm p v = c :=
  Iff.rfl

omit [Invertible (2 : K)] in
/-- Every class represents `0`. -/
theorem classRepresents_zero (x : RegularFormClass K) : ClassRepresents x 0 := by
  induction x using Quotient.inductionOn with
  | h p => exact ⟨0, map_zero _⟩

omit [Invertible (2 : K)] in
/-- The values of an orthogonal sum are the sums of values of the summands. -/
theorem classRepresents_add_iff {x y : RegularFormClass K} {c : K} :
    ClassRepresents (x + y) c ↔
      ∃ u v, ClassRepresents x u ∧ ClassRepresents y v ∧ u + v = c := by
  induction x using Quotient.inductionOn with
  | h p =>
  induction y using Quotient.inductionOn with
  | h q =>
  rw [RegularFormClass.mk_add_mk, classRepresents_mk, ← represents_iff_exists,
    (equivalent_presentedForm_append_prod p q).some.represents_iff, represents_iff_exists]
  constructor
  · rintro ⟨⟨v, w⟩, h⟩
    exact ⟨_, _, ⟨v, rfl⟩, ⟨w, rfl⟩, by simpa [QuadraticMap.prod_apply] using h⟩
  · rintro ⟨u, v, ⟨a, rfl⟩, ⟨b, rfl⟩, rfl⟩
    exact ⟨(a, b), by simp [QuadraticMap.prod_apply]⟩

omit [Invertible (2 : K)] in
/-- A sum of values of two classes is a value of their orthogonal sum. -/
theorem ClassRepresents.add {x y : RegularFormClass K} {u v : K} (hu : ClassRepresents x u)
    (hv : ClassRepresents y v) : ClassRepresents (x + y) (u + v) :=
  classRepresents_add_iff.2 ⟨u, v, hu, hv, rfl⟩

omit [Invertible (2 : K)] in
/-- Scaling all weights of a presentation by `a` scales the presented form by `a`. -/
theorem presentedForm_lineClass_tmul (a : Kˣ) (p : RegularFormPresentation K)
    (v : Fin p.1 → K) :
    presentedForm (⟨p.1, fun i => a * p.2 i⟩ : RegularFormPresentation K) v =
      a * presentedForm p v := by
  simp [presentedForm_apply, Finset.mul_sum, mul_assoc]

/-- The values of `⟨a⟩ ⊗ x` are `a` times the values of `x`. -/
theorem classRepresents_lineClass_mul_iff {a : Kˣ} {x : RegularFormClass K} {c : K} :
    ClassRepresents (lineClass a * x) (a * c) ↔ ClassRepresents x c := by
  induction x using Quotient.inductionOn with
  | h p =>
  rw [RegularFormClass.mk_mul_mk, RegularFormPresentation.rankOne_tmul, classRepresents_mk,
    classRepresents_mk]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    rw [presentedForm_lineClass_tmul] at hv
    exact mul_left_cancel₀ a.ne_zero hv
  · rintro ⟨v, rfl⟩
    exact ⟨v, presentedForm_lineClass_tmul a p v⟩

omit [Invertible (2 : K)] in
/-- The values of a class are stable under multiplication by squares. -/
theorem ClassRepresents.mul_sq {x : RegularFormClass K} {c : K} (h : ClassRepresents x c)
    (t : K) : ClassRepresents x (t ^ 2 * c) := by
  induction x using Quotient.inductionOn with
  | h p =>
  obtain ⟨v, rfl⟩ := h
  exact ⟨t • v, by rw [QuadraticMap.map_smul, smul_eq_mul, _root_.sq]⟩

omit [Invertible (2 : K)] in
/-- The values of a class are stable under inversion. -/
theorem ClassRepresents.inv {x : RegularFormClass K} {c : K} (h : ClassRepresents x c) :
    ClassRepresents x c⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using h
  · convert h.mul_sq c⁻¹ using 1
    field_simp

omit [Invertible (2 : K)] in
/-- The class `⟨1⟩` represents exactly the squares. -/
theorem classRepresents_one_iff {c : K} :
    ClassRepresents (1 : RegularFormClass K) c ↔ ∃ t, c = t ^ 2 := by
  rw [← RegularFormClass.mk_rankOne_one, classRepresents_mk]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, by rw [presentedForm_apply]; simp [_root_.sq]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨fun _ => t, by rw [presentedForm_apply]; simp [_root_.sq]⟩

omit [Invertible (2 : K)] in
/-- The class `⟨1⟩` represents every square. -/
theorem classRepresents_one_sq (t : K) : ClassRepresents (1 : RegularFormClass K) (t ^ 2) :=
  classRepresents_one_iff.2 ⟨t, rfl⟩

/-- `⟨a⟩ ⊗ ⟨b⟩ = ⟨ab⟩`. -/
theorem lineClass_mul_lineClass (a b : Kˣ) :
    lineClass a * lineClass b = (lineClass (a * b) : RegularFormClass K) :=
  RegularFormClass.mk_rankOne_mul_mk_rankOne a b

omit [Invertible (2 : K)] in
/-- `⟨1⟩` is the unit class. -/
theorem lineClass_one : (lineClass 1 : RegularFormClass K) = 1 :=
  RegularFormClass.mk_rankOne_one

omit [Invertible (2 : K)] in
/-- `⟨at²⟩ = ⟨a⟩`. -/
theorem lineClass_mul_sq (a t : Kˣ) :
    (lineClass (a * t ^ 2) : RegularFormClass K) = lineClass a := by
  rw [RegularFormClass.mk_eq_mk_iff, presentedForm_eq_weightedSumSquares_coe,
    presentedForm_eq_weightedSumSquares_coe]
  exact ⟨QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares (fun _ => t)
    fun _ => by simp⟩

/-- `⟨a⟩ ⊗ ⟨a⟩ = ⟨1⟩`. -/
theorem lineClass_mul_self (a : Kˣ) : lineClass a * lineClass a = (1 : RegularFormClass K) := by
  rw [lineClass_mul_lineClass, ← one_mul (a * a), ← _root_.sq, lineClass_mul_sq, lineClass_one]

omit [Invertible (2 : K)] in
/-- `⟨a⟩ ⊥ ⟨b⟩` is the class of the binary presentation `⟨a, b⟩`. -/
theorem lineClass_add_lineClass_eq_mk (a b : Kˣ) :
    lineClass a + lineClass b =
      Quotient.mk (regularFormSetoid K) (⟨2, ![a, b]⟩ : RegularFormPresentation K) := by
  rw [RegularFormClass.mk_succ_eq_mk_rankOne_add]
  have : (fun i : Fin 1 => ![a, b] i.succ) = fun _ => b := funext fun i => by fin_cases i; rfl
  rw [this]
  rfl

omit [Invertible (2 : K)] in
/-- **Binary normal form.** If `a x² + b y² = c` with `a, b, c` units, then
`⟨a⟩ ⊥ ⟨b⟩ ≅ ⟨c⟩ ⊥ ⟨abc⟩`. -/
theorem lineClass_add_lineClass {a b c : Kˣ} {x y : K} (h : a * x ^ 2 + b * y ^ 2 = c) :
    lineClass a + lineClass b = (lineClass c + lineClass (a * b * c) : RegularFormClass K) := by
  rw [lineClass_add_lineClass_eq_mk, lineClass_add_lineClass_eq_mk,
    RegularFormClass.mk_eq_mk_iff, presentedForm_eq_weightedSumSquares_coe,
    presentedForm_eq_weightedSumSquares_coe]
  have h1 : (fun i => ((![a, b] i : Kˣ) : K)) = ![(a : K), (b : K)] := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i => ((![c, a * b * c] i : Kˣ) : K)) = ![(c : K), (a : K) * b * c] := by
    funext i; fin_cases i <;> simp
  rw [h1, h2]
  refine equivalent_binaryNormalForm_of_mem_unitValueSet ?_
  rw [mem_unitValueSet, represents_iff_exists]
  exact ⟨![x, y], by simp [weightedSumSquares_apply, Fin.sum_univ_two, ← h, _root_.sq]⟩

omit [Invertible (2 : K)] in
/-- The values of `⟨a⟩` are the elements `at²`. -/
theorem classRepresents_lineClass_iff {a : Kˣ} {c : K} :
    ClassRepresents (lineClass a) c ↔ ∃ t, c = a * t ^ 2 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, by rw [presentedForm_apply]; simp [_root_.sq]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨fun _ => t, by rw [presentedForm_apply]; simp [_root_.sq]⟩

omit [Invertible (2 : K)] in
/-- The values of `⟨1, a⟩` are the elements `x² + ay²`. -/
theorem classRepresents_one_add_lineClass_iff {a : Kˣ} {c : K} :
    ClassRepresents (1 + lineClass a) c ↔ ∃ x y, c = x ^ 2 + a * y ^ 2 := by
  simp only [classRepresents_add_iff, classRepresents_one_iff, classRepresents_lineClass_iff]
  constructor
  · rintro ⟨u, v, ⟨x, rfl⟩, ⟨y, rfl⟩, rfl⟩
    exact ⟨x, y, rfl⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨_, _, ⟨x, rfl⟩, ⟨y, rfl⟩, rfl⟩

/-! ### Isotropy -/

/-- An isotropic class represents every element. -/
theorem classRepresents_of_not_anisotropic {x : RegularFormClass K}
    (h : ¬ x.Anisotropic) (c : K) : ClassRepresents x c := by
  induction x using Quotient.inductionOn with
  | h p =>
  rw [RegularFormClass.anisotropic_mk] at h
  exact (represents_iff_exists _ _).1
    (represents_of_nondegenerate_of_not_anisotropic _ (nondegenerate_presentedForm p) h c)

omit [Invertible (2 : K)] in
/-- If `x` represents `c ≠ 0` and `y` represents `-c`, then `x ⊥ y` is isotropic. -/
theorem not_anisotropic_add_of_classRepresents {x y : RegularFormClass K} {c : K} (hc : c ≠ 0)
    (hx : ClassRepresents x c) (hy : ClassRepresents y (-c)) : ¬ (x + y).Anisotropic := by
  induction x using Quotient.inductionOn with
  | h p =>
  induction y using Quotient.inductionOn with
  | h q =>
  rw [RegularFormClass.mk_add_mk, RegularFormClass.anisotropic_mk,
    (equivalent_presentedForm_append_prod p q).anisotropic_iff]
  exact not_anisotropic_prod_of_represents_neg ((represents_iff_exists _ _).2 hx)
    ((represents_iff_exists _ _).2 hy) hc

omit [Invertible (2 : K)] in
/-- If `x ⊥ y` is isotropic, then `x` or `y` is isotropic, or `x` represents some `c ≠ 0`
and `y` represents `-c`. -/
theorem exists_of_not_anisotropic_add {x y : RegularFormClass K} (h : ¬ (x + y).Anisotropic) :
    ¬ x.Anisotropic ∨ ¬ y.Anisotropic ∨
      ∃ c ≠ 0, ClassRepresents x c ∧ ClassRepresents y (-c) := by
  induction x using Quotient.inductionOn with
  | h p =>
  induction y using Quotient.inductionOn with
  | h q =>
  rw [RegularFormClass.mk_add_mk, RegularFormClass.anisotropic_mk,
    (equivalent_presentedForm_append_prod p q).anisotropic_iff,
    QuadraticMap.not_anisotropic_iff_exists] at h
  obtain ⟨⟨v, w⟩, hne, h0⟩ := h
  rw [QuadraticMap.prod_apply] at h0
  simp only [RegularFormClass.anisotropic_mk, QuadraticMap.not_anisotropic_iff_exists]
  by_cases hv : presentedForm p v = 0
  · rw [hv, zero_add] at h0
    by_cases hv0 : v = 0
    · exact Or.inr (Or.inl ⟨w, fun hw => hne (by simp [hv0, hw]), h0⟩)
    · exact Or.inl ⟨v, hv0, hv⟩
  · exact Or.inr (Or.inr ⟨_, hv, ⟨v, rfl⟩, ⟨w, by linear_combination h0⟩⟩)

/-- Scaling by a unit preserves anisotropy. -/
theorem anisotropic_lineClass_mul_iff {a : Kˣ} {x : RegularFormClass K} :
    (lineClass a * x).Anisotropic ↔ x.Anisotropic := by
  induction x using Quotient.inductionOn with
  | h p =>
  rw [RegularFormClass.mk_mul_mk, RegularFormPresentation.rankOne_tmul,
    RegularFormClass.anisotropic_mk, RegularFormClass.anisotropic_mk]
  refine forall_congr' fun v => ?_
  rw [presentedForm_lineClass_tmul, mul_eq_zero, or_iff_right a.ne_zero]


/-! ### Pfister classes -/

/-- The Pfister class `⟨⟨a₁, …, aₙ⟩⟩ = ⟨1, a₁⟩ ⊗ ⋯ ⊗ ⟨1, aₙ⟩`. -/
noncomputable def pfisterProduct {n : ℕ} (a : Fin n → Kˣ) : RegularFormClass K :=
  ∏ i, (1 + lineClass (a i))

/-- `⟨⟨a₀, a₁, …, aₙ⟩⟩ = ⟨1, a₀⟩ ⊗ ⟨⟨a₁, …, aₙ⟩⟩`. -/
theorem pfisterProduct_cons {n : ℕ} (a₀ : Kˣ) (a : Fin n → Kˣ) :
    pfisterProduct (Fin.cons a₀ a : Fin (n + 1) → Kˣ) = (1 + lineClass a₀) * pfisterProduct a := by
  simp [pfisterProduct, Fin.prod_univ_succ]

/-- The zero-fold Pfister class is `⟨1⟩`. -/
theorem pfisterProduct_zero (a : Fin 0 → Kˣ) : pfisterProduct a = 1 := by
  simp [pfisterProduct]

/-- Splitting off the first slot of a Pfister class. -/
theorem pfisterProduct_succ {n : ℕ} (a : Fin (n + 1) → Kˣ) :
    pfisterProduct a = (1 + lineClass (a 0)) * pfisterProduct (Fin.tail a) := by
  rw [← pfisterProduct_cons, Fin.cons_self_tail]

/-- A Pfister class represents every square. -/
theorem classRepresents_pfisterProduct_sq {n : ℕ} (a : Fin n → Kˣ) (t : K) :
    ClassRepresents (pfisterProduct a) (t ^ 2) := by
  induction n with
  | zero => rw [pfisterProduct_zero]; exact classRepresents_one_sq t
  | succ n ih =>
    rw [pfisterProduct_succ, add_mul, one_mul]
    simpa using (ih (Fin.tail a)).add (classRepresents_zero (lineClass (a 0) * _))

/-- A Pfister class represents `1`. -/
theorem classRepresents_pfisterProduct_one {n : ℕ} (a : Fin n → Kˣ) :
    ClassRepresents (pfisterProduct a) 1 := by
  simpa using classRepresents_pfisterProduct_sq a 1

/-- **Pfister forms are round**: a unit represented by a Pfister class is a similarity factor
of it. -/
theorem lineClass_mul_pfisterProduct {n : ℕ} (a : Fin n → Kˣ) {d : Kˣ}
    (hd : ClassRepresents (pfisterProduct a) d) :
    lineClass d * pfisterProduct a = pfisterProduct a := by
  induction n generalizing d with
  | zero =>
    rw [pfisterProduct_zero] at hd ⊢
    obtain ⟨t, ht⟩ := classRepresents_one_iff.1 hd
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    have : d = 1 * (Units.mk0 t ht0) ^ 2 := Units.ext (by simp [ht])
    rw [mul_one, this, lineClass_mul_sq, lineClass_one]
  | succ n ih =>
    rw [pfisterProduct_succ] at hd ⊢
    set A := lineClass (a 0)
    set Q := pfisterProduct (Fin.tail a)
    rw [add_mul, one_mul, classRepresents_add_iff] at hd
    obtain ⟨u, v, hu, hv, huv⟩ := hd
    have hv' : ClassRepresents Q ((a 0 : K)⁻¹ * v) := by
      rw [← classRepresents_lineClass_mul_iff (a := a 0)]
      simpa using hv
    by_cases hv0 : (a 0 : K)⁻¹ * v = 0
    · have hu' : u = d := by
        rw [← huv, (mul_eq_zero.1 hv0).resolve_left (by simp), add_zero]
      rw [hu'] at hu
      calc lineClass d * ((1 + A) * Q) = (1 + A) * (lineClass d * Q) := by ring
        _ = (1 + A) * Q := by rw [ih _ hu]
    set W := Units.mk0 _ hv0
    have hW : lineClass W * Q = Q := ih _ (d := W) hv'
    by_cases hu0 : u = 0
    · have hd : d = a 0 * W := Units.ext (by simp [W, ← huv, hu0])
      rw [hd, ← lineClass_mul_lineClass]
      calc A * lineClass W * ((1 + A) * Q) = A * (lineClass W * Q) + A * A * (lineClass W * Q) := by
            ring
        _ = (1 + A) * Q := by rw [hW, lineClass_mul_self]; ring
    set U := Units.mk0 u hu0
    have hU : lineClass U * Q = Q := ih _ (d := U) hu
    have hb : lineClass U + lineClass (a 0 * W) = lineClass d + lineClass (U * (a 0 * W) * d) :=
      lineClass_add_lineClass (x := 1) (y := 1) (by simp [U, W, ← huv])
    simp only [← lineClass_mul_lineClass] at hb
    have h1 : (1 + A) * Q = (lineClass U + A * lineClass W) * Q := by
      rw [add_mul, add_mul, one_mul, mul_assoc, hW, hU]
    have hDD := lineClass_mul_self d
    calc lineClass d * ((1 + A) * Q) =
          lineClass d * ((lineClass d + lineClass U * (A * lineClass W) * lineClass d) * Q) := by
          rw [h1, hb]
      _ = (lineClass d * lineClass d) * Q +
          (lineClass d * lineClass d) * A * (lineClass U * (lineClass W * Q)) := by ring
      _ = (1 + A) * Q := by rw [hDD, hW, hU]; ring

/-- The nonzero values of a Pfister class are closed under multiplication. -/
theorem ClassRepresents.mul_of_pfisterProduct {n : ℕ} {a : Fin n → Kˣ} {x y : K}
    (hx : ClassRepresents (pfisterProduct a) x) (hy : ClassRepresents (pfisterProduct a) y) :
    ClassRepresents (pfisterProduct a) (x * y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using classRepresents_zero _
  rw [← lineClass_mul_pfisterProduct a (d := Units.mk0 x hx0) hx]
  exact classRepresents_lineClass_mul_iff.2 hy


variable (K) in
/-- The statement of Prestel–Delzell, Lemma 3.4.9, for `(n + 1)`-fold Pfister classes whose
distinguished slot is the first one: every unit represented by `⟨⟨a₀, a₁, …, aₙ⟩⟩` is
represented by `⟨1, c₀⟩` for a presentation `⟨⟨c₀, c₁, …, cₙ⟩⟩` of the same class. -/
def PfisterSlotProperty (n : ℕ) : Prop :=
  ∀ (a₀ : Kˣ) (a : Fin n → Kˣ) (b : Kˣ),
    ClassRepresents ((1 + lineClass a₀) * pfisterProduct a) (b : K) →
      ∃ (c₀ : Kˣ) (c : Fin n → Kˣ),
        (1 + lineClass c₀) * pfisterProduct c = (1 + lineClass a₀) * pfisterProduct a ∧
          ClassRepresents (1 + lineClass c₀) (b : K)

/-- The first step of Prestel–Delzell, Lemma 3.4.9: the case `b = c + a₀` with `c` represented
by `⟨⟨a₁, …, aₙ⟩⟩`. -/
theorem pfisterSlotProperty_step {n : ℕ} (ih : ∀ m, n = m + 1 → PfisterSlotProperty K m)
    (a₀ : Kˣ) (a : Fin n → Kˣ) (b : Kˣ) {c : K} (hc : ClassRepresents (pfisterProduct a) c)
    (hb : (b : K) = c + a₀) :
    ∃ (c₀ : Kˣ) (c' : Fin n → Kˣ),
      (1 + lineClass c₀) * pfisterProduct c' = (1 + lineClass a₀) * pfisterProduct a ∧
        ClassRepresents (1 + lineClass c₀) (b : K) := by
  by_cases hsq : ∃ x, c = x ^ 2
  · obtain ⟨x, rfl⟩ := hsq
    exact ⟨a₀, a, rfl, classRepresents_one_add_lineClass_iff.2 ⟨x, 1, by simp [hb]⟩⟩
  cases n with
  | zero =>
    rw [pfisterProduct_zero] at hc
    exact absurd (classRepresents_one_iff.1 hc) hsq
  | succ m =>
  have hc0 : c ≠ 0 := fun h => hsq ⟨0, by simp [h]⟩
  obtain ⟨c₁, c'', heq, hc₁⟩ := ih m rfl (a 0) (Fin.tail a) (Units.mk0 c hc0)
    (by rw [← pfisterProduct_succ]; exact hc)
  obtain ⟨x, y, hxy⟩ := classRepresents_one_add_lineClass_iff.1 hc₁
  have hy0 : y ≠ 0 := fun h => hsq ⟨x, by simpa [h] using hxy⟩
  set c₁' := c₁ * Units.mk0 y hy0 ^ 2
  have hL : lineClass c₁' = lineClass c₁ := lineClass_mul_sq _ _
  have hc' : c = x ^ 2 + c₁' := by
    simp only [Units.val_mk0] at hxy
    simp [c₁', hxy]
  by_cases he : (c₁' : K) + a₀ = 0
  · exact ⟨a₀, a, rfl, classRepresents_one_add_lineClass_iff.2
      ⟨x, 0, by rw [hb, hc']; linear_combination he⟩⟩
  set e := Units.mk0 _ he
  refine ⟨e, Fin.cons (c₁' * a₀) c'', ?_, classRepresents_one_add_lineClass_iff.2
    ⟨x, 1, by rw [hb, hc']; simp [e]; ring⟩⟩
  have hbin : lineClass c₁' + lineClass a₀ = lineClass e + lineClass (c₁' * a₀ * e) :=
    lineClass_add_lineClass (x := 1) (y := 1) (by simp [e])
  simp only [← lineClass_mul_lineClass] at hbin
  rw [pfisterProduct_cons, pfisterProduct_succ a, ← heq, ← hL, ← lineClass_mul_lineClass]
  calc (1 + lineClass e) * ((1 + lineClass c₁' * lineClass a₀) * pfisterProduct c'') =
        (1 + lineClass c₁' * lineClass a₀ +
          (lineClass e + lineClass c₁' * lineClass a₀ * lineClass e)) * pfisterProduct c'' := by
        ring
    _ = (1 + lineClass c₁' * lineClass a₀ + (lineClass c₁' + lineClass a₀)) *
          pfisterProduct c'' := by rw [hbin]
    _ = (1 + lineClass a₀) * ((1 + lineClass c₁') * pfisterProduct c'') := by ring

/-- The inductive step of Prestel–Delzell, Lemma 3.4.9. -/
theorem pfisterSlotProperty_of_forall {n : ℕ} (ih : ∀ m, n = m + 1 → PfisterSlotProperty K m) :
    PfisterSlotProperty K n := by
  intro a₀ a b hb
  rw [add_mul, one_mul, classRepresents_add_iff] at hb
  obtain ⟨u, v, hu, hv, huv⟩ := hb
  have hv' : ClassRepresents (pfisterProduct a) ((a₀ : K)⁻¹ * v) := by
    rw [← classRepresents_lineClass_mul_iff (a := a₀)]
    simpa using hv
  by_cases hv0 : (a₀ : K)⁻¹ * v = 0
  · have hu' : u = b := by rw [← huv, (mul_eq_zero.1 hv0).resolve_left (by simp), add_zero]
    rw [hu'] at hu
    cases n with
    | zero =>
      rw [pfisterProduct_zero] at hu
      obtain ⟨x, hx⟩ := classRepresents_one_iff.1 hu
      exact ⟨a₀, a, rfl, classRepresents_one_add_lineClass_iff.2 ⟨x, 0, by simp [hx]⟩⟩
    | succ m =>
      obtain ⟨c₁, c'', heq, hc₁⟩ := ih m rfl (a 0) (Fin.tail a) b
        (by rw [← pfisterProduct_succ]; exact hu)
      refine ⟨c₁, Fin.cons a₀ c'', ?_, hc₁⟩
      rw [pfisterProduct_cons, pfisterProduct_succ a, ← heq]
      ring
  set W := Units.mk0 _ hv0
  have hW : lineClass W * pfisterProduct a = pfisterProduct a := lineClass_mul_pfisterProduct a hv'
  have hrw : (1 + lineClass (a₀ * W)) * pfisterProduct a =
      (1 + lineClass a₀) * pfisterProduct a := by
    rw [← lineClass_mul_lineClass, add_mul, add_mul, mul_assoc, hW]
  obtain ⟨c₀, c, h1, h2⟩ := pfisterSlotProperty_step ih (a₀ * W) a b hu
    (by simp [W, ← huv])
  exact ⟨c₀, c, h1.trans hrw, h2⟩

/-- **Prestel–Delzell, Lemma 3.4.9.** -/
theorem pfisterSlotProperty (n : ℕ) : PfisterSlotProperty K n := by
  induction n with
  | zero => exact pfisterSlotProperty_of_forall fun m h => absurd h (by omega)
  | succ n ih =>
    exact pfisterSlotProperty_of_forall fun m h => by
      obtain rfl : n = m := by omega
      exact ih


/-- If `p = ⟨⟨a₁, …, aₙ⟩⟩` is anisotropic and `⟨⟨-b, a₁, …, aₙ⟩⟩` is isotropic, then `p`
represents `b`. -/
theorem classRepresents_of_not_anisotropic_pfisterProduct_cons {n : ℕ} {a : Fin n → Kˣ}
    {b : Kˣ} (hp : (pfisterProduct a).Anisotropic)
    (h : ¬ (pfisterProduct (Fin.cons (-b) a : Fin (n + 1) → Kˣ)).Anisotropic) :
    ClassRepresents (pfisterProduct a) b := by
  rw [pfisterProduct_cons, add_mul, one_mul] at h
  rcases exists_of_not_anisotropic_add h with h | h | ⟨c, hc0, hc, hc'⟩
  · exact absurd hp h
  · exact absurd (anisotropic_lineClass_mul_iff.2 hp) h
  have hd : ClassRepresents (pfisterProduct a) (c / b) := by
    rw [← classRepresents_lineClass_mul_iff (a := -b)]
    convert hc' using 1
    field_simp
    simp
  convert hc.mul_of_pfisterProduct hd.inv using 1
  field_simp

/-- **Pfister's argument** (Prestel–Delzell, proof of Theorem 3.4.8). Let `K` be a field in which
`1 + x²` never vanishes and such that every `n`-fold Pfister class represents every element
`1 + x²`. Then the sum of `2ⁿ` squares `⟨⟨1, …, 1⟩⟩` represents every sum of squares. -/
theorem classRepresents_pfisterProduct_one_of_isSumSq {n : ℕ} (hreal : ∀ x : K, 1 + x ^ 2 ≠ 0)
    (htwo : ∀ (c : Fin n → Kˣ) (x : K), ClassRepresents (pfisterProduct c) (1 + x ^ 2))
    {f : K} (hf : IsSumSq f) : ClassRepresents (pfisterProduct fun _ : Fin n => (1 : Kˣ)) f := by
  set p := pfisterProduct fun _ : Fin n => (1 : Kˣ)
  have key (g : K) (hg : ClassRepresents p g) : ClassRepresents p (1 + g) := by
    by_cases hb0 : 1 + g = 0
    · rw [hb0]; exact classRepresents_zero p
    by_cases hp : p.Anisotropic
    swap
    · exact classRepresents_of_not_anisotropic hp _
    set B := Units.mk0 _ hb0
    refine classRepresents_of_not_anisotropic_pfisterProduct_cons (b := B) hp fun hps => ?_
    rw [pfisterProduct_cons] at hps
    -- `2 ⊗ ps` is isotropic, so `ps` represents `-1`
    set p2 := pfisterProduct (Fin.cons (1 : Kˣ) fun _ : Fin n => (1 : Kˣ))
    have hp2 : p2 = (1 + lineClass 1) * p := pfisterProduct_cons _ _
    have hb2 : ClassRepresents p2 B := by
      rw [hp2, add_mul, one_mul, lineClass_one, one_mul]
      exact (classRepresents_pfisterProduct_one _).add hg
    have hround : lineClass B * p2 = p2 := lineClass_mul_pfisterProduct _ hb2
    have h2ps : (1 + lineClass (-B)) * p + (1 + lineClass (-B)) * p =
        p2 + lineClass (-1) * p2 := by
      have hB : -B = -1 * B := by simp
      rw [lineClass_one] at hp2
      rw [hB, ← lineClass_mul_lineClass]
      calc (1 + lineClass (-1) * lineClass B) * p + (1 + lineClass (-1) * lineClass B) * p =
            (1 + 1) * p + lineClass (-1) * (lineClass B * ((1 + 1) * p)) := by ring
        _ = p2 + lineClass (-1) * p2 := by rw [← hp2, hround]
    have hiso : ¬ ((1 + lineClass (-B)) * p + (1 + lineClass (-B)) * p).Anisotropic := by
      rw [h2ps]
      refine not_anisotropic_add_of_classRepresents one_ne_zero
        (classRepresents_pfisterProduct_one _) ?_
      have := classRepresents_lineClass_mul_iff (a := -1) (x := p2) (c := 1)
      simp only [Units.val_neg, Units.val_one, mul_one] at this
      exact this.2 (classRepresents_pfisterProduct_one _)
    have hm1 : ClassRepresents ((1 + lineClass (-B)) * p) (-1) := by
      rcases exists_of_not_anisotropic_add hiso with h | h | ⟨c, hc0, hc, hc'⟩
      · exact absurd hps h
      · exact absurd hps h
      · rw [← pfisterProduct_cons] at hc hc' ⊢
        convert hc'.mul_of_pfisterProduct hc.inv using 1
        field_simp
    -- Lemma 3.4.9 gives `ps = ⟨⟨c₀, c⟩⟩` with `-1 = x² + c₀ y²`
    obtain ⟨c₀, c, heq, hc₀⟩ := pfisterSlotProperty n (-B) _ (-1) (by simpa using hm1)
    obtain ⟨x, y, hxy⟩ := classRepresents_one_add_lineClass_iff.1 hc₀
    refine absurd hps ?_
    rw [← heq, add_mul, one_mul]
    refine not_anisotropic_add_of_classRepresents (hreal x) (htwo c x) ?_
    have : -(1 + x ^ 2) = c₀ * y ^ 2 := by
      simp only [Units.val_neg, Units.val_one] at hxy
      linear_combination hxy
    rw [this]
    exact classRepresents_lineClass_mul_iff.2 (classRepresents_pfisterProduct_sq c y)
  induction hf with
  | zero => exact classRepresents_zero p
  | sq_add a hs ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using ih
    convert (key _ (ih.mul_sq a⁻¹)).mul_sq a using 1
    field_simp


/-- An `n`-fold Pfister class has rank `2ⁿ`. -/
theorem rank_pfisterProduct {n : ℕ} (a : Fin n → Kˣ) : (pfisterProduct a).rank = 2 ^ n := by
  rw [← RegularFormClass.rankHom_apply, pfisterProduct, map_prod]
  simp [RegularFormClass.rankHom_apply]

/-- `⟨⟨1, …, 1⟩⟩` is the class of the sum of `2ⁿ` squares. -/
theorem pfisterProduct_const_one (n : ℕ) :
    pfisterProduct (fun _ : Fin n => (1 : Kˣ)) =
      Quotient.mk (regularFormSetoid K) ⟨2 ^ n, fun _ => 1⟩ := by
  rw [RegularFormClass.mk_const_one]
  simp [pfisterProduct, one_add_one_eq_two]

/-- The Pfister class `⟨⟨1, …, 1⟩⟩` represents exactly the sums of `2ⁿ` squares. -/
theorem classRepresents_pfisterProduct_one_iff {n : ℕ} {f : K} :
    ClassRepresents (pfisterProduct fun _ : Fin n => (1 : Kˣ)) f ↔
      ∃ v : Fin (2 ^ n) → K, f = ∑ i, v i ^ 2 := by
  rw [pfisterProduct_const_one, classRepresents_mk]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, by rw [presentedForm_apply]; simp [_root_.sq]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, by rw [presentedForm_apply]; simp [_root_.sq]⟩

end POLY
