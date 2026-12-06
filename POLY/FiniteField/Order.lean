/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.FiniteField.Irreducible
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The order of a polynomial over a finite field; primitive polynomials

Let `K` be a finite field with `q` elements. For `f ∈ K[X]` with `f(0) ≠ 0` the order
`ord(f)` is the least `e ≥ 1` with `f ∣ x^e - 1`. This file defines the order and primitive
polynomials and states their basic theory (synopsis item 9.5).

A primitive polynomial of degree `m` is the minimal polynomial over `𝔽_q` of a primitive element
of `𝔽_{q^m}`. To keep the definition intrinsic, `POLY.Polynomial.IsPrimitivePolynomial f` says
that `f` is monic and irreducible and that the class of `x` generates the unit group of the
field `K[X]/(f) ≅ 𝔽_{q^m}`; `POLY.Polynomial.isPrimitivePolynomial_iff_exists_minpoly_eq`
recovers the definition of the source in every extension of degree `m`. Mathlib's
`Polynomial.IsPrimitive` (content one) is a different notion.

## Main definitions

* `POLY.Polynomial.order f`: the order of `f`, the least `e ≥ 1` with `f ∣ x^e - 1`, and `0` if
  there is none.
* `POLY.Polynomial.IsPrimitivePolynomial f`: `f` is a primitive polynomial over `K`.

## Main results

* `POLY.Polynomial.exists_dvd_X_pow_sub_one`: if `deg f = m ≥ 1` and `f(0) ≠ 0`, then
  `f ∣ x^e - 1` for some `1 ≤ e ≤ q^m - 1`.
* `POLY.Polynomial.dvd_X_pow_sub_one_iff_order_dvd`: `f ∣ x^c - 1 ↔ ord(f) ∣ c`.
* `POLY.Polynomial.order_eq_orderOf_of_aeval_eq_zero`: for irreducible `f`, `ord(f)` is the
  multiplicative order of any root; hence `ord(f) ∣ q^m - 1`
  (`POLY.Polynomial.order_dvd_card_pow_sub_one`) and `m = ord_e(q)` for `e = ord(f)`
  (`POLY.Polynomial.natDegree_eq_orderOf_card`).
* `POLY.Polynomial.card_filter_order_eq`: for `e ≥ 1` prime to `q` there are `φ(e)/m` monic
  irreducible polynomials of degree `m` and order `e` if `m = ord_e(q)`, and none otherwise.
* `POLY.Polynomial.isPrimitivePolynomial_iff_order_eq`: `f` of degree `m ≥ 1` is primitive if
  and only if it is monic, `f(0) ≠ 0` and `ord(f) = q^m - 1`.
* `POLY.Polynomial.card_isPrimitivePolynomial`: there are `φ(q^m - 1)/m` primitive polynomials
  of degree `m ≥ 1`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Lemma 3.1, Definition 3.2, Theorem 3.3 and
  Corollary 3.4, p. 84, Theorem 3.5 and Lemma 3.6, p. 85, and Definition 3.15 and
  Theorem 3.16, p. 89.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K]

/-- The **order** of a polynomial `f` over a finite field: the least positive integer `e` with
`f ∣ x^e - 1`, and `0` if there is none (for instance when `f(0) = 0`, or `f = 0`).
See Lidl–Niederreiter, *Finite Fields*, Definition 3.2, p. 84. -/
noncomputable def order (f : K[X]) : ℕ :=
  sInf {e : ℕ | 0 < e ∧ f ∣ X ^ e - 1}

/-- Defining property of the order: `order f` is the infimum of the positive `e` with
`f ∣ x^e - 1`. -/
theorem order_def (f : K[X]) : order f = sInf {e : ℕ | 0 < e ∧ f ∣ X ^ e - 1} := by
  rw [order]

/-- If `f` divides some `x^e - 1` with `e ≥ 1`, then `f` divides `x^{order f} - 1` and the
order is positive. -/
theorem order_pos_and_dvd {f : K[X]} {e : ℕ} (he : 0 < e) (hf : f ∣ X ^ e - 1) :
    0 < order f ∧ f ∣ X ^ order f - 1 :=
  Nat.sInf_mem (s := {e : ℕ | 0 < e ∧ f ∣ X ^ e - 1}) ⟨e, he, hf⟩

/-- The order is at most every positive `e` with `f ∣ x^e - 1`. -/
theorem order_le {f : K[X]} {e : ℕ} (he : 0 < e) (hf : f ∣ X ^ e - 1) : order f ≤ e :=
  Nat.sInf_le ⟨he, hf⟩

variable [Fintype K]

/-- **Existence of the order**: if `f` has degree `m ≥ 1` and `f(0) ≠ 0`, then `f ∣ x^e - 1`
for some `e` with `1 ≤ e ≤ q^m - 1`. See Lidl–Niederreiter, *Finite Fields*, Lemma 3.1,
p. 84. -/
theorem exists_dvd_X_pow_sub_one {f : K[X]} (hm : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0) :
    ∃ e, 0 < e ∧ e ≤ Fintype.card K ^ f.natDegree - 1 ∧ f ∣ X ^ e - 1 := by
  sorry

/-- If `f` has degree `m ≥ 1` and `f(0) ≠ 0`, then `1 ≤ ord(f) ≤ q^m - 1`. -/
theorem order_pos_and_le {f : K[X]} (hm : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0) :
    0 < order f ∧ order f ≤ Fintype.card K ^ f.natDegree - 1 := by
  obtain ⟨e, he, hle, hf⟩ := exists_dvd_X_pow_sub_one hm h0
  exact ⟨(order_pos_and_dvd he hf).1, (order_le he hf).trans hle⟩

/-- **Divisibility by `x^c - 1`**: if `f` has degree `m ≥ 1` and `f(0) ≠ 0`, then
`f ∣ x^c - 1` if and only if `ord(f) ∣ c`. See Lidl–Niederreiter, *Finite Fields*, Lemma 3.6,
p. 85. -/
theorem dvd_X_pow_sub_one_iff_order_dvd {f : K[X]} (hm : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0)
    (c : ℕ) : f ∣ X ^ c - 1 ↔ order f ∣ c := by
  sorry

/-- **Order of an irreducible polynomial**: if `f` is irreducible with `f(0) ≠ 0`, then
`ord(f)` equals the multiplicative order of any root of `f` in any extension field.
See Lidl–Niederreiter, *Finite Fields*, Theorem 3.3, p. 84. -/
theorem order_eq_orderOf_of_aeval_eq_zero {f : K[X]} (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0)
    {L : Type*} [Field L] [Algebra K L] {α : L} (hα : aeval α f = 0) :
    order f = orderOf α := by
  sorry

/-- The order of an irreducible polynomial of degree `m` with `f(0) ≠ 0` divides `q^m - 1`.
See Lidl–Niederreiter, *Finite Fields*, Corollary 3.4, p. 84. -/
theorem order_dvd_card_pow_sub_one {f : K[X]} (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) :
    order f ∣ Fintype.card K ^ f.natDegree - 1 := by
  sorry

/-- The degree `m` of an irreducible polynomial `f` with `f(0) ≠ 0` is the multiplicative order
`ord_e(q)` of `q` modulo `e = ord(f)`. See Lidl–Niederreiter, *Finite Fields*, Theorem 3.5,
p. 85. -/
theorem natDegree_eq_orderOf_card {f : K[X]} (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) :
    f.natDegree = orderOf (Fintype.card K : ZMod (order f)) := by
  sorry

open scoped Classical in
/-- **Number of irreducible polynomials of given order**: let `e ≥ 1` be prime to `q` and
`m ≥ 1`. The number of monic irreducible polynomials `f` of degree `m` with `f(0) ≠ 0` and
order `e` is `φ(e)/m` if `m = ord_e(q)` and `0` otherwise. See Lidl–Niederreiter,
*Finite Fields*, Theorem 3.5, p. 85. -/
theorem card_filter_order_eq {e m : ℕ} (he : 0 < e) (hcop : Nat.Coprime e (Fintype.card K))
    (hm : 0 < m) :
    {f ∈ monicIrreducibleOfDegree K m | f.coeff 0 ≠ 0 ∧ order f = e}.card =
      if m = orderOf (Fintype.card K : ZMod e) then e.totient / m else 0 := by
  sorry

/-- A polynomial `f` over a finite field `K` is a **primitive polynomial** if it is monic and
irreducible and the class of `x` in the field `K[X]/(f)` (with `q^m` elements, `m = deg f`)
generates its multiplicative group, that is, has order `q^m - 1`. Equivalently (see
`POLY.Polynomial.isPrimitivePolynomial_iff_exists_minpoly_eq`), `f` is the minimal polynomial of
a primitive element of `𝔽_{q^m}`. See Lidl–Niederreiter, *Finite Fields*, Definition 3.15,
p. 89. -/
def IsPrimitivePolynomial (f : K[X]) : Prop :=
  f.Monic ∧ Irreducible f ∧ orderOf (AdjoinRoot.root f) = Fintype.card K ^ f.natDegree - 1

/-- Unfolding `POLY.Polynomial.IsPrimitivePolynomial`. -/
theorem isPrimitivePolynomial_iff {f : K[X]} :
    IsPrimitivePolynomial f ↔ f.Monic ∧ Irreducible f ∧
      orderOf (AdjoinRoot.root f) = Fintype.card K ^ f.natDegree - 1 := by
  rw [IsPrimitivePolynomial]

/-- **Primitive polynomials as minimal polynomials**: let `L` be an extension of the finite
field `K` of degree `m = deg f ≥ 1`. Then `f` is a primitive polynomial if and only if it is the
minimal polynomial over `K` of a generator of `Lˣ`, an element of order `|L| - 1`.
See Lidl–Niederreiter, *Finite Fields*, Definition 3.15, p. 89. -/
theorem isPrimitivePolynomial_iff_exists_minpoly_eq {f : K[X]} (hm : 1 ≤ f.natDegree)
    (L : Type*) [Field L] [Fintype L] [Algebra K L] (hL : Module.finrank K L = f.natDegree) :
    IsPrimitivePolynomial f ↔ ∃ α : L, orderOf α = Fintype.card L - 1 ∧ minpoly K α = f := by
  sorry

/-- **Characterization of primitive polynomials**: a polynomial `f` of degree `m ≥ 1` over
`𝔽_q` is primitive if and only if it is monic, `f(0) ≠ 0` and `ord(f) = q^m - 1`.
See Lidl–Niederreiter, *Finite Fields*, Theorem 3.16, p. 89. -/
theorem isPrimitivePolynomial_iff_order_eq {f : K[X]} (hm : 1 ≤ f.natDegree) :
    IsPrimitivePolynomial f ↔
      f.Monic ∧ f.coeff 0 ≠ 0 ∧ order f = Fintype.card K ^ f.natDegree - 1 := by
  sorry

open scoped Classical in
/-- **Number of primitive polynomials**: for `m ≥ 1` there are exactly `φ(q^m - 1)/m` primitive
polynomials of degree `m` over `𝔽_q`. See Lidl–Niederreiter, *Finite Fields*, Theorem 3.5,
p. 85, with `e = q^m - 1`. -/
theorem card_isPrimitivePolynomial {m : ℕ} (hm : 0 < m) :
    {f ∈ monicIrreducibleOfDegree K m | IsPrimitivePolynomial f}.card =
      (Fintype.card K ^ m - 1).totient / m := by
  sorry

end Polynomial

end POLY
