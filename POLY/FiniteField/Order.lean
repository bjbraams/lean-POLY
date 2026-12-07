/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.FiniteField.Irreducible
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Fintype
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.Finite.MinpolyOrbit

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

* `POLY.Polynomial.order_eq_orderOf_root`: `ord(f)` is the multiplicative order of the class of
  `x` in `K[X]/(f)`; most statements below are proved through this description.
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

The count of polynomials of given order counts the primitive `e`-th roots of unity in an extension
of degree `m`, built from TauCeti's `TauCeti.exists_monic_irreducible_natDegree_eq`, by their
minimal polynomials; each minimal polynomial has `m` roots there by TauCeti's description of the
Frobenius orbits (`TauCeti.FiniteField.orbit_eq_rootSet_minpoly`,
`TauCeti.FiniteField.natCard_orbit_eq_natDegree_minpoly`).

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

/-- `f ∣ x^e - 1` if and only if the class of `x` in `K[X]/(f)` satisfies `x^e = 1`. -/
theorem dvd_X_pow_sub_one_iff_root_pow_eq_one (f : K[X]) (e : ℕ) :
    f ∣ X ^ e - 1 ↔ AdjoinRoot.root f ^ e = 1 := by
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero]

/-- The order of `f` is the multiplicative order of the class of `x` in `K[X]/(f)` (both are `0`
when there is no `e ≥ 1` with `f ∣ x^e - 1`). -/
theorem order_eq_orderOf_root (f : K[X]) : order f = orderOf (AdjoinRoot.root f) := by
  by_cases h : IsOfFinOrder (AdjoinRoot.root f)
  · have hpos := h.orderOf_pos
    have h1 := (dvd_X_pow_sub_one_iff_root_pow_eq_one f _).mpr (pow_orderOf_eq_one _)
    obtain ⟨ho, hd⟩ := order_pos_and_dvd hpos h1
    exact le_antisymm (order_le hpos h1)
      (orderOf_le_of_pow_eq_one ho ((dvd_X_pow_sub_one_iff_root_pow_eq_one f _).mp hd))
  · rw [orderOf_eq_zero_iff.mpr h, order_def, Nat.sInf_eq_zero]
    refine Or.inr (Set.eq_empty_of_forall_notMem fun e ⟨he, hd⟩ ↦ h ?_)
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨e, he, (dvd_X_pow_sub_one_iff_root_pow_eq_one f e).mp hd⟩

/-- If `f(0) ≠ 0`, the class of `x` is a unit of `K[X]/(f)`: `x · g(x) = -f(0)` where
`f = x g + f(0)`. -/
theorem isUnit_root_of_coeff_zero_ne_zero {f : K[X]} (h0 : f.coeff 0 ≠ 0) :
    IsUnit (AdjoinRoot.root f) := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  have h : AdjoinRoot.root f * AdjoinRoot.mk f g = - AdjoinRoot.of f (f.coeff 0) := by
    have := congrArg (AdjoinRoot.mk f) hg
    rw [map_sub, AdjoinRoot.mk_self, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
    rw [← this, zero_sub]
  refine isUnit_of_mul_isUnit_left (y := AdjoinRoot.mk f g) ?_
  rw [h]
  exact ((isUnit_iff_ne_zero.mpr h0).map (AdjoinRoot.of f)).neg

/-- If `f ∣ x^e - 1` for some `e ≥ 1`, then `f(0) ≠ 0`. -/
theorem coeff_zero_ne_zero_of_dvd_X_pow_sub_one {f : K[X]} {e : ℕ} (he : 0 < e)
    (h : f ∣ X ^ e - 1) : f.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := h
  have := congrArg (eval 0) hg
  rw [eval_mul, ← coeff_zero_eq_eval_zero f, h0, zero_mul, eval_sub, eval_pow, eval_X,
    zero_pow he.ne', eval_one, zero_sub, neg_eq_zero] at this
  exact one_ne_zero this

variable [Fintype K]

/-- For `f ≠ 0` over a finite field, the ring `K[X]/(f)` is finite. -/
theorem finite_adjoinRoot {f : K[X]} (hf : f ≠ 0) : Finite (AdjoinRoot f) :=
  have : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  Module.finite_of_finite K

/-- For `f ≠ 0` over `𝔽_q`, the ring `K[X]/(f)` has `q^{deg f}` elements. -/
private theorem natCard_adjoinRoot {f : K[X]} (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = Fintype.card K ^ f.natDegree := by
  have : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim, Nat.card_eq_fintype_card]

/-- **Existence of the order**: if `f` has degree `m ≥ 1` and `f(0) ≠ 0`, then `f ∣ x^e - 1`
for some `e` with `1 ≤ e ≤ q^m - 1`. See Lidl–Niederreiter, *Finite Fields*, Lemma 3.1,
p. 84. -/
theorem exists_dvd_X_pow_sub_one {f : K[X]} (hm : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0) :
    ∃ e, 0 < e ∧ e ≤ Fintype.card K ^ f.natDegree - 1 ∧ f ∣ X ^ e - 1 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hm
  have := finite_adjoinRoot hf
  have : Nontrivial (AdjoinRoot f) :=
    AdjoinRoot.nontrivial f (natDegree_pos_iff_degree_pos.mp hm).ne'
  set u := (isUnit_root_of_coeff_zero_ne_zero h0).unit
  refine ⟨orderOf u, orderOf_pos u, ?_, ?_⟩
  · rw [← natCard_adjoinRoot hf]
    exact (orderOf_le_card).trans (Nat.le_sub_one_of_lt (natCard_units_lt _))
  · rw [dvd_X_pow_sub_one_iff_root_pow_eq_one,
      ← IsUnit.unit_spec (isUnit_root_of_coeff_zero_ne_zero h0),
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

/-- If `f` has degree `m ≥ 1` and `f(0) ≠ 0`, then `1 ≤ ord(f) ≤ q^m - 1`. -/
theorem order_pos_and_le {f : K[X]} (hm : 1 ≤ f.natDegree) (h0 : f.coeff 0 ≠ 0) :
    0 < order f ∧ order f ≤ Fintype.card K ^ f.natDegree - 1 := by
  obtain ⟨e, he, hle, hf⟩ := exists_dvd_X_pow_sub_one hm h0
  exact ⟨(order_pos_and_dvd he hf).1, (order_le he hf).trans hle⟩

omit [Fintype K] in
/-- **Divisibility by `x^c - 1`**: `f ∣ x^c - 1` if and only if `ord(f) ∣ c`. The source
assumes `deg f ≥ 1` and `f(0) ≠ 0`; the statement holds for every `f` over every field, with the
convention `ord(f) = 0` when `f` divides no `x^e - 1`, `e ≥ 1`. See Lidl–Niederreiter,
*Finite Fields*, Lemma 3.6, p. 85. -/
theorem dvd_X_pow_sub_one_iff_order_dvd {f : K[X]} (c : ℕ) :
    f ∣ X ^ c - 1 ↔ order f ∣ c := by
  rw [dvd_X_pow_sub_one_iff_root_pow_eq_one, order_eq_orderOf_root, orderOf_dvd_iff_pow_eq_one]

omit [Fintype K] in
/-- **Order of an irreducible polynomial**: if `f` is irreducible, then `ord(f)` equals the
multiplicative order of any root of `f` in any extension field. The source assumes `f(0) ≠ 0`;
for `f` associated with `x` both sides are `0`. See Lidl–Niederreiter, *Finite Fields*,
Theorem 3.3, p. 84. -/
theorem order_eq_orderOf_of_aeval_eq_zero {f : K[X]} (hf : Irreducible f)
    {L : Type*} [Field L] [Algebra K L] {α : L} (hα : aeval α f = 0) :
    order f = orderOf α := by
  rw [order_eq_orderOf_root, orderOf_eq_orderOf_iff]
  intro n
  rw [← dvd_X_pow_sub_one_iff_root_pow_eq_one, ← hf.dvd_iff_aeval_eq_zero hα, map_sub, map_pow,
    aeval_X, map_one, sub_eq_zero]

/-- The order of an irreducible polynomial of degree `m` with `f(0) ≠ 0` divides `q^m - 1`.
See Lidl–Niederreiter, *Finite Fields*, Corollary 3.4, p. 84. -/
theorem order_dvd_card_pow_sub_one {f : K[X]} (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) :
    order f ∣ Fintype.card K ^ f.natDegree - 1 := by
  have := Fact.mk hf
  have := finite_adjoinRoot hf.ne_zero
  have := Fintype.ofFinite (AdjoinRoot f)
  rw [order_eq_orderOf_root, ← natCard_adjoinRoot hf.ne_zero, Nat.card_eq_fintype_card]
  exact orderOf_dvd_of_pow_eq_one
    (FiniteField.pow_card_sub_one_eq_one _ (isUnit_root_of_coeff_zero_ne_zero h0).ne_zero)

/-- For `q ≥ 1`, `q^n = 1` in `ZMod e` if and only if `e ∣ q^n - 1`. -/
theorem natCast_pow_eq_one_iff {e q n : ℕ} (hq : 0 < q) :
    (q : ZMod e) ^ n = 1 ↔ e ∣ q ^ n - 1 := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
  rw [← Nat.cast_pow, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_one, sub_eq_zero]

/-- The degree `m` of an irreducible polynomial `f` with `f(0) ≠ 0` is the multiplicative order
`ord_e(q)` of `q` modulo `e = ord(f)`. See Lidl–Niederreiter, *Finite Fields*, Theorem 3.5,
p. 85. -/
theorem natDegree_eq_orderOf_card {f : K[X]} (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) :
    f.natDegree = orderOf (Fintype.card K : ZMod (order f)) := by
  have := Fact.mk hf
  have := finite_adjoinRoot hf.ne_zero
  set α := AdjoinRoot.root f
  have hα : α ≠ 0 := (isUnit_root_of_coeff_zero_ne_zero h0).ne_zero
  have hfin : Module.finrank K (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  rw [← hfin, ← FiniteField.orderOf_frobeniusAlgHom K, orderOf_eq_orderOf_iff]
  intro n
  have key : α ^ (Fintype.card K ^ n - 1) = 1 ↔ α ^ Fintype.card K ^ n = α := by
    rw [pow_sub₀ α hα (Nat.one_le_pow _ _ Fintype.card_pos), pow_one, mul_inv_eq_one₀ hα]
  rw [natCast_pow_eq_one_iff Fintype.card_pos, order_eq_orderOf_root,
    orderOf_dvd_iff_pow_eq_one, key]
  constructor
  · intro h
    simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
      AlgHom.one_apply] using DFunLike.congr_fun h α
  · intro h
    refine AdjoinRoot.algHom_ext ?_
    simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
      AlgHom.one_apply] using h

/-- Let `E` be a finite field containing `𝔽_q` and `f` monic irreducible over `𝔽_q` with
`deg f ∣ [E : 𝔽_q]`. Then `f` has exactly `deg f` roots in `E`. -/
theorem natCard_rootSet_of_natDegree_dvd_finrank {E : Type*} [Field E] [Fintype E]
    [Algebra K E] {f : K[X]} (hfm : f.Monic) (hfi : Irreducible f)
    (hfE : f.natDegree ∣ Module.finrank K E) :
    Nat.card (f.rootSet E) = f.natDegree := by
  have := Fact.mk hfi
  have hfin : Module.finrank K (AdjoinRoot f) = f.natDegree := by
    rw [(AdjoinRoot.powerBasis hfi.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := AdjoinRoot f)
    (L := E) (by rwa [hfin])
  have hx : minpoly K (φ (AdjoinRoot.root f)) = f := by
    refine (minpoly.eq_of_irreducible_of_monic hfi ?_ hfm).symm
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have : Module.Finite K E := .of_finite
  rw [← hx, ← TauCeti.FiniteField.orbit_eq_rootSet_minpoly,
    TauCeti.FiniteField.natCard_orbit_eq_natDegree_minpoly]

open scoped Classical in
/-- If `m = ord_e(q)`, the minimal polynomial over `𝔽_q` of a primitive `e`-th root of unity
`α` in a finite extension is monic irreducible of degree `m`, with `f(0) ≠ 0` and order `e`. -/
theorem minpoly_mem_filter_order_eq {E : Type*} [Field E] [Fintype E] [Algebra K E]
    {e m : ℕ} (he : 0 < e) (hmd : m = orderOf (Fintype.card K : ZMod e)) {α : E}
    (hα : IsPrimitiveRoot α e) :
    minpoly K α ∈ {f ∈ monicIrreducibleOfDegree K m | f.coeff 0 ≠ 0 ∧ order f = e} := by
  have : Module.Finite K E := .of_finite
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hi := minpoly.irreducible hint
  have ho : order (minpoly K α) = e := by
    rw [order_eq_orderOf_of_aeval_eq_zero hi (minpoly.aeval K α), ← hα.eq_orderOf]
  have h0 : (minpoly K α).coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd_X_pow_sub_one he
    ((order_pos_and_dvd he ((dvd_X_pow_sub_one_iff_order_dvd e).mpr (ho ▸ dvd_rfl))).2.trans
      (by rw [ho]))
  refine Finset.mem_filter.mpr ⟨mem_monicIrreducibleOfDegree.mpr ⟨minpoly.monic hint, hi, ?_⟩,
    h0, ho⟩
  rw [natDegree_eq_orderOf_card hi h0, ho, hmd]

open scoped Classical in
/-- **Number of irreducible polynomials of given order**: let `e ≥ 1` be prime to `q` and
`m ≥ 1`. The number of monic irreducible polynomials `f` of degree `m` with `f(0) ≠ 0` and
order `e` is `φ(e)/m` if `m = ord_e(q)` and `0` otherwise. See Lidl–Niederreiter,
*Finite Fields*, Theorem 3.5, p. 85. -/
theorem card_filter_order_eq {e m : ℕ} (he : 0 < e) (hcop : Nat.Coprime e (Fintype.card K))
    (hm : 0 < m) :
    {f ∈ monicIrreducibleOfDegree K m | f.coeff 0 ≠ 0 ∧ order f = e}.card =
      if m = orderOf (Fintype.card K : ZMod e) then e.totient / m else 0 := by
  split_ifs with hmd
  swap
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro f hf ⟨h0, rfl⟩
    rw [mem_monicIrreducibleOfDegree] at hf
    exact hmd (hf.2.2 ▸ natDegree_eq_orderOf_card hf.2.1 h0)
  obtain ⟨g, hgm, hgi, hgd⟩ := TauCeti.exists_monic_irreducible_natDegree_eq K m hm
  have := Fact.mk hgi
  have := finite_adjoinRoot hgi.ne_zero
  have := Fintype.ofFinite (AdjoinRoot g)
  have hfinE : Module.finrank K (AdjoinRoot g) = m := by
    rw [(AdjoinRoot.powerBasis hgi.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hgd]
  have hcardE : Fintype.card (AdjoinRoot g) = Fintype.card K ^ m := by
    rw [Module.card_eq_pow_finrank (K := K), hfinE]
  have hdvd : e ∣ Fintype.card (AdjoinRoot g)ˣ := by
    rw [Fintype.card_units, hcardE, ← natCast_pow_eq_one_iff Fintype.card_pos, hmd]
    exact pow_orderOf_eq_one _
  obtain ⟨u, hu⟩ : ∃ u : (AdjoinRoot g)ˣ, orderOf u = e := by
    have h := IsCyclic.card_orderOf_eq_totient hdvd
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (h ▸ Nat.totient_pos.mpr he)
    exact ⟨u, (Finset.mem_filter.mp hu).2⟩
  have hprim : IsPrimitiveRoot (u : AdjoinRoot g) e := by
    rw [← hu, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  have hmaps : Set.MapsTo (minpoly K) (↑(primitiveRoots e (AdjoinRoot g)) : Set (AdjoinRoot g))
      (({f ∈ monicIrreducibleOfDegree K m | f.coeff 0 ≠ 0 ∧ order f = e} : Finset K[X]) :
        Set K[X]) := by
    intro α hα
    rw [Finset.mem_coe, mem_primitiveRoots he] at hα
    exact minpoly_mem_filter_order_eq he hmd hα
  have hfib : ∀ f ∈ {f ∈ monicIrreducibleOfDegree K m | f.coeff 0 ≠ 0 ∧ order f = e},
      {α ∈ primitiveRoots e (AdjoinRoot g) | minpoly K α = f}.card = m := by
    intro f hf
    obtain ⟨hf, -, ho⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfm, hfi, hfd⟩ := mem_monicIrreducibleOfDegree.mp hf
    have hset : (({α ∈ primitiveRoots e (AdjoinRoot g) | minpoly K α = f} : Finset _) :
        Set (AdjoinRoot g)) = f.rootSet (AdjoinRoot g) := by
      ext α
      simp only [Finset.coe_filter, mem_primitiveRoots he, Set.mem_ofPred_eq,
        mem_rootSet_of_ne hfi.ne_zero]
      constructor
      · rintro ⟨-, rfl⟩
        exact minpoly.aeval K α
      · intro hα
        refine ⟨?_, (minpoly.eq_of_irreducible_of_monic hfi hα hfm).symm⟩
        rw [← ho, order_eq_orderOf_of_aeval_eq_zero hfi hα]
        exact IsPrimitiveRoot.orderOf α
    rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq,
      natCard_rootSet_of_natDegree_dvd_finrank hfm hfi (by rw [hfd, hfinE]), hfd]
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hprim.card_primitiveRoots] at h
  rw [h, Nat.mul_div_cancel _ hm]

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
field `K` of degree `m = deg f` (so `m ≥ 1`). Then `f` is a primitive polynomial if and only
if it is the minimal polynomial over `K` of a generator of `Lˣ`, an element of order `|L| - 1`.
See Lidl–Niederreiter, *Finite Fields*, Definition 3.15, p. 89. -/
theorem isPrimitivePolynomial_iff_exists_minpoly_eq {f : K[X]}
    (L : Type*) [Field L] [Fintype L] [Algebra K L] (hL : Module.finrank K L = f.natDegree) :
    IsPrimitivePolynomial f ↔ ∃ α : L, orderOf α = Fintype.card L - 1 ∧ minpoly K α = f := by
  have hcardL : Fintype.card L = Fintype.card K ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := K), hL]
  rw [isPrimitivePolynomial_iff, hcardL]
  constructor
  · rintro ⟨hmon, hi, ho⟩
    have := Fact.mk hi
    have hfin : Module.finrank K (AdjoinRoot f) = f.natDegree := by
      rw [(AdjoinRoot.powerBasis hi.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := AdjoinRoot f)
      (L := L) (by rw [hfin, hL])
    refine ⟨φ (AdjoinRoot.root f), ?_, ?_⟩
    · rw [← ho]
      exact orderOf_injective φ.toMonoidHom φ.injective _
    · refine (minpoly.eq_of_irreducible_of_monic hi ?_ hmon).symm
      rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  · rintro ⟨α, ho, hmin⟩
    have : Module.Finite K L := .of_finite
    have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
    have hi : Irreducible f := hmin ▸ minpoly.irreducible hint
    refine ⟨hmin ▸ minpoly.monic hint, hi, ?_⟩
    rw [← order_eq_orderOf_root,
      order_eq_orderOf_of_aeval_eq_zero hi (hmin ▸ minpoly.aeval K α), ho]

/-- **Characterization of primitive polynomials**: a polynomial `f` of degree `m ≥ 1` over
`𝔽_q` is primitive if and only if it is monic, `f(0) ≠ 0` and `ord(f) = q^m - 1`.
See Lidl–Niederreiter, *Finite Fields*, Theorem 3.16, p. 89. -/
theorem isPrimitivePolynomial_iff_order_eq {f : K[X]} (hm : 1 ≤ f.natDegree) :
    IsPrimitivePolynomial f ↔
      f.Monic ∧ f.coeff 0 ≠ 0 ∧ order f = Fintype.card K ^ f.natDegree - 1 := by
  have hq : 2 ≤ Fintype.card K ^ f.natDegree :=
    Nat.one_lt_pow (by lia) Fintype.one_lt_card
  rw [isPrimitivePolynomial_iff, order_eq_orderOf_root]
  constructor
  · rintro ⟨hmon, hi, ho⟩
    refine ⟨hmon, fun h0 ↦ ?_, ho⟩
    have hXf : f ∣ X := (irreducible_X.associated_of_dvd hi (X_dvd_iff.mpr h0)).symm.dvd
    have hr : AdjoinRoot.root f = 0 := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero]
      exact hXf
    have := Fact.mk hi
    rw [hr, orderOf_eq_zero_iff'.mpr fun n hn ↦ by rw [zero_pow hn.ne']; exact zero_ne_one]
      at ho
    lia
  · rintro ⟨hmon, h0, ho⟩
    refine ⟨hmon, ?_, ho⟩
    classical
    have hf0 : f ≠ 0 := hmon.ne_zero
    have := finite_adjoinRoot hf0
    have := Fintype.ofFinite (AdjoinRoot f)
    have : Nontrivial (AdjoinRoot f) :=
      AdjoinRoot.nontrivial f (natDegree_pos_iff_degree_pos.mp hm).ne'
    have hcardR := natCard_adjoinRoot hf0
    rw [Nat.card_eq_fintype_card] at hcardR
    have hcard : Fintype.card (AdjoinRoot f)ˣ = Fintype.card (AdjoinRoot f) - 1 := by
      have h1 := card_units_lt (AdjoinRoot f)
      have h2 : orderOf (isUnit_root_of_coeff_zero_ne_zero h0).unit ≤
          Fintype.card (AdjoinRoot f)ˣ :=
        orderOf_le_card_univ
      rw [← orderOf_units, IsUnit.unit_spec, ho] at h2
      lia
    have hunit : ∀ a : AdjoinRoot f, a ≠ 0 → IsUnit a := by
      have hsub : Finset.univ.map ⟨Units.val, Units.val_injective⟩ ⊆
          Finset.univ.erase (0 : AdjoinRoot f) := fun a ha ↦ by
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp ha
        exact Finset.mem_erase.mpr ⟨v.ne_zero, Finset.mem_univ _⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_map, Finset.card_univ,
          Finset.card_univ, hcard])
      intro a ha
      have hmem : a ∈ Finset.univ.map ⟨Units.val, Units.val_injective⟩ :=
        heq ▸ Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hmem
      exact v.isUnit
    have hfield : IsField (AdjoinRoot f) :=
      ⟨exists_pair_ne _, mul_comm, fun ha ↦ (hunit _ ha).exists_right_inv⟩
    exact ((Ideal.span_singleton_prime hf0).mp
      (Ideal.Quotient.maximal_of_isField _ hfield).isPrime).irreducible

/-- For `q > 1` and `m ≥ 1`, the multiplicative order of `q` modulo `q^m - 1` is `m`. -/
theorem orderOf_natCast_zmod_pow_sub_one {q m : ℕ} (hq : 1 < q) (hm : 0 < m) :
    orderOf (q : ZMod (q ^ m - 1)) = m := by
  have hlt : ∀ k, k < m → q ^ k < q ^ m := fun k hk ↦ Nat.pow_lt_pow_right hq hk
  rw [orderOf_eq_iff hm]
  refine ⟨(natCast_pow_eq_one_iff (by lia)).mpr dvd_rfl, fun k hk hk0 h ↦ ?_⟩
  rw [natCast_pow_eq_one_iff (by lia)] at h
  have h1 : 1 < q ^ k := Nat.one_lt_pow hk0.ne' hq
  have := Nat.le_of_dvd (by lia) h
  have := hlt k hk
  lia

open scoped Classical in
/-- **Number of primitive polynomials**: for `m ≥ 1` there are exactly `φ(q^m - 1)/m` primitive
polynomials of degree `m` over `𝔽_q`. See Lidl–Niederreiter, *Finite Fields*, Theorem 3.5,
p. 85, with `e = q^m - 1`. -/
theorem card_isPrimitivePolynomial {m : ℕ} (hm : 0 < m) :
    {f ∈ monicIrreducibleOfDegree K m | IsPrimitivePolynomial f}.card =
      (Fintype.card K ^ m - 1).totient / m := by
  have hq := Fintype.one_lt_card (α := K)
  have hqm : 1 < Fintype.card K ^ m := Nat.one_lt_pow hm.ne' hq
  have hfilt : {f ∈ monicIrreducibleOfDegree K m | IsPrimitivePolynomial f} =
      {f ∈ monicIrreducibleOfDegree K m |
        f.coeff 0 ≠ 0 ∧ order f = Fintype.card K ^ m - 1} := by
    refine Finset.filter_congr fun f hf ↦ ?_
    obtain ⟨hfm, -, hfd⟩ := mem_monicIrreducibleOfDegree.mp hf
    rw [isPrimitivePolynomial_iff_order_eq (by lia), hfd]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfm, h⟩⟩
  have hcop : Nat.Coprime (Fintype.card K ^ m - 1) (Fintype.card K) := by
    have h : Nat.Coprime (Fintype.card K ^ m - 1) (1 + (Fintype.card K ^ m - 1)) :=
      Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
    rw [show 1 + (Fintype.card K ^ m - 1) = Fintype.card K ^ m by lia] at h
    exact h.coprime_dvd_right (dvd_pow_self _ hm.ne')
  rw [hfilt, card_filter_order_eq (by lia) hcop hm,
    orderOf_natCast_zmod_pow_sub_one hq hm]
  simp only [↓reduceIte]

end Polynomial

end POLY
