/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildCount
public import POLY.Composition.RittWildPower

/-!
# The genus count for `G(y) = H(x)` without power fibres

Let `L` be algebraically closed and `G ∘ A = H ∘ B` with `deg G = deg B = m`,
`deg A = deg H = n` coprime and `G' ≠ 0 ≠ H'` (`POLY.Polynomial.RittEquation`). The curve
`G(y) = H(x)` is parametrized by `t ↦ (B(t), A(t))`, and Schinzel's genus count (Lemma 10 and
the first half of the proof of Lemma 11, pp. 33–37) becomes a count of the roots of `B'`.

For `y` let `r(y)` be the multiplicity of `y` as a root of `G - G(y)`, and for `x` let `s(x)` be
that of `x` in `H - H(x)`. At a point `t` over `(x, y)`, the multiplicity of `t` as a root of
`B'` is at least `e_B(t) - 1`; when `char L ∣ r(y)` and `char L ∤ s(x)` the relation
`G'(A) A' = H'(B) B'` improves this by `e_A(t) (ord_y G' + 1 - r(y))` (Lemma 10). Summing
over the fibre of `A` over `y` gives at least `ord_y G'` plus an excess, provided no `H - c` is a
constant times a prime power. Since `deg B' ≤ deg G'` and `∑_y ord_y G' = deg G'`, all the
excesses vanish. This gives:

* `deg G' = m - 1`, i.e. `char L ∤ m` (Schinzel (30));
* for `r(y) ≥ 2`, at most one root `x` of `H - G(y)` has `r(y) ∤ s(x)` (Schinzel, Case 2);
* for `char L ∣ r(y)`, the multiplicities `s(x)` prime to the characteristic add up to at most
  `1` over the roots `x` of `H - G(y)` (Schinzel (31)).

## Main results

* `POLY.Polynomial.RittEquation.natDegree_derivative_B_le`: `deg B' ≤ deg G'`.
* `POLY.Polynomial.RittEquation.add_excess_le`: the count over one fibre of `A`.
* `POLY.Polynomial.RittEquation.natDegree_derivative_G_eq`: `deg G' = m - 1`.
* `POLY.Polynomial.RittEquation.card_filter_not_dvd_le_one`: Schinzel's Case 2.
* `POLY.Polynomial.RittEquation.sum_filter_le_one`: Schinzel's equation (31).

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemmas 10 and 11, pp. 33–39.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

/-- A root `t` of `P - P(t)` of multiplicity `r` is a root of `P'` of multiplicity at least
`r - 1`. -/
theorem sub_one_le_rootMultiplicity_derivative {P : L[X]} (hP' : derivative P ≠ 0) (t : L) :
    (P - C (P.eval t)).rootMultiplicity t - 1 ≤ (derivative P).rootMultiplicity t := by
  have h := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (P - C (P.eval t))
    t (by rwa [derivative_sub, derivative_C, sub_zero])
  rwa [derivative_sub, derivative_C, sub_zero] at h

/-- If the multiplicity `r` of `t` as a root of `P - P(t)` is nonzero in `L`, then `t` is a root
of `P'` of multiplicity exactly `r - 1`. -/
theorem rootMultiplicity_derivative_of_cast_ne_zero {P : L[X]} {t : L}
    (h : ((P - C (P.eval t)).rootMultiplicity t : L) ≠ 0) :
    (derivative P).rootMultiplicity t = (P - C (P.eval t)).rootMultiplicity t - 1 := by
  have := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors
    (p := P - C (P.eval t)) (t := t) (by rw [IsRoot, eval_sub, eval_C, sub_self])
    (mem_nonZeroDivisors_of_ne_zero h)
  rwa [derivative_sub, derivative_C, sub_zero] at this

/-- If the multiplicity `r` of `t` as a root of `P - P(t)` vanishes in `L`, then `t` is a root of
`P' ≠ 0` of multiplicity at least `r`. -/
theorem le_rootMultiplicity_derivative_of_cast_eq_zero {P : L[X]} (hP' : derivative P ≠ 0)
    {t : L} (h : ((P - C (P.eval t)).rootMultiplicity t : L) = 0) :
    (P - C (P.eval t)).rootMultiplicity t ≤ (derivative P).rootMultiplicity t := by
  set F := P - C (P.eval t)
  have hF : F ≠ 0 := fun h0 ↦ hP' (by
    have := congrArg derivative h0
    rwa [derivative_sub, derivative_C, sub_zero, derivative_zero] at this)
  obtain ⟨W, hFe, -⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hF t
  set r := F.rootMultiplicity t
  rw [le_rootMultiplicity_iff hP']
  have hd : derivative P = derivative F := by rw [derivative_sub, derivative_C, sub_zero]
  rw [hd, hFe, derivative_mul, derivative_X_sub_C_pow, h, C_0, zero_mul, zero_mul, zero_add]
  exact dvd_mul_right _ _

/-- If the degree of `P` is nonzero in `L`, then `deg P' = deg P - 1`. -/
theorem natDegree_derivative_of_cast_ne_zero {P : L[X]} (h : (P.natDegree : L) ≠ 0) :
    (derivative P).natDegree = P.natDegree - 1 := by
  have hP : 0 < P.natDegree := Nat.pos_of_ne_zero fun h0 ↦ h (by rw [h0, Nat.cast_zero])
  have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hP)
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_derivative_le P) ?_
  rw [coeff_derivative, Nat.sub_add_cancel hP, Nat.cast_sub hP, Nat.cast_one, sub_add_cancel]
  exact mul_ne_zero hlc h

/-- If no `F - c` is a constant times a `q`-th power for a prime `q`, then for nonconstant `F`
no `d ≥ 2` divides the multiplicities of all roots of `F - c`. -/
theorem not_forall_dvd_rootMultiplicity [IsAlgClosed L] [DecidableEq L] {F : L[X]}
    (hFp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → F - C c ≠ C κ * W ^ q) (c : L) {d : ℕ}
    (hd : 2 ≤ d) :
    ¬ ∀ x ∈ (F - C c).roots.toFinset, d ∣ (F - C c).rootMultiplicity x := by
  intro hall
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  obtain ⟨V, -, hV⟩ := exists_eq_C_mul_pow_of_dvd_rootMultiplicity
    (F := F - C c) (q := q) fun x hx ↦ hqd.trans (hall x hx)
  exact hFp c _ V q hq hV

/-- The excess in the genus count over the fibre `y` (Schinzel, proof of Lemma 11): with
`r = r(y)` the multiplicity of `y` in `G - G(y)` and `s(x)` that of `x` in `H - G(y)`, it is `1`
if `r ≥ 2` and `r ∤ s(x)` for at least two roots `x` of `H - G(y)`, plus
`∑_{char L ∤ s(x)} s(x) - 1` if `char L ∣ r`. -/
noncomputable def fibreExcess [DecidableEq L] (G H : L[X]) (y : L) : ℕ :=
  (if 2 ≤ (G - C (G.eval y)).rootMultiplicity y ∧
      2 ≤ ((H - C (G.eval y)).roots.toFinset.filter fun x ↦
        ¬ (G - C (G.eval y)).rootMultiplicity y ∣ (H - C (G.eval y)).rootMultiplicity x).card
    then 1 else 0) +
    (if ((G - C (G.eval y)).rootMultiplicity y : L) = 0 then
      (∑ x ∈ (H - C (G.eval y)).roots.toFinset.filter
        (fun x ↦ ((H - C (G.eval y)).rootMultiplicity x : L) ≠ 0),
          (H - C (G.eval y)).rootMultiplicity x) - 1 else 0)

namespace RittEquation

variable {m n : ℕ} {G A H B : L[X]}

/-- `t` is a root of `P - P(t)` of positive multiplicity. -/
private theorem rootMultiplicity_pos' {P : L[X]} (hP : 0 < P.natDegree) (t : L) :
    0 < (P - C (P.eval t)).rootMultiplicity t :=
  (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hP _)).2 (by
    rw [IsRoot, eval_sub, eval_C, sub_self])

/-- `ord_t (P ∘ A) = ord_{A(t)} P · e_A(t)` for `P ≠ 0`. -/
private theorem rootMultiplicity_comp {P A : L[X]} (hP : P ≠ 0) (hA : 0 < A.natDegree) (t : L) :
    (P.comp A).rootMultiplicity t =
      P.rootMultiplicity (A.eval t) * (A - C (A.eval t)).rootMultiplicity t := by
  have := rootMultiplicity_comp_sub_C (G := P) (c := 0) (by rwa [C_0, sub_zero]) hA t
  simpa only [C_0, sub_zero] using this

/-- **The local bound at a point over `(x, y)`** (Schinzel, Lemma 10, in the parametrization).
Let `t` be a point with `A(t) = y`, `B(t) = x`. Then `ord_t B' ≥ e_B(t) - 1`; if moreover
`char L ∣ r(y)` and `char L ∤ s(x)`, then `ord_t B' ≥ e_B(t) - 1 + e_A(t) (ord_y G' + 1 - r(y))`.
-/
theorem le_rootMultiplicity_derivative_B [DecidableEq L] (h : RittEquation m n G A H B) (t : L) :
    (B - C (B.eval t)).rootMultiplicity t - 1 +
      (if ((G - C (G.eval (A.eval t))).rootMultiplicity (A.eval t) : L) = 0 ∧
          ((H - C (H.eval (B.eval t))).rootMultiplicity (B.eval t) : L) ≠ 0 then
        (A - C (A.eval t)).rootMultiplicity t * ((derivative G).rootMultiplicity (A.eval t) + 1 -
          (G - C (G.eval (A.eval t))).rootMultiplicity (A.eval t)) else 0) ≤
      (derivative B).rootMultiplicity t := by
  set y := A.eval t
  set x := B.eval t
  set r := (G - C (G.eval y)).rootMultiplicity y
  set s := (H - C (H.eval x)).rootMultiplicity x
  set a := (A - C y).rootMultiplicity t
  set b := (B - C x).rootMultiplicity t
  set g := (derivative G).rootMultiplicity y
  have hB := sub_one_le_rootMultiplicity_derivative h.derivative_B t
  split_ifs with hc
  swap
  · rw [add_zero]
    exact hB
  obtain ⟨hr0, hs0⟩ := hc
  have hrel : r * a = s * b := h.rootMultiplicity_mul_eq rfl rfl
  have hgr : r ≤ g := le_rootMultiplicity_derivative_of_cast_eq_zero h.derivative_G hr0
  have hH' : (derivative H).rootMultiplicity x = s - 1 :=
    rootMultiplicity_derivative_of_cast_ne_zero hs0
  have hA' : a - 1 ≤ (derivative A).rootMultiplicity t :=
    sub_one_le_rootMultiplicity_derivative h.derivative_A t
  have hB' : b - 1 ≤ (derivative B).rootMultiplicity t := hB
  have ha : 0 < a := rootMultiplicity_pos' h.natDegree_A_pos t
  have hb : 0 < b := rootMultiplicity_pos' h.natDegree_B_pos t
  have hs : 0 < s := rootMultiplicity_pos' h.natDegree_H_pos x
  -- `A' · G'(A) = B' · H'(B)`, and compare the multiplicities at `t`
  have hd : derivative A * (derivative G).comp A = derivative B * (derivative H).comp B := by
    rw [← derivative_comp, ← derivative_comp, h.comp_eq]
  have hGA : (derivative G).comp A ≠ 0 :=
    comp_ne_zero_of_natDegree_pos h.derivative_G h.natDegree_A_pos
  have hHB : (derivative H).comp B ≠ 0 :=
    comp_ne_zero_of_natDegree_pos h.derivative_H h.natDegree_B_pos
  have hm : (derivative A).rootMultiplicity t + g * a =
      (derivative B).rootMultiplicity t + (s - 1) * b := by
    have := congrArg (fun P ↦ P.rootMultiplicity t) hd
    rwa [rootMultiplicity_mul (mul_ne_zero h.derivative_A hGA),
      rootMultiplicity_mul (mul_ne_zero h.derivative_B hHB),
      rootMultiplicity_comp h.derivative_G h.natDegree_A_pos,
      rootMultiplicity_comp h.derivative_H h.natDegree_B_pos, hH'] at this
  -- now `ord A' + g a = ord B' + (s - 1) b` with `r a = s b`
  have e1 : (s - 1) * b + b = r * a := by
    rw [hrel, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs]
  have e2 : a * (g + 1 - r) + r * a = g * a + a := by
    rw [mul_comm r a, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_add, mul_one,
      mul_comm a g]
  clear hB
  omega

/-- **The count over the points above `(x, y)`** (Schinzel, Lemma 10). Let `H(x) = G(y)` and
let `S` be the set of points `t` with `A(t) = y`, `B(t) = x`. Then
`∑_{t ∈ S} ord_t B' ≥ r(y) - #S`, with an extra `s(x) (ord_y G' + 1 - r(y))` if
`char L ∣ r(y)` and `char L ∤ s(x)`. -/
theorem le_sum_rootMultiplicity_derivative_B [IsAlgClosed L] [DecidableEq L]
    (h : RittEquation m n G A H B) {x y : L} (hxy : H.eval x = G.eval y) :
    (G - C (G.eval y)).rootMultiplicity y -
        ((A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x)).card +
      (if ((G - C (G.eval y)).rootMultiplicity y : L) = 0 ∧
          ((H - C (H.eval x)).rootMultiplicity x : L) ≠ 0 then
        (H - C (H.eval x)).rootMultiplicity x * ((derivative G).rootMultiplicity y + 1 -
          (G - C (G.eval y)).rootMultiplicity y) else 0) ≤
      ∑ t ∈ (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x),
        (derivative B).rootMultiplicity t := by
  set S := (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x)
  set r := (G - C (G.eval y)).rootMultiplicity y
  set s := (H - C (H.eval x)).rootMultiplicity x
  set k := (derivative G).rootMultiplicity y + 1 - r
  set c : Prop := (r : L) = 0 ∧ (s : L) ≠ 0
  have hloc : ∀ t ∈ S, (B - C x).rootMultiplicity t - 1 +
      (if c then (A - C y).rootMultiplicity t * k else 0) ≤
      (derivative B).rootMultiplicity t := fun t ht ↦ by
    obtain ⟨hAt, hBt⟩ := Finset.mem_filter.1 ht
    rw [mem_roots_sub_C_iff h.natDegree_A_pos] at hAt
    have := h.le_rootMultiplicity_derivative_B t
    rwa [hAt, hBt] at this
  have hsum := Finset.sum_le_sum hloc
  rw [Finset.sum_add_distrib] at hsum
  have hB : r ≤ ∑ t ∈ S, ((B - C x).rootMultiplicity t - 1) + S.card :=
    calc r = ∑ t ∈ S, (B - C x).rootMultiplicity t := (h.sum_rootMultiplicity_B hxy).symm
      _ ≤ ∑ t ∈ S, ((B - C x).rootMultiplicity t - 1 + 1) := Finset.sum_le_sum fun t _ ↦ by omega
      _ = _ := by rw [Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  have hA : (∑ t ∈ S, if c then (A - C y).rootMultiplicity t * k else 0) =
      if c then s * k else 0 := by
    split_ifs
    · rw [← Finset.sum_mul, h.sum_rootMultiplicity_A hxy]
    · exact Finset.sum_const_zero
  rw [hA] at hsum
  calc r - S.card + (if c then s * k else 0)
      ≤ ∑ t ∈ S, ((B - C x).rootMultiplicity t - 1) + (if c then s * k else 0) := by omega
    _ ≤ _ := hsum

/-- **The count over one fibre of `A`** (Schinzel, proof of Lemma 11, (25)–(29)). Suppose that no
`H - c` is a constant times a `q`-th power for a prime `q`. Let `y ∈ L`, `r = r(y)` and let `X` be
the set of roots of `H - G(y)`, with multiplicities `s(x)`. Then `∑_{A(t) = y} ord_t B'` is at
least `ord_y G'` plus the excess `POLY.Polynomial.fibreExcess G H y`. -/
theorem add_excess_le [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) (y : L) :
    (derivative G).rootMultiplicity y + fibreExcess G H y ≤
      ∑ t ∈ (A - C y).roots.toFinset, (derivative B).rootMultiplicity t := by
  rw [fibreExcess]
  set F := H - C (G.eval y)
  set X := F.roots.toFinset
  set r := (G - C (G.eval y)).rootMultiplicity y
  set g := (derivative G).rootMultiplicity y
  set T := X.filter fun x ↦ ¬ r ∣ F.rootMultiplicity x
  set σ := ∑ x ∈ X.filter (fun x ↦ (F.rootMultiplicity x : L) ≠ 0), F.rootMultiplicity x
  have hr : 0 < r := rootMultiplicity_pos' h.natDegree_G_pos y
  -- the fibre of `A` over `y`, split according to the value of `B`
  have hfib : ∑ x ∈ X, ∑ t ∈ (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x),
      (derivative B).rootMultiplicity t =
      ∑ t ∈ (A - C y).roots.toFinset, (derivative B).rootMultiplicity t :=
    Finset.sum_fiberwise_of_maps_to (fun t ht ↦ by
      rw [mem_roots_sub_C_iff h.natDegree_H_pos, ← h.eval_eq,
        (mem_roots_sub_C_iff h.natDegree_A_pos).1 ht]) _
  rw [← hfib]
  have hX : ∀ x ∈ X, H.eval x = G.eval y := fun x hx ↦ (mem_roots_sub_C_iff h.natDegree_H_pos).1 hx
  have hloc : ∀ x ∈ X, r - Nat.gcd r (F.rootMultiplicity x) +
      (if (r : L) = 0 ∧ (F.rootMultiplicity x : L) ≠ 0 then
        F.rootMultiplicity x * (g + 1 - r) else 0) ≤
      ∑ t ∈ (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x),
        (derivative B).rootMultiplicity t := fun x hx ↦ by
    have h1 : r - ((A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x)).card +
        (if (r : L) = 0 ∧ (F.rootMultiplicity x : L) ≠ 0 then
          F.rootMultiplicity x * (g + 1 - r) else 0) ≤
        ∑ t ∈ (A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x),
          (derivative B).rootMultiplicity t := by
      have := h.le_sum_rootMultiplicity_derivative_B (hX x hx)
      rwa [hX x hx] at this
    have h2 : ((A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x)).card ≤
        Nat.gcd r (F.rootMultiplicity x) := by
      have := h.card_filter_le_gcd (hX x hx)
      rwa [hX x hx] at this
    omega
  have hsum := Finset.sum_le_sum hloc
  rw [Finset.sum_add_distrib] at hsum
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have hr1 : r = 1 := by omega
    have hrL1 : (r : L) ≠ 0 := by rw [hr1, Nat.cast_one]; exact one_ne_zero
    have hg : g = r - 1 := rootMultiplicity_derivative_of_cast_ne_zero hrL1
    rw [ite_eq_right (by omega), ite_eq_right hrL1]
    omega
  have hpow : ∀ d, 2 ≤ d → ¬ ∀ x ∈ X, d ∣ F.rootMultiplicity x := fun d hd ↦
    not_forall_dvd_rootMultiplicity hHp (G.eval y) hd
  have hcomb : r - 1 + (if 2 ≤ T.card then 1 else 0) ≤
      ∑ x ∈ X, (r - Nat.gcd r (F.rootMultiplicity x)) :=
    sub_one_le_sum_sub_gcd X (fun x ↦ F.rootMultiplicity x) hr hpow
  have e : (if 2 ≤ r ∧ 2 ≤ T.card then 1 else 0) = if 2 ≤ T.card then 1 else 0 := by
    simp only [hr2, true_and]
  rw [e]
  by_cases hrL : (r : L) = 0
  · -- wild case: `char L ∣ r`
    rw [ite_eq_left hrL]
    have hgr : r ≤ g := le_rootMultiplicity_derivative_of_cast_eq_zero h.derivative_G hrL
    have hite : (∑ x ∈ X, if (r : L) = 0 ∧ (F.rootMultiplicity x : L) ≠ 0 then
        F.rootMultiplicity x * (g + 1 - r) else 0) = σ * (g + 1 - r) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by simp only [hrL, true_and]
    rw [hite] at hsum
    have hσ : 1 ≤ σ := by
      by_contra h0
      have hp : 2 ≤ ringChar L := by
        have hdvd : ringChar L ∣ r := (ringChar.spec L r).1 hrL
        have h0' : ringChar L ≠ 0 := fun h0' ↦ by
          rw [h0', zero_dvd_iff] at hdvd
          omega
        have h1' : ringChar L ≠ 1 := CharP.ringChar_ne_one
        omega
      refine hpow _ hp fun x hx ↦ (ringChar.spec L _).1 ?_
      by_contra hne
      have hpos : 0 < F.rootMultiplicity x :=
        (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos h.natDegree_H_pos (G.eval y))).2
          (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))
      have : F.rootMultiplicity x ≤ σ :=
        Finset.single_le_sum (s := X.filter fun x ↦ (F.rootMultiplicity x : L) ≠ 0)
          (f := fun x ↦ F.rootMultiplicity x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.2 ⟨hx, hne⟩)
      omega
    have hk : σ - 1 + (g + 1 - r) ≤ σ * (g + 1 - r) := by
      obtain ⟨u, hu⟩ : ∃ u, σ = u + 1 := ⟨σ - 1, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, g + 1 - r = v + 1 := ⟨g - r, by omega⟩
      rw [hu, hv, Nat.add_sub_cancel]
      nlinarith
    omega
  · rw [ite_eq_right hrL, add_zero]
    have hg : g = r - 1 := rootMultiplicity_derivative_of_cast_ne_zero hrL
    have hite : (∑ x ∈ X, if (r : L) = 0 ∧ (F.rootMultiplicity x : L) ≠ 0 then
        F.rootMultiplicity x * (g + 1 - r) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h' ↦ hrL h'.1
    rw [hite] at hsum
    omega

/-- `deg A' · G'(A) = deg B' · H'(B)` in degrees: `(n - 1) + n deg G' = deg B' + (n - 1) m` when
`deg A = n` is nonzero in `L`. -/
private theorem natDegree_identity (h : RittEquation m n G A H B) (hnL : (n : L) ≠ 0) :
    n - 1 + (derivative G).natDegree * n = (derivative B).natDegree + (n - 1) * m := by
  have hA' : (derivative A).natDegree = n - 1 := by
    rw [natDegree_derivative_of_cast_ne_zero (by rwa [h.natDegree_A]), h.natDegree_A]
  have hH' : (derivative H).natDegree = n - 1 := by
    rw [natDegree_derivative_of_cast_ne_zero (by rwa [h.natDegree_H]), h.natDegree_H]
  have hd : derivative A * (derivative G).comp A = derivative B * (derivative H).comp B := by
    rw [← derivative_comp, ← derivative_comp, h.comp_eq]
  have := congrArg natDegree hd
  rwa [natDegree_mul h.derivative_A
      (comp_ne_zero_of_natDegree_pos h.derivative_G h.natDegree_A_pos),
    natDegree_mul h.derivative_B
      (comp_ne_zero_of_natDegree_pos h.derivative_H h.natDegree_B_pos),
    natDegree_comp, natDegree_comp, hA', hH', h.natDegree_A, h.natDegree_B] at this

/-- One of `m`, `n` is nonzero in `L`. -/
theorem natCast_ne_zero_or (h : RittEquation m n G A H B) : (m : L) ≠ 0 ∨ (n : L) ≠ 0 := by
  by_contra hc
  push Not at hc
  have hm := (ringChar.spec L m).1 hc.1
  have hn := (ringChar.spec L n).1 hc.2
  have := Nat.dvd_gcd hm hn
  rw [h.coprime.gcd_eq_one, Nat.dvd_one] at this
  exact CharP.ringChar_ne_one this

/-- **`deg B' ≤ deg G'`** (Schinzel, Lemma 7, in the parametrization: the contribution of the
point at infinity). -/
theorem natDegree_derivative_B_le (h : RittEquation m n G A H B) :
    (derivative B).natDegree ≤ (derivative G).natDegree := by
  have hG := natDegree_derivative_le G
  rw [h.natDegree_G] at hG
  rcases h.natCast_ne_zero_or with hmL | hnL
  · have := natDegree_derivative_le B
    rw [h.natDegree_B] at this
    rw [natDegree_derivative_of_cast_ne_zero (P := G) (by rwa [h.natDegree_G]), h.natDegree_G]
    exact this
  · have e := h.natDegree_identity hnL
    have : (n - 1) * ((derivative G).natDegree + 1) ≤ (n - 1) * m :=
      Nat.mul_le_mul_left _ (by have := h.pos_m; omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := h.pos_n; omega⟩
    rw [Nat.add_sub_cancel] at e this
    nlinarith

/-- **The equality case of the genus count** (Schinzel, proof of Lemma 11, (27)–(31)). If no
`H - c` is a constant times a `q`-th power for a prime `q`, then every fibre excess vanishes and
`deg G' ≤ deg B'`. -/
theorem fibreExcess_eq_zero [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) (y : L) :
    fibreExcess G H y = 0 ∧ (derivative G).natDegree ≤ (derivative B).natDegree := by
  set Y := insert y (derivative G).roots.toFinset
  have hG : ∑ y' ∈ Y, (derivative G).rootMultiplicity y' = (derivative G).natDegree := by
    rw [← sum_rootMultiplicity_eq_natDegree (derivative G)]
    refine (Finset.sum_subset (Finset.subset_insert _ _) fun y' _ hy' ↦ ?_).symm
    rw [← count_roots, Multiset.count_eq_zero]
    exact fun h' ↦ hy' (Multiset.mem_toFinset.2 h')
  have hC : ∑ y' ∈ Y, ∑ t ∈ (A - C y').roots.toFinset, (derivative B).rootMultiplicity t ≤
      (derivative B).natDegree := by
    rw [← Finset.sum_biUnion fun c _ c' _ hcc' ↦ Finset.disjoint_left.2 fun t h₁ h₂ ↦
      hcc' (((mem_roots_sub_C_iff h.natDegree_A_pos).1 h₁).symm.trans
        ((mem_roots_sub_C_iff h.natDegree_A_pos).1 h₂))]
    exact sum_rootMultiplicity_le_natDegree _
  have hle := Finset.sum_le_sum fun y' (_ : y' ∈ Y) ↦ h.add_excess_le hHp y'
  rw [Finset.sum_add_distrib, hG] at hle
  have hB := h.natDegree_derivative_B_le
  have hy : fibreExcess G H y ≤ ∑ y' ∈ Y, fibreExcess G H y' :=
    Finset.single_le_sum (f := fun y' ↦ fibreExcess G H y') (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_insert_self y (derivative G).roots.toFinset)
  constructor <;> omega

/-- **`char L ∤ m`** (Schinzel, (30)): if `n > 1` and no `H - c` is a constant times a `q`-th
power for a prime `q`, then `deg G' = m - 1`. -/
theorem natDegree_derivative_G_eq [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    (hn : 1 < n) (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) :
    (derivative G).natDegree = m - 1 := by
  rcases h.natCast_ne_zero_or with hmL | hnL
  · rw [natDegree_derivative_of_cast_ne_zero (by rwa [h.natDegree_G]), h.natDegree_G]
  · have e := h.natDegree_identity hnL
    have hle := (h.fibreExcess_eq_zero hHp 0).2
    have hB := h.natDegree_derivative_B_le
    have hG := natDegree_derivative_le G
    rw [h.natDegree_G] at hG
    have : (derivative B).natDegree = (derivative G).natDegree := by omega
    rw [this] at e
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at e
    have hk1 : 0 < k := by omega
    have e2 : k * ((derivative G).natDegree + 1) = k * m := by
      rw [Nat.mul_add, mul_one, mul_comm]
      linarith
    have := Nat.eq_of_mul_eq_mul_left hk1 e2
    omega

/-- **Schinzel's Case 2** (proof of Lemma 11, p. 36): if `r(y) ≥ 2` and no `H - c` is a constant
times a `q`-th power for a prime `q`, then at most one root `x` of `H - G(y)` has
`r(y) ∤ s(x)`. -/
theorem card_filter_not_dvd_le_one [IsAlgClosed L] [DecidableEq L]
    (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {y : L}
    (hr : 2 ≤ (G - C (G.eval y)).rootMultiplicity y) :
    ((H - C (G.eval y)).roots.toFinset.filter fun x ↦
      ¬ (G - C (G.eval y)).rootMultiplicity y ∣
        (H - C (G.eval y)).rootMultiplicity x).card ≤ 1 := by
  have := (h.fibreExcess_eq_zero hHp y).1
  rw [fibreExcess] at this
  by_contra hc
  rw [ite_eq_left ⟨hr, by omega⟩] at this
  omega

/-- **Schinzel's equation (31)** (proof of Lemma 11, p. 37): if `char L ∣ r(y)` and no `H - c` is
a constant times a `q`-th power for a prime `q`, then the multiplicities `s(x)` prime to the
characteristic add up to at most `1` over the roots `x` of `H - G(y)`. -/
theorem sum_filter_le_one [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {y : L}
    (hr : ((G - C (G.eval y)).rootMultiplicity y : L) = 0) :
    ∑ x ∈ (H - C (G.eval y)).roots.toFinset.filter
      (fun x ↦ ((H - C (G.eval y)).rootMultiplicity x : L) ≠ 0),
        (H - C (G.eval y)).rootMultiplicity x ≤ 1 := by
  have := (h.fibreExcess_eq_zero hHp y).1
  rw [fibreExcess, ite_eq_left hr] at this
  omega

end RittEquation

end Polynomial

end POLY
