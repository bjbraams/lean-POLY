/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildGenusOne
public import POLY.Composition.DicksonCharTwo
public import POLY.Composition.RittWildBranch

/-!
# Ritt's second theorem: the exceptional shape `G = (y - η) Q^r + c`

Let `L` be algebraically closed and `G ∘ A = H ∘ B` as in Ritt's second theorem, with no
`G - c` and no `H - c` a constant times a prime power, and
`G = (y - η) Q^r + c`, `H = (x - ξ) P^r + c` with `char L ∣ r`, `Q(η) ≠ 0 ≠ P(ξ)` and `P`, `Q`
separable (the second alternative of Schinzel's Lemma 11). Schinzel's Lemma 12 shows that
`r = 2`, so that `char L = 2`, and that `(y - η)³ Q'(y)² = (x - ξ)³ P'(x)²` for all roots `y` of
`Q` and `x` of `P`.

To prove `r = 2` we follow Schinzel's branch argument. Over a pair of roots `(x₀, y₀)` of `P` and
`Q` the equality case of the genus count leaves `r` points `t` with `B'(t) ≠ 0`. At each of them
Hensel's lemma gives a local inverse `τ` of `B` with `B(τ) = x₀ + X`, and `A(τ) = η +
(x₀ - ξ + X) T^r` with `T Q(A(τ)) = P(x₀ + X)`. Since `L(A, B) = L(t)`, distinct points give
distinct series `T`, and Schinzel's coefficient comparison (`POLY.PowerSeries.branch_triple`)
allows at most two of them unless `r ≤ 2`.

For the identity we use the parametrization `t ↦ (B(t), A(t))`: the equality case of the genus
count shows that over each root `y` of `Q` the derivative `B'` vanishes only at the point over
`(ξ, y)`, so `A'` and `B'` are nonzero at every point `t` over `(x, y)`. The relations
`(A - η) (Q ∘ A)² = (B - ξ) (P ∘ B)²` and its derivative `A' (Q ∘ A)² = B' (P ∘ B)²` then give
the identity at `t`, as in Schinzel's local computation (41)–(44).

## Main results

* `POLY.Polynomial.RittEquation.eq_two_of_eq_mul_pow`: Schinzel's Lemma 12, `r = 2`.
* `POLY.Polynomial.RittEquation.sum_rootMultiplicity_derivative_B_le`: the equality case of the
  genus count over one fibre of `A`.
* `POLY.Polynomial.RittEquation.eval_derivative_B_ne_zero`,
  `POLY.Polynomial.RittEquation.le_card_filter_roots`: `r` unramified points over `(x₀, y₀)`.
* `POLY.Polynomial.RittEquation.exists_branch`: the branch through such a point.
* `POLY.Polynomial.RittEquation.cube_mul_sq_eq`, `exists_forall_cube_mul_sq_eq`: Schinzel's
  Lemma 12 for `r = 2`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemma 12, pp. 39–42.
-/

public section

open Polynomial
open scoped PowerSeries

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

namespace RittEquation

variable {m n : ℕ} {G A H B : L[X]}

/-- **The equality case of the genus count over one fibre** (Schinzel, proof of Lemma 11): if no
`H - c` is a constant times a `q`-th power for a prime `q`, then `∑_{A(t) = y} ord_t B'` is at
most `ord_y G'`. -/
theorem sum_rootMultiplicity_derivative_B_le [IsAlgClosed L] [DecidableEq L]
    (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) (y : L) :
    ∑ t ∈ (A - C y).roots.toFinset, (derivative B).rootMultiplicity t ≤
      (derivative G).rootMultiplicity y := by
  set Y := insert y (derivative G).roots.toFinset
  set F : L → ℕ := fun y' ↦ ∑ t ∈ (A - C y').roots.toFinset, (derivative B).rootMultiplicity t
  set g : L → ℕ := fun y' ↦ (derivative G).rootMultiplicity y'
  have hG : ∑ y' ∈ Y, g y' = (derivative G).natDegree := by
    rw [← sum_rootMultiplicity_eq_natDegree (derivative G)]
    refine (Finset.sum_subset (Finset.subset_insert _ _) fun y' _ hy' ↦ ?_).symm
    simp only [g]
    rw [← count_roots, Multiset.count_eq_zero]
    exact fun h' ↦ hy' (Multiset.mem_toFinset.2 h')
  have hC : ∑ y' ∈ Y, F y' ≤ (derivative B).natDegree := by
    rw [← Finset.sum_biUnion fun c _ c' _ hcc' ↦ Finset.disjoint_left.2 fun t h₁ h₂ ↦
      hcc' (((mem_roots_sub_C_iff h.natDegree_A_pos).1 h₁).symm.trans
        ((mem_roots_sub_C_iff h.natDegree_A_pos).1 h₂))]
    exact sum_rootMultiplicity_le_natDegree _
  have hle : ∀ y', g y' ≤ F y' := fun y' ↦ by
    have := h.add_excess_le hHp y'
    simp only [g, F]
    omega
  have hB := h.natDegree_derivative_B_le
  have hy : y ∈ Y := Finset.mem_insert_self _ _
  have e1 := Finset.add_sum_erase Y F hy
  have e2 := Finset.add_sum_erase Y g hy
  have := Finset.sum_le_sum fun y' (_ : y' ∈ Y.erase y) ↦ hle y'
  simp only [F, g] at e1 e2 this hG hC ⊢
  omega

end RittEquation

/-- The value of `U /ₘ (x - t)` at a root `t` of `U` is `U'(t)`. -/
theorem eval_divByMonic_X_sub_C_eq {U : L[X]} {t : L} (hU : U.IsRoot t) :
    (U /ₘ (X - C t)).eval t = (derivative U).eval t := by
  conv_rhs => rw [← mul_divByMonic_eq_iff_isRoot.2 hU]
  simp

/-- The root multiplicities of `(x - η) Q² + c - c`. -/
private theorem rootMultiplicity_sub_C_eq [DecidableEq L] {Q : L[X]} {η c : L} {r : ℕ}
    (hQ : Q ≠ 0) (z : L) :
    ((X - C η) * Q ^ r + C c - C c).rootMultiplicity z =
      (if z = η then 1 else 0) + r * Q.rootMultiplicity z := by
  rw [add_sub_cancel_right, ← rootMultiplicity_C_mul_X_sub_C_mul_pow one_ne_zero hQ r z, C_1,
    one_mul]

/-- A simple root `y` of `Q` with `Q(η) ≠ 0` is a root of multiplicity `2` of
`(x - η) Q² + c - c`. -/
private theorem rootMultiplicity_sub_C_eq_two [DecidableEq L] {Q : L[X]} {η c y : L}
    (hQ : Q.Separable) (hQη : ¬ Q.IsRoot η) (hy : Q.IsRoot y) :
    ((X - C η) * Q ^ 2 + C c - C c).rootMultiplicity y = 2 := by
  have h1 : Q.rootMultiplicity y = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hQ y)
      ((rootMultiplicity_pos hQ.ne_zero).2 hy)
  rw [rootMultiplicity_sub_C_eq hQ.ne_zero, h1, ite_eq_right (fun e : y = η ↦ hQη (e ▸ hy))]

/-- A simple root `y` of `Q` with `Q(η) ≠ 0` is a root of multiplicity `r` of
`(x - η) Q^r + c - c`. -/
private theorem rootMultiplicity_sub_C_eq_self [DecidableEq L] {Q : L[X]} {η c y : L} {r : ℕ}
    (hQ : Q.Separable) (hQη : ¬ Q.IsRoot η) (hy : Q.IsRoot y) :
    ((X - C η) * Q ^ r + C c - C c).rootMultiplicity y = r := by
  have h1 : Q.rootMultiplicity y = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hQ y)
      ((rootMultiplicity_pos hQ.ne_zero).2 hy)
  rw [rootMultiplicity_sub_C_eq hQ.ne_zero, h1, mul_one,
    ite_eq_right (fun e : y = η ↦ hQη (e ▸ hy)), zero_add]

/-- The local identity at a point `t` with `A(t) = y`, `B(t) = x`, `A'(t) B'(t) ≠ 0`. -/
private theorem cube_mul_sq_eq_of_eval {u v a b q p : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : u * (a * q) ^ 2 = v * (b * p) ^ 2) (h₂ : u * b = a * v) :
    u ^ 3 * q ^ 2 = v ^ 3 * p ^ 2 := by
  refine mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero ha hb)) ?_
  linear_combination (u * b) ^ 2 * h₁ + v * b ^ 2 * p ^ 2 * (u * b + a * v) * h₂

namespace RittEquation

variable {m n : ℕ} {G A H B : L[X]}

/-- **Schinzel, Lemma 12, the identity** at one pair of roots: in characteristic `2`, if
`G = (y - η) Q² + c` and `H = (x - ξ) P² + c`, then `(y - η)³ Q'(y)² = (x - ξ)³ P'(x)²` for every
root `x` of `P` and every root `y` of `Q`. -/
theorem cube_mul_sq_eq [IsAlgClosed L] [CharP L 2] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {η ξ c : L}
    {Q P : L[X]} (hQη : ¬ Q.IsRoot η) (hPξ : ¬ P.IsRoot ξ) (hQ : Q.Separable)
    (hP : P.Separable) (hGe : G = (X - C η) * Q ^ 2 + C c) (hHe : H = (X - C ξ) * P ^ 2 + C c)
    {x y : L} (hx : P.IsRoot x) (hy : Q.IsRoot y) :
    (y - η) ^ 3 * (derivative Q).eval y ^ 2 = (x - ξ) ^ 3 * (derivative P).eval x ^ 2 := by
  classical
  have h2 := two_eq_zero_of_charTwo (K := L)
  have h2L : (2 : L) = 0 := by exact_mod_cast CharP.cast_eq_zero L 2
  have hyη : y ≠ η := fun e ↦ hQη (e ▸ hy)
  have hxξ : x ≠ ξ := fun e ↦ hPξ (e ▸ hx)
  have hGy : G.eval y = c := by simp [hGe, hy.eq_zero]
  have hHx : H.eval x = c := by simp [hHe, hx.eq_zero]
  have hHξ : H.eval ξ = c := by simp [hHe]
  have hr : (G - C (G.eval y)).rootMultiplicity y = 2 := by
    rw [hGy, hGe]
    exact rootMultiplicity_sub_C_eq_two hQ hQη hy
  have hsx : (H - C (H.eval x)).rootMultiplicity x = 2 := by
    rw [hHx, hHe]
    exact rootMultiplicity_sub_C_eq_two hP hPξ hx
  have hsξ : (H - C (H.eval ξ)).rootMultiplicity ξ = 1 := by
    rw [hHξ, hHe, rootMultiplicity_sub_C_eq hP.ne_zero, ite_eq_left rfl,
      rootMultiplicity_eq_zero hPξ]
  have hG' : derivative G = Q ^ 2 := by
    rw [hGe]
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, derivative_sq, add_zero, map_ofNat]
    linear_combination (X - C η) * Q * derivative Q * h2
  have hgy : (derivative G).rootMultiplicity y = 2 := by
    rw [hG', ← count_roots, roots_pow, Multiset.count_nsmul, count_roots,
      le_antisymm (rootMultiplicity_le_one_of_separable hQ y)
        ((rootMultiplicity_pos hQ.ne_zero).2 hy)]
  have hpos : ∀ {F : L[X]} {z : L} (z' : L), 0 < F.natDegree → F.eval z' = z →
      0 < (F - C z).rootMultiplicity z' := fun _ hF hz ↦
    (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos hF _)).2 (by simp [hz])
  -- the point `t₁` over `(ξ, y)`: there `ord B' ≥ 2`
  have hxy₁ : H.eval ξ = G.eval y := hHξ.trans hGy.symm
  obtain ⟨t₁, ht₁, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (((h.sum_rootMultiplicity_A hxy₁).trans hsξ).trans_ne one_ne_zero)
  obtain ⟨hAt₁, hBt₁⟩ := Finset.mem_filter.1 ht₁
  have hAt₁' := (mem_roots_sub_C_iff h.natDegree_A_pos).1 hAt₁
  have hmul₁ := h.rootMultiplicity_mul_eq hAt₁' hBt₁
  have hlb := h.le_rootMultiplicity_derivative_B t₁
  have hc : ((2 : ℕ) : L) = 0 ∧ ((1 : ℕ) : L) ≠ 0 := ⟨by exact_mod_cast h2L, by simp⟩
  rw [hAt₁', hBt₁, hr, hsξ, ite_eq_left hc, hgy] at hlb
  rw [hr, hsξ] at hmul₁
  have heA := hpos t₁ h.natDegree_A_pos hAt₁'
  have hord₁ : 2 ≤ (derivative B).rootMultiplicity t₁ := by omega
  -- a point `t` over `(x, y)`: there `B'(t) ≠ 0`
  have hxy : H.eval x = G.eval y := hHx.trans hGy.symm
  obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (((h.sum_rootMultiplicity_A hxy).trans hsx).trans_ne two_ne_zero)
  obtain ⟨hAt, hBt⟩ := Finset.mem_filter.1 ht
  have hAt' := (mem_roots_sub_C_iff h.natDegree_A_pos).1 hAt
  have hne : t ≠ t₁ := fun e ↦ hxξ (hBt.symm.trans (e ▸ hBt₁))
  have hsum := (Finset.sum_le_sum_of_subset (f := fun t ↦ (derivative B).rootMultiplicity t)
    (Finset.insert_subset hAt (Finset.singleton_subset_iff.2 hAt₁))).trans
    (h.sum_rootMultiplicity_derivative_B_le hHp y)
  rw [Finset.sum_pair hne, hgy] at hsum
  have hBt' : (derivative B).eval t ≠ 0 := fun h0 ↦ by
    have := (rootMultiplicity_pos h.derivative_B).2 h0
    omega
  -- the polynomial identities
  set U := Q.comp A
  set V := P.comp B
  have hUV : (A - C η) * U ^ 2 = (B - C ξ) * V ^ 2 := by
    have := h.comp_eq
    rw [hGe, hHe] at this
    simpa only [add_comp, mul_comp, sub_comp, X_comp, C_comp, pow_comp, add_left_inj] using this
  have hd : derivative A * U ^ 2 = derivative B * V ^ 2 := by
    have := congrArg derivative hUV
    simp only [derivative_mul, derivative_sub, derivative_C, sub_zero, derivative_sq,
      map_ofNat] at this
    linear_combination this - ((A - C η) * U * derivative U - (B - C ξ) * V * derivative V) * h2
  have hU0 : U ≠ 0 := comp_ne_zero_of_natDegree_pos hQ.ne_zero h.natDegree_A_pos
  have hV0 : V ≠ 0 := comp_ne_zero_of_natDegree_pos hP.ne_zero h.natDegree_B_pos
  have hcross : (A - C η) * derivative B = derivative A * (B - C ξ) := by
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hU0) (pow_ne_zero 2 hV0)) ?_
    linear_combination derivative B * V ^ 2 * hUV - (B - C ξ) * V ^ 2 * hd
  have hct := congrArg (eval t) hcross
  simp only [eval_mul, eval_sub, eval_C, hAt', hBt] at hct
  have hAt'' : (derivative A).eval t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hct
    exact mul_ne_zero (sub_ne_zero.2 hyη) hBt' hct
  -- factoring out `x - t`
  have hUt : U.IsRoot t := by simp [U, IsRoot, eval_comp, hAt', hy.eq_zero]
  have hVt : V.IsRoot t := by simp [V, IsRoot, eval_comp, hBt, hx.eq_zero]
  have hU1 := mul_divByMonic_eq_iff_isRoot.2 hUt
  have hV1 := mul_divByMonic_eq_iff_isRoot.2 hVt
  have hUV1 : (A - C η) * (U /ₘ (X - C t)) ^ 2 = (B - C ξ) * (V /ₘ (X - C t)) ^ 2 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero t)) ?_
    linear_combination hUV + (A - C η) * ((X - C t) * (U /ₘ (X - C t)) + U) * hU1 -
      (B - C ξ) * ((X - C t) * (V /ₘ (X - C t)) + V) * hV1
  have he := congrArg (eval t) hUV1
  simp only [eval_mul, eval_sub, eval_C, eval_pow, hAt', hBt, eval_divByMonic_X_sub_C_eq hUt,
    eval_divByMonic_X_sub_C_eq hVt, U, V, derivative_comp, eval_comp] at he
  exact cube_mul_sq_eq_of_eval hAt'' hBt' he hct

/-- **Schinzel, Lemma 12, for `r = 2`** (pp. 39–42): in characteristic `2`, if
`G = (y - η) Q² + c` and `H = (x - ξ) P² + c` with `P`, `Q` separable of positive degree, then
there is `λ` with `(y - η)³ Q'(y)² = λ` for every root `y` of `Q` and `(x - ξ)³ P'(x)² = λ` for
every root `x` of `P`. -/
theorem exists_forall_cube_mul_sq_eq [IsAlgClosed L] [CharP L 2] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {η ξ c : L}
    {Q P : L[X]} (hQη : ¬ Q.IsRoot η) (hPξ : ¬ P.IsRoot ξ) (hQ : Q.Separable)
    (hP : P.Separable) (hGe : G = (X - C η) * Q ^ 2 + C c) (hHe : H = (X - C ξ) * P ^ 2 + C c)
    (hdQ : 0 < Q.natDegree) (hdP : 0 < P.natDegree) :
    ∃ l : L, (∀ y, Q.IsRoot y → (y - η) ^ 3 * (derivative Q).eval y ^ 2 = l) ∧
      ∀ x, P.IsRoot x → (x - ξ) ^ 3 * (derivative P).eval x ^ 2 = l := by
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hP.ne_zero]; exact_mod_cast hdP.ne')
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root Q (by
    rw [degree_eq_natDegree hQ.ne_zero]; exact_mod_cast hdQ.ne')
  have key := fun {x y : L} (hx : P.IsRoot x) (hy : Q.IsRoot y) ↦
    h.cube_mul_sq_eq hHp hQη hPξ hQ hP hGe hHe hx hy
  exact ⟨_, fun y hy ↦ (key hx₀ hy).trans (key hx₀ hy₀).symm, fun x hx ↦ (key hx hy₀).symm⟩

end RittEquation

namespace RittEquation

variable {m n : ℕ} {G A H B : L[X]}

/-- **The points over a pair of roots are unramified** (Schinzel, proof of Lemma 12): in the
second alternative of Schinzel's Lemma 11, `B'(t) ≠ 0` at every point `t` over `(x, y)` with
`P(x) = Q(y) = 0`. The point over `(ξ, y)` takes up all of `ord_y G' = r` in the equality case of
the genus count. -/
theorem eval_derivative_B_ne_zero [IsAlgClosed L] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {r : ℕ}
    (hr : 0 < r) (hrL : (r : L) = 0) {η ξ c : L} {Q P : L[X]} (hQη : ¬ Q.IsRoot η)
    (hPξ : ¬ P.IsRoot ξ) (hQ : Q.Separable) (hP : P.Separable)
    (hGe : G = (X - C η) * Q ^ r + C c) (hHe : H = (X - C ξ) * P ^ r + C c) {x y t : L}
    (hx : P.IsRoot x) (hy : Q.IsRoot y) (hAt : A.eval t = y) (hBt : B.eval t = x) :
    (derivative B).eval t ≠ 0 := by
  classical
  have hxξ : x ≠ ξ := fun e ↦ hPξ (e ▸ hx)
  have hGy : G.eval y = c := by simp [hGe, hy.eq_zero, zero_pow hr.ne']
  have hHξ : H.eval ξ = c := by simp [hHe]
  have hr' : (G - C (G.eval y)).rootMultiplicity y = r := by
    rw [hGy, hGe]
    exact rootMultiplicity_sub_C_eq_self hQ hQη hy
  have hsξ : (H - C (H.eval ξ)).rootMultiplicity ξ = 1 := by
    rw [hHξ, hHe, rootMultiplicity_sub_C_eq hP.ne_zero, ite_eq_left rfl,
      rootMultiplicity_eq_zero hPξ, mul_zero, add_zero]
  have hG' : derivative G = Q ^ r := by
    rw [hGe]
    simp [derivative_pow, hrL]
  have hgy : (derivative G).rootMultiplicity y = r := by
    rw [hG', ← count_roots, roots_pow, Multiset.count_nsmul, count_roots,
      le_antisymm (rootMultiplicity_le_one_of_separable hQ y)
        ((rootMultiplicity_pos hQ.ne_zero).2 hy), mul_one]
  -- the point `t₁` over `(ξ, y)`: there `ord B' ≥ r`
  have hxy₁ : H.eval ξ = G.eval y := hHξ.trans hGy.symm
  obtain ⟨t₁, ht₁, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (((h.sum_rootMultiplicity_A hxy₁).trans hsξ).trans_ne one_ne_zero)
  obtain ⟨hAt₁, hBt₁⟩ := Finset.mem_filter.1 ht₁
  have hAt₁' := (mem_roots_sub_C_iff h.natDegree_A_pos).1 hAt₁
  have hmul₁ := h.rootMultiplicity_mul_eq hAt₁' hBt₁
  have hlb := h.le_rootMultiplicity_derivative_B t₁
  have hc : ((r : ℕ) : L) = 0 ∧ ((1 : ℕ) : L) ≠ 0 := ⟨hrL, by simp⟩
  rw [hAt₁', hBt₁, hr', hsξ, ite_eq_left hc, hgy, Nat.add_sub_cancel_left, mul_one] at hlb
  rw [hr', hsξ, one_mul] at hmul₁
  have heA : 0 < (A - C y).rootMultiplicity t₁ :=
    (rootMultiplicity_pos (sub_C_ne_zero_of_natDegree_pos h.natDegree_A_pos y)).2
      (by simp [hAt₁'])
  have hra := Nat.le_mul_of_pos_right r heA
  have hord₁ : r ≤ (derivative B).rootMultiplicity t₁ := by omega
  -- the point `t` over `(x, y)`
  have hAt' : t ∈ (A - C y).roots.toFinset :=
    (mem_roots_sub_C_iff h.natDegree_A_pos).2 hAt
  have hne : t ≠ t₁ := fun e ↦ hxξ (hBt.symm.trans (e ▸ hBt₁))
  have hsum := (Finset.sum_le_sum_of_subset (f := fun t ↦ (derivative B).rootMultiplicity t)
    (Finset.insert_subset hAt' (Finset.singleton_subset_iff.2 hAt₁))).trans
    (h.sum_rootMultiplicity_derivative_B_le hHp y)
  rw [Finset.sum_pair hne, hgy] at hsum
  intro h0
  have := (rootMultiplicity_pos h.derivative_B).2 h0
  omega

/-- **`r` points over a pair of roots**: in the setting of
`POLY.Polynomial.RittEquation.eval_derivative_B_ne_zero`, there are at least `r` points `t` with
`A(t) = y` and `B(t) = x`. -/
theorem le_card_filter_roots [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {r : ℕ}
    (hr : 0 < r) (hrL : (r : L) = 0) {η ξ c : L} {Q P : L[X]} (hQη : ¬ Q.IsRoot η)
    (hPξ : ¬ P.IsRoot ξ) (hQ : Q.Separable) (hP : P.Separable)
    (hGe : G = (X - C η) * Q ^ r + C c) (hHe : H = (X - C ξ) * P ^ r + C c) {x y : L}
    (hx : P.IsRoot x) (hy : Q.IsRoot y) :
    r ≤ ((A - C y).roots.toFinset.filter (fun t ↦ B.eval t = x)).card := by
  have hGy : G.eval y = c := by simp [hGe, hy.eq_zero, zero_pow hr.ne']
  have hHx : H.eval x = c := by simp [hHe, hx.eq_zero, zero_pow hr.ne']
  have hsum := h.sum_rootMultiplicity_B (hHx.trans hGy.symm)
  rw [hGy, hGe, rootMultiplicity_sub_C_eq_self hQ hQη hy] at hsum
  rw [← hsum]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun t ht ↦ ?_).trans (by rw [smul_eq_mul, mul_one])
  obtain ⟨hAt, hBt⟩ := Finset.mem_filter.1 ht
  have hB' := h.eval_derivative_B_ne_zero hHp hr hrL hQη hPξ hQ hP hGe hHe hx hy
    ((mem_roots_sub_C_iff h.natDegree_A_pos).1 hAt) hBt
  have hd : derivative (B - C x) ≠ 0 := by
    rw [derivative_sub, derivative_C, sub_zero]
    exact h.derivative_B
  have h1 := sub_one_le_rootMultiplicity_derivative hd t
  rw [derivative_sub, derivative_C, sub_zero, rootMultiplicity_eq_zero hB', eval_sub,
    eval_C, hBt, sub_self, C_0, sub_zero] at h1
  omega

/-- **The branch at an unramified point** (Schinzel, proof of Lemma 12, p. 40). In the setting
of `POLY.Polynomial.RittEquation.eval_derivative_B_ne_zero`, let `P(x₀ + X) = X Φ` and let `t` be
a point over `(x₀, y₀)`. Then there are power series `τ` with `τ(0) = t`, `τ'(0) ≠ 0`,
`B(τ) = x₀ + X`, and `T` with `T(0) ≠ 0`, `A(τ) = η + (x₀ - ξ + X) T^r` and `T Q(A(τ)) = X Φ`. -/
theorem exists_branch [IsAlgClosed L] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {r : ℕ}
    (hr : 0 < r) (hrL : (r : L) = 0) {η ξ c : L} {Q P : L[X]} (hQη : ¬ Q.IsRoot η)
    (hPξ : ¬ P.IsRoot ξ) (hQ : Q.Separable) (hP : P.Separable)
    (hGe : G = (X - C η) * Q ^ r + C c) (hHe : H = (X - C ξ) * P ^ r + C c) {x₀ y₀ t : L}
    (hx₀ : P.IsRoot x₀) (hy₀ : Q.IsRoot y₀) {Φ : L⟦X⟧}
    (hΦ : aeval (PowerSeries.C x₀ + PowerSeries.X) P = PowerSeries.X * Φ)
    (hΦ0 : PowerSeries.constantCoeff Φ ≠ 0) (hAt : A.eval t = y₀) (hBt : B.eval t = x₀) :
    ∃ τ T : L⟦X⟧, PowerSeries.constantCoeff τ = t ∧ PowerSeries.coeff 1 τ ≠ 0 ∧
      aeval τ B = PowerSeries.C x₀ + PowerSeries.X ∧
      aeval τ A = PowerSeries.C η + (PowerSeries.C (x₀ - ξ) + PowerSeries.X) * T ^ r ∧
      PowerSeries.constantCoeff T ≠ 0 ∧ T * aeval (aeval τ A) Q = PowerSeries.X * Φ := by
  obtain ⟨τ, hτ0, hτ1, hτB⟩ := exists_aeval_eq_C_add_X
    (h.eval_derivative_B_ne_zero hHp hr hrL hQη hPξ hQ hP hGe hHe hx₀ hy₀ hAt hBt)
  rw [hBt] at hτB
  have hUV : (A - C η) * (Q.comp A) ^ r = (B - C ξ) * (P.comp B) ^ r := by
    have := h.comp_eq
    rw [hGe, hHe] at this
    simpa only [add_comp, mul_comp, sub_comp, X_comp, C_comp, pow_comp, add_left_inj] using this
  have he := congrArg (aeval τ) hUV
  simp only [map_mul, map_sub, map_pow, aeval_C, aeval_comp, hτB, hΦ,
    powerSeries_algebraMap_eq] at he
  have hY : PowerSeries.constantCoeff (aeval τ A) ≠ η := by
    rw [constantCoeff_aeval, hτ0, hAt]
    exact fun e ↦ hQη (e ▸ hy₀)
  have ha : PowerSeries.constantCoeff (PowerSeries.C (x₀ - ξ) + PowerSeries.X) ≠ 0 := by
    rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    exact sub_ne_zero.2 fun e ↦ hPξ (e ▸ hx₀)
  obtain ⟨T, hT0, hTY, hTQ⟩ := POLY.PowerSeries.exists_branch_function hr hY ha hΦ0
    (by rw [he, map_sub]; ring)
  exact ⟨τ, T, hτ0, hτ1, hτB, hTY, hT0, hTQ⟩

/-- **Schinzel, Lemma 12, first part** (pp. 39–42): in the second alternative of Schinzel's
Lemma 11, `r = 2`. Over a pair of roots `(x₀, y₀)` of `P` and `Q` there are `r` unramified
points (`POLY.Polynomial.RittEquation.le_card_filter_roots`); the branches of the curve through
them are distinct (`L(A, B) = L(t)`), while for `r > 2` Schinzel's coefficient comparison
(`POLY.PowerSeries.branch_triple`) allows at most two of them. -/
theorem eq_two_of_eq_mul_pow [IsAlgClosed L] (h : RittEquation m n G A H B) (hm : 1 < m)
    (hn : 1 < n) (_hGp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → G - C c ≠ C κ * W ^ q)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {r : ℕ}
    {η ξ c : L} {Q P : L[X]} (hr : 1 < r) (hchar : ringChar L ∣ r) (hQη : ¬ Q.IsRoot η)
    (hPξ : ¬ P.IsRoot ξ) (hQ : Q.Separable) (hP : P.Separable) (hGe : G = (X - C η) * Q ^ r + C c)
    (hHe : H = (X - C ξ) * P ^ r + C c) : r = 2 := by
  classical
  by_contra hr2
  set p := ringChar L
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at hchar; omega
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero L p).resolve_right hp0⟩
  have hrL : (r : L) = 0 := (ringChar.spec L r).2 hchar
  have hk : 0 < r.factorization p := (Fact.out : p.Prime).factorization_pos_of_dvd (by omega) hchar
  have hrk : p ^ r.factorization p * (r / p ^ r.factorization p) = r :=
    Nat.ordProj_mul_ordCompl_eq_self r p
  -- degrees and `L(A, B) = L(t)`
  have hdeg : ∀ {F V : L[X]} {z d : L}, V ≠ 0 → F = (X - C z) * V ^ r + C d →
      F.natDegree = 1 + r * V.natDegree := fun {F V z d} hV hF ↦ by
    rw [hF, natDegree_add_C, natDegree_mul (X_sub_C_ne_zero z) (pow_ne_zero _ hV),
      natDegree_X_sub_C, natDegree_pow]
  have hG := hdeg hQ.ne_zero hGe
  have hH := hdeg hP.ne_zero hHe
  rw [h.natDegree_G] at hG
  rw [h.natDegree_H] at hH
  have hcast : ∀ d : ℕ, ((1 + r * d : ℕ) : L) ≠ 0 := fun d ↦ by
    rw [Nat.cast_add, Nat.cast_mul, hrL, zero_mul, add_zero, Nat.cast_one]
    exact one_ne_zero
  have htop := POLY.RatFunc.adjoin_pair_eq_top_of_comp_eq h.natDegree_A_pos h.natDegree_B_pos
    (by rw [h.natDegree_A, h.natDegree_B]; exact h.coprime.symm) h.comp_eq
    (by rw [natDegree_comp, h.natDegree_G, h.natDegree_A]; exact Nat.mul_pos h.pos_m h.pos_n)
    (by rw [natDegree_comp, h.natDegree_G, h.natDegree_A, Nat.cast_mul, hG, hH]
        exact mul_ne_zero (hcast _) (hcast _))
  have hdQ : Q.natDegree ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hG; omega
  have hdP : P.natDegree ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hH; omega
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hP.ne_zero]; exact_mod_cast hdP)
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root Q (by
    rw [degree_eq_natDegree hQ.ne_zero]; exact_mod_cast hdQ)
  -- `P(x₀ + X) = X Φ`
  obtain ⟨Φ, hΦe, hΦ0⟩ := POLY.PowerSeries.exists_aeval_sub_aeval_eq P
    (Y₁ := PowerSeries.C x₀ + PowerSeries.X) (Y₂ := PowerSeries.C x₀) (by simp)
  have hP0 : aeval (PowerSeries.C x₀) P = 0 := by
    rw [← powerSeries_algebraMap_eq, aeval_algebraMap_apply, coe_aeval_eq_eval, hx₀.eq_zero,
      map_zero]
  rw [hP0, sub_zero, add_sub_cancel_left] at hΦe
  rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at hΦ0
  have hΦ0' : PowerSeries.constantCoeff Φ ≠ 0 :=
    hΦ0 ▸ hP.eval₂_derivative_ne_zero (RingHom.id L) hx₀
  -- three points over `(x₀, y₀)` and their branches
  obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.1
    (lt_of_lt_of_le (by omega : 2 < r)
      (h.le_card_filter_roots hHp (by omega) hrL hQη hPξ hQ hP hGe hHe hx₀ hy₀))
  have hbr := fun t (ht : t ∈ (A - C y₀).roots.toFinset.filter (fun t ↦ B.eval t = x₀)) ↦
    h.exists_branch hHp (by omega) hrL hQη hPξ hQ hP hGe hHe hx₀ hy₀ hΦe hΦ0'
      ((mem_roots_sub_C_iff h.natDegree_A_pos).1 (Finset.mem_filter.1 ht).1)
      (Finset.mem_filter.1 ht).2
  obtain ⟨τ₁, T₁, c₁, d₁, b₁, a₁, u₁, q₁⟩ := hbr t₁ h₁
  obtain ⟨τ₂, T₂, c₂, d₂, b₂, a₂, u₂, q₂⟩ := hbr t₂ h₂
  obtain ⟨τ₃, T₃, c₃, d₃, b₃, a₃, u₃, q₃⟩ := hbr t₃ h₃
  have hinj : ∀ {τ τ' T T' : L⟦X⟧}, PowerSeries.coeff 1 τ ≠ 0 → PowerSeries.coeff 1 τ' ≠ 0 →
      aeval τ B = aeval τ' B →
      aeval τ A = PowerSeries.C η + (PowerSeries.C (x₀ - ξ) + PowerSeries.X) * T ^ r →
      aeval τ' A = PowerSeries.C η + (PowerSeries.C (x₀ - ξ) + PowerSeries.X) * T' ^ r →
      T = T' → PowerSeries.constantCoeff τ = PowerSeries.constantCoeff τ' :=
    fun hd hd' hB hA hA' hT ↦ by
      rw [eq_of_aeval_eq_of_coeff_one_ne_zero htop hd hd' (by rw [hA, hA', hT]) hB]
  refine POLY.PowerSeries.branch_triple (p := p) (k := r.factorization p)
    (r' := r / p ^ r.factorization p) hk (η := η) (a := PowerSeries.C (x₀ - ξ) + PowerSeries.X)
    (by rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        exact sub_ne_zero.2 fun (e : x₀ = ξ) ↦ hPξ (e ▸ hx₀)) hΦ0'
    (hQ.eval₂_derivative_ne_zero (RingHom.id L) hy₀) (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) ?_
    (fun e ↦ h₁₂ (by rw [← c₁, ← c₂]; exact hinj d₁ d₂ (b₁.trans b₂.symm) a₁ a₂ e))
    (fun e ↦ h₁₃ (by rw [← c₁, ← c₃]; exact hinj d₁ d₃ (b₁.trans b₃.symm) a₁ a₃ e))
    (fun e ↦ h₂₃ (by rw [← c₂, ← c₃]; exact hinj d₂ d₃ (b₂.trans b₃.symm) a₂ a₃ e))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro T (rfl | rfl | rfl)
  · exact ⟨u₁, by rw [hrk, ← a₁, constantCoeff_aeval, c₁, (Finset.mem_filter.1 h₁).1 |>
      (mem_roots_sub_C_iff h.natDegree_A_pos).1], by rw [hrk, ← a₁]; exact q₁⟩
  · exact ⟨u₂, by rw [hrk, ← a₂, constantCoeff_aeval, c₂, (Finset.mem_filter.1 h₂).1 |>
      (mem_roots_sub_C_iff h.natDegree_A_pos).1], by rw [hrk, ← a₂]; exact q₂⟩
  · exact ⟨u₃, by rw [hrk, ← a₃, constantCoeff_aeval, c₃, (Finset.mem_filter.1 h₃).1 |>
      (mem_roots_sub_C_iff h.natDegree_A_pos).1], by rw [hrk, ← a₃]; exact q₃⟩

end RittEquation

end Polynomial

end POLY
