/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildGenusOne
public import POLY.Composition.DicksonCharTwo

/-!
# Ritt's second theorem: the exceptional shape `G = (y - η) Q^r + c`

Let `L` be algebraically closed and `G ∘ A = H ∘ B` as in Ritt's second theorem, with no
`G - c` and no `H - c` a constant times a prime power, and
`G = (y - η) Q^r + c`, `H = (x - ξ) P^r + c` with `char L ∣ r`, `Q(η) ≠ 0 ≠ P(ξ)` and `P`, `Q`
separable (the second alternative of Schinzel's Lemma 11). Schinzel's Lemma 12 shows that
`r = 2`, so that `char L = 2`, and that `(y - η)³ Q'(y)² = (x - ξ)³ P'(x)²` for all roots `y` of
`Q` and `x` of `P`.

For the identity we use the parametrization `t ↦ (B(t), A(t))`: the equality case of the genus
count shows that over each root `y` of `Q` the derivative `B'` vanishes only at the point over
`(ξ, y)`, so `A'` and `B'` are nonzero at every point `t` over `(x, y)`. The relations
`(A - η) (Q ∘ A)² = (B - ξ) (P ∘ B)²` and its derivative `A' (Q ∘ A)² = B' (P ∘ B)²` then give
the identity at `t`, as in Schinzel's local computation (41)–(44).

## Main results

* `POLY.Polynomial.RittEquation.eq_two_of_eq_mul_pow`: Schinzel's Lemma 12, `r = 2`.
* `POLY.Polynomial.RittEquation.sum_rootMultiplicity_derivative_B_le`: the equality case of the
  genus count over one fibre of `A`.
* `POLY.Polynomial.RittEquation.cube_mul_sq_eq`, `exists_forall_cube_mul_sq_eq`: Schinzel's
  Lemma 12 for `r = 2`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemma 12, pp. 39–42.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {L : Type*} [Field L]

namespace RittEquation

variable {m n : ℕ} {G A H B : L[X]}

/-- **Schinzel, Lemma 12, first part** (pp. 39–42): in the second alternative of Schinzel's
Lemma 11, `r = 2`. Schinzel's proof expands the branches of `y` at the points over a pair of
roots `(x₀, y₀)` of `P` and `Q` as power series in `u = x - x₀`, and shows for `r > 2` that the
series are determined by `(x₀, y₀)`, contradicting the count of `r` unramified points. -/
theorem eq_two_of_eq_mul_pow [IsAlgClosed L] (h : RittEquation m n G A H B) (hm : 1 < m)
    (hn : 1 < n) (hGp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → G - C c ≠ C κ * W ^ q)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {r : ℕ}
    {η ξ c : L} {Q P : L[X]} (hr : 1 < r) (hchar : ringChar L ∣ r) (hQη : ¬ Q.IsRoot η)
    (hPξ : ¬ P.IsRoot ξ) (hQ : Q.Separable) (hP : P.Separable) (hGe : G = (X - C η) * Q ^ r + C c)
    (hHe : H = (X - C ξ) * P ^ r + C c) : r = 2 := by
  sorry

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
private theorem rootMultiplicity_sub_C_eq [DecidableEq L] {Q : L[X]} {η c : L} (hQ : Q ≠ 0)
    (z : L) :
    ((X - C η) * Q ^ 2 + C c - C c).rootMultiplicity z =
      (if z = η then 1 else 0) + 2 * Q.rootMultiplicity z := by
  rw [add_sub_cancel_right, ← rootMultiplicity_C_mul_X_sub_C_mul_pow one_ne_zero hQ 2 z, C_1,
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

end Polynomial

end POLY
