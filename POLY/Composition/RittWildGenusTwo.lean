/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.RittWildGenusCount
public import POLY.Composition.DicksonPell

import POLY.Composition.Descent

/-!
# Ritt's second theorem without power fibres: two critical values

Let `L` be algebraically closed and `G ∘ A = H ∘ B` as in `POLY.Polynomial.RittEquation`, with
`m, n > 1` and no `G - c`, `H - c` a constant times a prime power. By the genus count
(`POLY.Polynomial.RittEquation.card_filter_not_dvd_le_one`), over a critical value `λ = G(y)`
of `G` all roots of `H - λ` but one have multiplicity divisible by `r(y)`. If `G` has two
distinct critical values `λ₁ ≠ λ₂`, a degree count on `H'` shows `H - λᵢ = κ (x - xᵢ) Hᵢ²`
with `deg Hᵢ = (n - 1)/2` and `char L ≠ 2`, so `H` is a Dickson polynomial up to linear maps;
by symmetry so is `G`, with the same outer linear map (Schinzel, proof of Lemma 11,
pp. 37–38).

## Main results

* `POLY.Polynomial.eq_comp_dickson_of_sub_C_eq`: Schinzel's Lemma 4 with the outer linear map
  `x ↦ (λ₁ - λ₂)/4 · x + (λ₁ + λ₂)/2` made explicit.
* `POLY.Polynomial.RittEquation.exists_sub_C_eq_mul_pow`: the shape of `H - λ` over a critical
  value `λ` of `G`.
* `POLY.Polynomial.RittEquation.eq_dickson_of_two_critical_values`: the Dickson case of
  Schinzel's Lemma 11.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemma 4 and proof of Lemma 11, pp. 27–28 and 35–38.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Field

variable {K : Type*} [Field K]

/-- **Two square fibres with explicit outer map** (Schinzel, Lemma 4). Over an algebraically
closed field of characteristic different from `2`, let `f` have odd degree `N ≥ 3` with
`f - c₁ = α (x - η₁) G₁²`, `f - c₂ = α (x - η₂) G₂²`, `c₁ ≠ c₂` and `deg G₁ G₂ ≤ N - 1`. Then
`f = ℓ ∘ D_N(x, 1) ∘ μ` with `μ` linear and `ℓ(x) = (c₁ - c₂)/4 · x + (c₁ + c₂)/2`. -/
theorem eq_comp_dickson_of_sub_C_eq [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {f G₁ G₂ : K[X]}
    {α c₁ c₂ η₁ η₂ : K} (hn : 3 ≤ f.natDegree) (hodd : Odd f.natDegree) (hc : c₁ ≠ c₂)
    (h₁ : f - C c₁ = C α * (X - C η₁) * G₁ ^ 2) (h₂ : f - C c₂ = C α * (X - C η₂) * G₂ ^ 2)
    (hG : (G₁ * G₂).natDegree ≤ f.natDegree - 1) :
    ∃ μ : K[X], μ.natDegree = 1 ∧
      f = (C ((c₁ - c₂) / 4) * X + C ((c₁ + c₂) / 2)).comp ((dickson 1 1 f.natDegree).comp μ) := by
  set N := f.natDegree
  set c₀ := (c₁ + c₂) / 2
  set d := (c₁ - c₂) / 2
  have h4 : (4 : K) ≠ 0 := by
    have h22 : (2 : K) * 2 = 4 := by norm_num
    exact h22 ▸ mul_ne_zero h2 h2
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.2 hc) h2
  set u := f - C c₀
  have hu : u.natDegree = N := natDegree_sub_C
  have hu1 : f - C c₁ = u - C d := by
    rw [sub_sub, ← C_add]
    congr 2
    simp only [c₀, d]
    field_simp
    ring
  have hu2 : f - C c₂ = u + C d := by
    rw [sub_add, ← C_sub]
    congr 2
    simp only [c₀, d]
    field_simp
    ring
  set Q := G₁ * G₂
  have key : u ^ 2 - C (d ^ 2) = C (α ^ 2) * ((X - C η₁) * (X - C η₂)) * Q ^ 2 := by
    have : u ^ 2 - C (d ^ 2) = (u - C d) * (u + C d) := by rw [map_pow]; ring
    rw [this, ← hu1, ← hu2, h₁, h₂, map_pow]
    ring
  have hη : η₁ ≠ η₂ := by
    intro heq
    rw [← heq] at key
    have hsq : u ^ 2 - (C α * (X - C η₁) * Q) ^ 2 = C (d ^ 2) := by
      simp only [map_pow] at key ⊢
      linear_combination key
    have := natDegree_eq_zero_of_sq_sub_sq_eq_C h2 (pow_ne_zero 2 hd) hsq
    omega
  -- move `η₁, η₂` to `2, -2`
  set l := (η₁ - η₂) / 4
  set b := (η₁ + η₂) / 2
  have hl : l ≠ 0 := div_ne_zero (sub_ne_zero.2 hη) h4
  set q := C l * X + C b
  have hq : q.natDegree = 1 := natDegree_linear hl
  have key' : ∀ x : K, (u.comp q).eval x ^ 2 - d ^ 2 =
      α ^ 2 * l ^ 2 * (x ^ 2 - 4) * (Q.comp q).eval x ^ 2 := by
    intro x
    have := congrArg (eval (l * x + b)) key
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X] at this
    have hx : q.eval x = l * x + b := by simp [q]
    rw [eval_comp, eval_comp, hx, this]
    generalize eval (l * x + b) Q = v
    simp only [l, b]
    field_simp
    ring
  set P := C (2 / d) * u.comp q
  set R := C (2 * α * l / d) * Q.comp q
  have hPell : P ^ 2 - (X ^ 2 - C 4) * R ^ 2 = C 4 := by
    refine funext fun x ↦ ?_
    simp only [P, R, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    have := key' x
    field_simp
    linear_combination 4 * this
  have hP : P.natDegree = N := by
    rw [natDegree_C_mul (div_ne_zero h2 hd), natDegree_comp, hq, mul_one, hu]
  have hR : R.natDegree ≤ N - 1 :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_comp, hq, mul_one]; exact hG)
  obtain ⟨ε, hε, hPε⟩ := eq_C_mul_dickson_of_sq_sub_mul_sq h2 (by omega) hP hR hPell
  have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε; norm_num at hε
  -- `ε Dₙ(x) = Dₙ(ε x)` for odd `N`
  have hεN : ε ^ N = ε := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_succ, pow_mul, hε, one_pow, one_mul]
  have hD : (dickson 1 (1 : K) N).comp (C ε * X) = C ε * dickson 1 1 N := by
    have := dickson_one_comp_C_mul_X ε (1 : K) N
    rwa [hε, mul_one, hεN] at this
  have huq : u.comp q = C (d / 2) * (dickson 1 1 N).comp (C ε * X) := by
    have h1 : d / 2 * (2 / d) = 1 := by field_simp
    have : u.comp q = C (d / 2) * P := by rw [← mul_assoc, ← C_mul, h1, C_1, one_mul]
    rw [this, hPε, hD]
  -- undo the change of variable
  set qi := C l⁻¹ * (X - C b)
  have hqq : q.comp qi = X := by
    simp only [q, qi, add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
    ring
  have hqi : qi.natDegree = 1 := by
    rw [natDegree_C_mul (inv_ne_zero hl), natDegree_X_sub_C]
  refine ⟨(C ε * X).comp qi, by rw [natDegree_comp, natDegree_C_mul_X ε hε0, hqi], ?_⟩
  have hf : f = (u.comp q).comp qi + C c₀ := by
    rw [comp_assoc, hqq, comp_X, sub_add_cancel]
  have hℓ : ∀ p : K[X], (C ((c₁ - c₂) / 4) * X + C c₀).comp p = C (d / 2) * p + C c₀ := by
    intro p
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp]
    congr 3
    simp only [d]
    rw [div_div]
    norm_num
  rw [hℓ, hf, huq, mul_comp, C_comp, comp_assoc]

end Field

section RittEquation

variable {L : Type*} [Field L] {m n : ℕ} {G A H B : L[X]}

/-- `X - x` is coprime to every power of `W` when `W(x) ≠ 0`. -/
theorem isCoprime_X_sub_C_pow_pow {W : L[X]} {x : L} (hW : ¬ W.IsRoot x) (a b : ℕ) :
    IsCoprime ((X - C x) ^ a) (W ^ b) :=
  (((irreducible_X_sub_C x).coprime_iff_not_dvd).2 fun h ↦ hW (dvd_iff_isRoot.1 h)).pow

/-- Two fibres `H - c₁`, `H - c₂` with `c₁ ≠ c₂` are coprime. -/
theorem isCoprime_sub_C_sub_C (H : L[X]) {c₁ c₂ : L} (hc : c₁ ≠ c₂) :
    IsCoprime (H - C c₁) (H - C c₂) := by
  have hd : c₂ - c₁ ≠ 0 := sub_ne_zero.2 hc.symm
  refine ⟨C (c₂ - c₁)⁻¹, -C (c₂ - c₁)⁻¹, ?_⟩
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, ← C_sub, ← C_mul,
    inv_mul_cancel₀ hd, C_1]

/-- If `F = κ (x - a)^s W^r`, then `(x - a)^(s - 1) W^(r - 1)` divides `F'`. -/
theorem mul_pow_sub_one_dvd_derivative {F W : L[X]} {κ a : L} {s r : ℕ} (hW : ¬ W.IsRoot a)
    (hF : F = C κ * (X - C a) ^ s * W ^ r) :
    (X - C a) ^ (s - 1) * W ^ (r - 1) ∣ derivative F := by
  refine (isCoprime_X_sub_C_pow_pow hW _ _).mul_dvd
    (pow_sub_one_dvd_derivative_of_pow_dvd ⟨C κ * W ^ r, by rw [hF]; ring⟩)
    (pow_sub_one_dvd_derivative_of_pow_dvd ⟨C κ * (X - C a) ^ s, by rw [hF]; ring⟩)

namespace RittEquation

/-- **The fibre of `H` over a critical value of `G`** (Schinzel, proof of Lemma 11, Case 2).
If no `H - c` is a constant times a prime power and `r = r(y) ≥ 2`, then
`H - G(y) = κ (x - x₀)^s W^r` with `W` monic, `W(x₀) ≠ 0` and `s ≥ 1` the multiplicity of `x₀`. -/
theorem exists_sub_C_eq_mul_pow [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q) {y : L}
    (hr : 2 ≤ (G - C (G.eval y)).rootMultiplicity y) :
    ∃ (x : L) (W : L[X]), W.Monic ∧ ¬ W.IsRoot x ∧
      0 < (H - C (G.eval y)).rootMultiplicity x ∧
      H - C (G.eval y) = C H.leadingCoeff * (X - C x) ^ (H - C (G.eval y)).rootMultiplicity x *
        W ^ (G - C (G.eval y)).rootMultiplicity y := by
  set F := H - C (G.eval y)
  set r := (G - C (G.eval y)).rootMultiplicity y
  set T := F.roots.toFinset.filter fun x ↦ ¬ r ∣ F.rootMultiplicity x
  have hT : T.card ≤ 1 := h.card_filter_not_dvd_le_one hHp hr
  have hT0 : T.Nonempty := by
    by_contra h0
    refine not_forall_dvd_rootMultiplicity hHp (G.eval y) hr fun x hx ↦ by_contra fun hx' ↦ h0
      ⟨x, Finset.mem_filter.2 ⟨hx, hx'⟩⟩
  obtain ⟨x, hTx⟩ := Finset.card_eq_one.1 (by have := hT0.card_pos; omega : T.card = 1)
  have hxT : x ∈ T := hTx ▸ Finset.mem_singleton_self x
  have hF0 : F ≠ 0 := sub_C_ne_zero_of_natDegree_pos h.natDegree_H_pos _
  have hxr : F.IsRoot x := isRoot_of_mem_roots (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hxT).1)
  obtain ⟨W, hWm, hFe⟩ := exists_eq_C_mul_X_sub_C_pow_mul_pow (F := F) (n := r) (y₀ := x)
    fun x' hx' hne ↦ by
      by_contra hd
      exact hne (Finset.mem_singleton.1 (hTx ▸ Finset.mem_filter.2 ⟨hx', hd⟩))
  rw [leadingCoeff_sub_C_of_pos h.natDegree_H_pos] at hFe
  refine ⟨x, W, hWm, fun hWx ↦ ?_, (rootMultiplicity_pos hF0).2 hxr, hFe⟩
  obtain ⟨k, hk⟩ : ∃ k, F.rootMultiplicity x = k := ⟨_, rfl⟩
  rw [hk] at hFe
  have hdvd : (X - C x) ^ (k + 1) ∣ F := by
    rw [hFe, pow_succ]
    have hr0 : r ≠ 0 := Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le two_pos hr)
    refine (mul_dvd_mul_left _ ((dvd_iff_isRoot.2 hWx).trans (dvd_pow_self W hr0))).trans ?_
    exact ⟨C H.leadingCoeff, by ring⟩
  have := (le_rootMultiplicity_iff hF0).2 hdvd
  omega

/-- **Two critical values of `G`** (Schinzel, proof of Lemma 11, p. 37). If no `H - c` is a
constant times a prime power, `n > 1`, and `G` has critical points `y₁, y₂` with
`G(y₁) ≠ G(y₂)`, then `char L ≠ 2` and `H - G(yᵢ) = κ (x - xᵢ) Wᵢ²` with `2 deg Wᵢ = n - 1`. -/
theorem exists_sub_C_eq_mul_sq [IsAlgClosed L] [DecidableEq L] (h : RittEquation m n G A H B)
    (hn : 1 < n) (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q)
    {y₁ y₂ : L} (hr₁ : 2 ≤ (G - C (G.eval y₁)).rootMultiplicity y₁)
    (hr₂ : 2 ≤ (G - C (G.eval y₂)).rootMultiplicity y₂) (hne : G.eval y₁ ≠ G.eval y₂) :
    (2 : L) ≠ 0 ∧ ∃ (x₁ x₂ : L) (W₁ W₂ : L[X]),
      H - C (G.eval y₁) = C H.leadingCoeff * (X - C x₁) * W₁ ^ 2 ∧
      H - C (G.eval y₂) = C H.leadingCoeff * (X - C x₂) * W₂ ^ 2 ∧
      2 * W₁.natDegree = n - 1 ∧ 2 * W₂.natDegree = n - 1 := by
  obtain ⟨x₁, W₁, hW₁m, hW₁x, hs₁, hF₁⟩ := h.exists_sub_C_eq_mul_pow hHp hr₁
  obtain ⟨x₂, W₂, hW₂m, hW₂x, hs₂, hF₂⟩ := h.exists_sub_C_eq_mul_pow hHp hr₂
  set s₁ := (H - C (G.eval y₁)).rootMultiplicity x₁
  set s₂ := (H - C (G.eval y₂)).rootMultiplicity x₂
  set r₁ := (G - C (G.eval y₁)).rootMultiplicity y₁
  set r₂ := (G - C (G.eval y₂)).rootMultiplicity y₂
  set κ := H.leadingCoeff
  have hκ : κ ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt h.natDegree_H_pos)
  have hdeg : ∀ {c : L} {x : L} {W : L[X]} {s r : ℕ}, W.Monic →
      H - C c = C κ * (X - C x) ^ s * W ^ r → n = s + r * W.natDegree := by
    intro c x W s r hWm hF
    have := congrArg natDegree hF
    rwa [natDegree_sub_C, h.natDegree_H, mul_assoc, natDegree_C_mul hκ,
      ((monic_X_sub_C x).pow s).natDegree_mul (hWm.pow r), natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, mul_one] at this
  have hn₁ := hdeg hW₁m hF₁
  have hn₂ := hdeg hW₂m hF₂
  have hH' : derivative H ≠ 0 := h.derivative_H
  have hd : ∀ {c : L}, derivative (H - C c) = derivative H := fun {c} ↦ by
    rw [derivative_sub, derivative_C, sub_zero]
  have hcop := isCoprime_sub_C_sub_C H hne
  -- the degree count on `H'`
  have hD₁ := mul_pow_sub_one_dvd_derivative hW₁x hF₁
  have hD₂ := mul_pow_sub_one_dvd_derivative hW₂x hF₂
  rw [hd] at hD₁ hD₂
  have hDD : ((X - C x₁) ^ (s₁ - 1) * W₁ ^ (r₁ - 1)) * ((X - C x₂) ^ (s₂ - 1) * W₂ ^ (r₂ - 1)) ∣
      derivative H := by
    refine IsCoprime.mul_dvd ?_ hD₁ hD₂
    refine (hcop.of_isCoprime_of_dvd_left ⟨C κ * (X - C x₁) * W₁, ?_⟩).of_isCoprime_of_dvd_right
      ⟨C κ * (X - C x₂) * W₂, ?_⟩
    · rw [hF₁]
      calc C κ * (X - C x₁) ^ s₁ * W₁ ^ r₁ =
          C κ * (X - C x₁) ^ (s₁ - 1 + 1) * W₁ ^ (r₁ - 1 + 1) := by
            rw [Nat.sub_add_cancel hs₁, Nat.sub_add_cancel (by omega)]
        _ = _ := by ring
    · rw [hF₂]
      calc C κ * (X - C x₂) ^ s₂ * W₂ ^ r₂ =
          C κ * (X - C x₂) ^ (s₂ - 1 + 1) * W₂ ^ (r₂ - 1 + 1) := by
            rw [Nat.sub_add_cancel hs₂, Nat.sub_add_cancel (by omega)]
        _ = _ := by ring
  have hle := natDegree_le_of_dvd hDD hH'
  have hH'n : (derivative H).natDegree ≤ n - 1 := by
    have := natDegree_derivative_le H
    rwa [h.natDegree_H] at this
  rw [((((monic_X_sub_C x₁).pow _).mul (hW₁m.pow _))).natDegree_mul
      (((monic_X_sub_C x₂).pow _).mul (hW₂m.pow _)),
    ((monic_X_sub_C x₁).pow _).natDegree_mul (hW₁m.pow _),
    ((monic_X_sub_C x₂).pow _).natDegree_mul (hW₂m.pow _), natDegree_pow, natDegree_pow,
    natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C] at hle
  set k₁ := W₁.natDegree
  set k₂ := W₂.natDegree
  have e₁ : (r₁ - 1) * k₁ + k₁ = r₁ * k₁ := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have e₂ : (r₂ - 1) * k₂ + k₂ = r₂ * k₂ := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have f₁ : 2 * k₁ ≤ r₁ * k₁ := Nat.mul_le_mul_right _ hr₁
  have f₂ : 2 * k₂ ≤ r₂ * k₂ := Nat.mul_le_mul_right _ hr₂
  have hk₁ : 2 * k₁ = n - 1 := by omega
  have hk₂ : 2 * k₂ = n - 1 := by omega
  have hs₁1 : s₁ = 1 := by omega
  have hs₂1 : s₂ = 1 := by omega
  have hk₁0 : 0 < k₁ := by omega
  have hk₂0 : 0 < k₂ := by omega
  have hr₁2 : r₁ = 2 := Nat.eq_of_mul_eq_mul_right hk₁0 (by omega)
  have hr₂2 : r₂ = 2 := Nat.eq_of_mul_eq_mul_right hk₂0 (by omega)
  rw [hs₁1, hr₁2, pow_one] at hF₁
  rw [hs₂1, hr₂2, pow_one] at hF₂
  refine ⟨fun h2 ↦ ?_, x₁, x₂, W₁, W₂, hF₁, hF₂, hk₁, hk₂⟩
  -- in characteristic `2`, `Wᵢ²` divides `H'`
  have hsq : ∀ {c x : L} {W : L[X]}, H - C c = C κ * (X - C x) * W ^ 2 →
      derivative H = C κ * W ^ 2 := fun {c x W} hF ↦ by
    rw [← hd (c := c), hF, derivative_mul, derivative_mul, derivative_pow, derivative_C,
      derivative_sub, derivative_X, derivative_C, Nat.cast_ofNat, h2, C_0]
    ring
  have hW : W₁ ^ 2 * W₂ ^ 2 ∣ derivative H := by
    refine IsCoprime.mul_dvd ?_ ⟨C κ, by rw [hsq hF₁]; ring⟩ ⟨C κ, by rw [hsq hF₂]; ring⟩
    refine (hcop.of_isCoprime_of_dvd_left ⟨C κ * (X - C x₁), ?_⟩).of_isCoprime_of_dvd_right
      ⟨C κ * (X - C x₂), ?_⟩
    · rw [hF₁]; ring
    · rw [hF₂]; ring
  have := natDegree_le_of_dvd hW hH'
  rw [(hW₁m.pow 2).natDegree_mul (hW₂m.pow 2), natDegree_pow, natDegree_pow] at this
  omega

/-- A root `x` of `W`, where `H - c = κ (x - a) W²`, is a critical point of `H` over `c`. -/
private theorem two_le_rootMultiplicity_of_isRoot (h : RittEquation m n G A H B) {c κ a x : L}
    {W : L[X]} (hF : H - C c = C κ * (X - C a) * W ^ 2) (hx : W.IsRoot x) :
    H.eval x = c ∧ 2 ≤ (H - C (H.eval x)).rootMultiplicity x := by
  have hc : H.eval x = c := by
    have := congrArg (eval x) hF
    rwa [eval_sub, eval_C, eval_mul, eval_pow, hx.eq_zero, zero_pow two_ne_zero, mul_zero,
      sub_eq_zero] at this
  refine ⟨hc, ?_⟩
  rw [hc, le_rootMultiplicity_iff (sub_C_ne_zero_of_natDegree_pos h.natDegree_H_pos c), hF]
  exact (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 hx) 2).mul_left _

/-- **The Dickson case of Schinzel's Lemma 11** (p. 38). Let `m, n > 1`, assume that no `G - c`
and no `H - c` is a constant times a prime power, and that `G` has critical points `y₁, y₂`
with `G(y₁) ≠ G(y₂)`. Then `G = ℓ ∘ D_m(x, 1) ∘ μ₁` and `H = ℓ ∘ D_n(x, 1) ∘ μ₂` with
`ℓ, μ₁, μ₂` linear. -/
theorem eq_dickson_of_two_critical_values [IsAlgClosed L] [DecidableEq L]
    (h : RittEquation m n G A H B) (hm : 1 < m) (hn : 1 < n)
    (hGp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → G - C c ≠ C κ * W ^ q)
    (hHp : ∀ (c κ : L) (W : L[X]) (q : ℕ), q.Prime → H - C c ≠ C κ * W ^ q)
    {y₁ y₂ : L} (hr₁ : 2 ≤ (G - C (G.eval y₁)).rootMultiplicity y₁)
    (hr₂ : 2 ≤ (G - C (G.eval y₂)).rootMultiplicity y₂) (hne : G.eval y₁ ≠ G.eval y₂) :
    ∃ l₁ μ₁ μ₂ : L[X], l₁.natDegree = 1 ∧ μ₁.natDegree = 1 ∧ μ₂.natDegree = 1 ∧
      G = l₁.comp ((dickson 1 1 m).comp μ₁) ∧ H = l₁.comp ((dickson 1 1 n).comp μ₂) := by
  obtain ⟨h2, x₁, x₂, W₁, W₂, hF₁, hF₂, hk₁, hk₂⟩ := h.exists_sub_C_eq_mul_sq hn hHp hr₁ hr₂ hne
  set c₁ := G.eval y₁
  set c₂ := G.eval y₂
  have h4 : (4 : L) ≠ 0 := by
    have h22 : (2 : L) * 2 = 4 := by norm_num
    exact h22 ▸ mul_ne_zero h2 h2
  set ℓ := C ((c₁ - c₂) / 4) * X + C ((c₁ + c₂) / 2)
  have hℓ : ℓ.natDegree = 1 := natDegree_linear (div_ne_zero (sub_ne_zero.2 hne) h4)
  -- `H` is a Dickson polynomial
  have hWW : ∀ {V₁ V₂ : L[X]} {N : ℕ}, 2 * V₁.natDegree = N - 1 → 2 * V₂.natDegree = N - 1 →
      (V₁ * V₂).natDegree ≤ N - 1 := fun h₁ h₂ ↦ natDegree_mul_le.trans (by omega)
  obtain ⟨μ₂, hμ₂, hHe⟩ := eq_comp_dickson_of_sub_C_eq h2 (by rw [h.natDegree_H]; omega)
    (by rw [h.natDegree_H]; exact ⟨W₁.natDegree, by omega⟩) hne hF₁ hF₂
    (by rw [h.natDegree_H]; exact hWW hk₁ hk₂)
  rw [h.natDegree_H] at hHe
  -- critical points of `H` over `c₁` and `c₂`
  obtain ⟨x₁', hx₁'⟩ := IsAlgClosed.exists_root W₁ (by
    rw [degree_eq_natDegree (fun h0 ↦ by rw [h0, natDegree_zero] at hk₁; omega)]
    exact_mod_cast (by omega : W₁.natDegree ≠ 0))
  obtain ⟨x₂', hx₂'⟩ := IsAlgClosed.exists_root W₂ (by
    rw [degree_eq_natDegree (fun h0 ↦ by rw [h0, natDegree_zero] at hk₂; omega)]
    exact_mod_cast (by omega : W₂.natDegree ≠ 0))
  obtain ⟨he₁, hs₁⟩ := two_le_rootMultiplicity_of_isRoot h hF₁ hx₁'
  obtain ⟨he₂, hs₂⟩ := two_le_rootMultiplicity_of_isRoot h hF₂ hx₂'
  obtain ⟨-, η₁, η₂, V₁, V₂, hG₁, hG₂, hl₁, hl₂⟩ :=
    h.symm.exists_sub_C_eq_mul_sq hm hGp hs₁ hs₂ (by rw [he₁, he₂]; exact hne)
  rw [he₁] at hG₁
  rw [he₂] at hG₂
  obtain ⟨μ₁, hμ₁, hGe⟩ := eq_comp_dickson_of_sub_C_eq h2 (by rw [h.natDegree_G]; omega)
    (by rw [h.natDegree_G]; exact ⟨V₁.natDegree, by omega⟩) hne hG₁ hG₂
    (by rw [h.natDegree_G]; exact hWW hl₁ hl₂)
  rw [h.natDegree_G] at hGe
  exact ⟨ℓ, μ₁, μ₂, hℓ, hμ₁, hμ₂, hGe, hHe⟩

end RittEquation

end RittEquation

end Polynomial

end POLY
