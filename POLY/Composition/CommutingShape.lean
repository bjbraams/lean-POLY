/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.CommutingCenter
public import POLY.Composition.Descent
public import POLY.Composition.DicksonFactor
public import POLY.Composition.RittSecondNecessity

/-!
# Rigidity of monomials and Dickson polynomials

Coefficient comparisons used in the proof of Ritt's theorem on commuting polynomials. Write
`Dₙ = Dₙ(x, 1)` for the normalized Dickson polynomial.

* For linear `L` and `q ≥ 1`, `L ∘ x^q = x^q ∘ λx` forces `L = λ^q x`; for `q ≥ 3`,
  `L ∘ D_q = D_q ∘ λx` forces moreover `λ² = 1`.
* For `q ≥ 3` a polynomial `L ∘ D_q(c x)` is never of the form `L' ∘ (e x)^q`.
* (Dorfer–Woracek, Lemma 5.3) If `x^s (x + δ)^q` agrees with `c (x + e)^{s+q}` up to terms of
  degree `≤ s`, where `s ≥ 1` and `q ≥ 3`, then `δ = e = 0`.

## Main results

* `POLY.Polynomial.dickson_one_sq_eq`: `Dₙ(x, α²) = αⁿ Dₙ(x/α)`.
* `POLY.Polynomial.eq_C_mul_X_of_comp_X_pow_eq`, `POLY.Polynomial.eq_C_mul_X_of_comp_dickson_eq`:
  rigidity.
* `POLY.Polynomial.comp_dickson_ne_comp_X_pow`: Dickson polynomials are not monomials.
* `POLY.Polynomial.eq_zero_of_X_pow_mul_X_add_C_pow_eq`: Lemma 5.3 of Dorfer–Woracek.

## References

* G. Dorfer and H. Woracek, *Formal power series and some theorems of J. F. Ritt in arbitrary
  characteristic*, Monatsh. Math. 127 (1999), 277–293, Lemma 5.3.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K]

/-- `Dₙ(x, α²) = αⁿ Dₙ(x/α, 1)` for `α ≠ 0`. -/
theorem dickson_one_sq_eq {α : K} (hα : α ≠ 0) (n : ℕ) :
    dickson 1 (α ^ 2) n = (C (α ^ n) * X).comp ((dickson 1 1 n).comp (C α⁻¹ * X)) := by
  have h := congrArg (·.comp (C α⁻¹ * X)) (dickson_one_comp_C_mul_X α (1 : K) n)
  simp only [mul_one, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hα, C_1, one_mul, comp_X] at h
  rw [h, mul_comp, C_comp, X_comp]

/-- The coefficients of `L ∘ W` for linear `L = a x + b` in degrees `k ≥ 1`. -/
theorem coeff_comp_of_natDegree_eq_one {L : K[X]} (hL : L.natDegree = 1) (W : K[X]) {k : ℕ}
    (hk : 1 ≤ k) : (L.comp W).coeff k = L.leadingCoeff * W.coeff k := by
  rw [leadingCoeff, hL]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hL.le]
  rw [add_comp, mul_comp, C_comp, C_comp, X_comp, coeff_add, coeff_C_mul, coeff_C,
    ite_eq_right_of_eq_false _ _ (by simp; omega), add_zero]

/-- The leading coefficient of a linear polynomial is nonzero. -/
theorem leadingCoeff_ne_zero_of_natDegree_eq_one {L : K[X]} (hL : L.natDegree = 1) :
    L.leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hL)

/-- **Rigidity of monomials.** If `L` is linear, `q ≥ 1` and `L ∘ x^q = x^q ∘ λx`, then
`L = λ^q x`. -/
theorem eq_C_mul_X_of_comp_X_pow_eq {L : K[X]} {q : ℕ} {w : K} (hL : L.natDegree = 1)
    (hq : 1 ≤ q) (h : L.comp (X ^ q) = (X ^ q).comp (C w * X)) : L = C (w ^ q) * X := by
  rw [eq_X_add_C_of_natDegree_le_one hL.le] at h ⊢
  simp only [add_comp, mul_comp, C_comp, X_comp, X_pow_comp, mul_pow, ← C_pow] at h
  have h1 := congrArg (fun P : K[X] ↦ P.coeff q) h
  have h0 := congrArg (fun P : K[X] ↦ P.coeff 0) h
  generalize w ^ q = t at h1 h0 ⊢
  simp [show q ≠ 0 by omega, eq_comm (a := 0), coeff_C] at h1 h0
  rw [← h1, h0, C_0, add_zero]

/-- The normalized Dickson polynomial `D_q = D_q(x, 1)` is monic of degree `q` for `q ≥ 1`. -/
theorem coeff_dickson_one_one_self {q : ℕ} (hq : q ≠ 0) :
    (dickson 1 (1 : K) q).coeff q = 1 := by
  have hD := isMonicOfDegree_dickson_one (1 : K) hq
  have := hD.leadingCoeff_eq
  rwa [leadingCoeff, hD.natDegree_eq] at this

/-- The coefficient of `x^{q-2}` in `D_q(x, 1)` is `-q`, for `q ≥ 3`. -/
theorem coeff_dickson_one_one_sub_two {q : ℕ} (hq : 3 ≤ q) :
    (dickson 1 (1 : K) q).coeff (q - 2) = -(q : K) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [show k + 3 - 2 = k + 1 by omega, coeff_dickson_one_sub_two, mul_one]

/-- **Rigidity of Dickson polynomials.** If `L` is linear, `q ≥ 3`, `λ ≠ 0` and
`L ∘ D_q = D_q ∘ λx`, then `λ² = 1` and `L = λ^q x`. -/
theorem eq_C_mul_X_of_comp_dickson_eq [CharZero K] {L : K[X]} {q : ℕ} {w : K} (hL : L.natDegree = 1)
    (hq : 3 ≤ q) (hw : w ≠ 0) (h : L.comp (dickson 1 1 q) = (dickson 1 1 q).comp (C w * X)) :
    w ^ 2 = 1 ∧ L = C (w ^ q) * X := by
  have h1 := congrArg (fun P : K[X] ↦ P.coeff q) h
  have h2 := congrArg (fun P : K[X] ↦ P.coeff (q - 2)) h
  simp only [coeff_comp_of_natDegree_eq_one hL _ (show 1 ≤ q by omega),
    coeff_comp_of_natDegree_eq_one hL _ (show 1 ≤ q - 2 by omega), coeff_comp_C_mul_X,
    coeff_dickson_one_one_self (show q ≠ 0 by omega), coeff_dickson_one_one_sub_two hq,
    mul_one] at h1 h2
  have hq0 : (q : K) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hw2 : w ^ 2 = 1 := by
    have e : w ^ q = w ^ (q - 2) * w ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [h1, e] at h2
    have hwq : w ^ (q - 2) ≠ 0 := pow_ne_zero _ hw
    have : w ^ (q - 2) * (q : K) * (w ^ 2 - 1) = 0 := by linear_combination -h2
    simpa [hwq, hq0, sub_eq_zero] using this
  refine ⟨hw2, ?_⟩
  have hD : (dickson 1 (1 : K) q).comp (C w * X) = C (w ^ q) * dickson 1 1 q := by
    have := dickson_one_comp_C_mul_X w (1 : K) q
    rwa [mul_one, hw2] at this
  rw [hD] at h
  have hL' := eq_X_add_C_of_natDegree_le_one hL.le
  rw [hL', add_comp, mul_comp, C_comp, X_comp, C_comp] at h
  have hlc : L.coeff 1 = w ^ q := by rw [← h1, leadingCoeff, hL]
  rw [hlc] at h
  have h0 : L.coeff 0 = 0 := by
    have := congrArg (fun P : K[X] ↦ P.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_C_zero] at this
    linear_combination this
  rw [hL', hlc, h0, C_0, add_zero]

/-- **Dickson polynomials are not monomials.** For linear `L₁, L₂`, `q ≥ 3` and `c ≠ 0`,
`L₁ ∘ D_q(c x) ≠ L₂ ∘ (e x)^q`. -/
theorem comp_dickson_ne_comp_X_pow [CharZero K] {L₁ L₂ : K[X]} {q : ℕ} {c e : K}
    (hL₁ : L₁.natDegree = 1) (hL₂ : L₂.natDegree = 1) (hq : 3 ≤ q) (hc : c ≠ 0) :
    L₁.comp ((dickson 1 1 q).comp (C c * X)) ≠ L₂.comp ((X ^ q).comp (C e * X)) := by
  intro h
  have h2 := congrArg (fun P : K[X] ↦ P.coeff (q - 2)) h
  simp only [coeff_comp_of_natDegree_eq_one hL₁ _ (show 1 ≤ q - 2 by omega),
    coeff_comp_of_natDegree_eq_one hL₂ _ (show 1 ≤ q - 2 by omega), coeff_comp_C_mul_X,
    coeff_dickson_one_one_sub_two hq, coeff_X_pow, ite_eq_right_of_eq_false _ _
    (show (q - 2 = q) = False by simp; omega), mul_zero] at h2
  have hq0 : (q : K) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  simp [leadingCoeff_ne_zero_of_natDegree_eq_one hL₁, hc, hq0] at h2

/-- **Dorfer–Woracek, Lemma 5.3.** If `s ≥ 1`, `q ≥ 3` and
`x^s (x + δ)^q = c (x + e)^{s+q} + R` with `deg R ≤ s`, then `δ = 0` and `e = 0`. -/
theorem eq_zero_of_X_pow_mul_X_add_C_pow_eq [CharZero K] {s k : ℕ} {δ e c : K} {R : K[X]}
    (hs : 1 ≤ s) (hR : R.natDegree ≤ s)
    (h : X ^ s * (X + C δ) ^ (k + 3) = C c * (X + C e) ^ (k + 3 + s) + R) : δ = 0 ∧ e = 0 := by
  have hc := congrArg (fun P : K[X] ↦ P.coeff (k + 3 + s)) h
  have h1 := congrArg (fun P : K[X] ↦ P.coeff (k + 2 + s)) h
  have h2 := congrArg (fun P : K[X] ↦ P.coeff (k + 1 + s)) h
  simp only [coeff_X_pow_mul, coeff_add, coeff_C_mul, coeff_X_add_C_pow] at hc h1 h2
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hc h1 h2
  simp only [add_zero] at hc h1 h2
  simp only [Nat.sub_self, Nat.choose_self, pow_zero, Nat.cast_one, mul_one] at hc
  rw [show k + 3 - (k + 2) = 1 by omega, show k + 3 + s - (k + 2 + s) = 1 by omega,
    show k + 3 = (k + 2) + 1 by omega, Nat.choose_succ_self_right,
    show k + 2 + 1 + s = (k + 2 + s) + 1 by omega, Nat.choose_succ_self_right] at h1
  rw [show k + 3 - (k + 1) = 2 by omega, show k + 3 + s - (k + 1 + s) = 2 by omega,
    show k + 3 = (k + 1) + 2 by omega, Nat.choose_symm_add,
    show k + 1 + 2 + s = (k + 1 + s) + 2 by omega, Nat.choose_symm_add] at h2
  rw [← hc, one_mul, Nat.cast_choose_two, Nat.cast_choose_two] at h2
  rw [← hc, one_mul] at h1
  push_cast at h1 h2
  have hs0 : (s : K) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hb : (k : K) + 3 + s ≠ 0 := by exact_mod_cast (show k + 3 + s ≠ 0 by omega)
  have hkey : e ^ 2 * (((k : K) + 3 + s) * s) = 0 := by
    linear_combination ((k : K) + 2) * (δ * (k + 3) + e * (k + 3 + s)) * h1 -
      2 * ((k : K) + 3) * h2
  have he : e = 0 := by simpa [hs0, hb] using hkey
  refine ⟨?_, he⟩
  rw [he] at h1
  have ha' : (k : K) + 2 + 1 ≠ 0 := by exact_mod_cast (show k + 2 + 1 ≠ 0 by omega)
  simpa [ha'] using h1

/-- **A centred right factor is a scaling.** If `L, M` are linear, `S` is centred of degree
`≥ 2` and `L ∘ S ∘ M` is centred, then `M = m x`. -/
theorem eq_C_mul_X_of_nextCoeff_comp [CharZero K] {L S M : K[X]} (hL : L.natDegree = 1)
    (hS : 2 ≤ S.natDegree) (hS0 : S.nextCoeff = 0) (hM : M.natDegree = 1)
    (h : (L.comp (S.comp M)).nextCoeff = 0) : M = C (M.coeff 1) * X := by
  have h0 := coeff_zero_eq_zero_of_nextCoeff_comp hL hS hS0 hM h
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hM.le]
  rw [h0, C_0, add_zero]

/-- The coefficient of `x^(m-1)` in `u xᵐ + v xˢ` vanishes when `s + 2 ≤ m`. -/
theorem nextCoeff_C_mul_X_pow_add_C_mul_X_pow {m s : ℕ} {u v : K} (hu : u ≠ 0)
    (hs : s + 2 ≤ m) : (C u * X ^ m + C v * X ^ s).nextCoeff = 0 := by
  have hdeg : (C u * X ^ m + C v * X ^ s).natDegree = m := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ hu]
    rw [natDegree_C_mul_X_pow _ _ hu]
    exact (natDegree_C_mul_X_pow_le v s).trans_lt (by omega)
  rw [nextCoeff_of_natDegree_pos (by omega), hdeg, coeff_add, coeff_C_mul_X_pow,
    coeff_C_mul_X_pow]
  simp [show m - 1 ≠ m by omega, show m - 1 ≠ s by omega]

/-- **The power solutions at two levels** (Dorfer–Woracek, Step 6). Let `q ≥ 3`, `s ≥ 1`,
`p = s + q`, and let `f = u xᵖ + v xˢ` with `u ≠ 0` be of the form `L ∘ (xʳ P(x)^q) ∘ μ` with `L`,
`μ` linear and `deg P ≤ 1`. Then `v = 0` and `xʳ P(x)^q = κ^q xᵖ`. -/
theorem eq_C_mul_X_pow_of_comp_eq [CharZero K] {f l μ P : K[X]} {q r s : ℕ} {u v : K} (hq : 3 ≤ q)
    (hs : 1 ≤ s) (hu : u ≠ 0) (hf : f = C u * X ^ (s + q) + C v * X ^ s)
    (hl : l.natDegree = 1) (hμ : μ.natDegree = 1) (hP : P.natDegree ≤ 1) (hP0 : P ≠ 0)
    (hr : r + q * P.natDegree = s + q) (h : f = l.comp ((X ^ r * P ^ q).comp μ)) :
    v = 0 ∧ ∃ κ : K, κ ≠ 0 ∧ X ^ r * P ^ q = C (κ ^ q) * X ^ (s + q) := by
  have hmon : ∃ κ : K, κ ≠ 0 ∧ X ^ r * P ^ q = C (κ ^ q) * X ^ (s + q) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hP with hP' | hP'
    · rw [eq_C_of_natDegree_eq_zero hP'] at hP0 ⊢
      refine ⟨P.coeff 0, fun h0 ↦ hP0 (by rw [h0, C_0]), ?_⟩
      rw [hP', mul_zero, add_zero] at hr
      rw [hr, C_pow, mul_comm]
    · rw [hP', mul_one] at hr
      obtain rfl : r = s := by omega
      have hβ : P.coeff 1 ≠ 0 := by
        rw [← hP']; exact leadingCoeff_ne_zero.mpr hP0
      set β₁ := P.coeff 1
      set β₀ := P.coeff 0
      set δ := β₀ / β₁
      have hPe : P = C β₁ * (X + C δ) := by
        rw [eq_X_add_C_of_natDegree_le_one hP, mul_add, ← C_mul, mul_div_cancel₀ _ hβ]
      obtain ⟨L, hL, -, hLl⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
      obtain ⟨M, hM, hμM, -⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ
      have hW : X ^ r * P ^ q = L.comp (f.comp M) := by
        rw [h, ← comp_assoc, ← comp_assoc, hLl, X_comp, comp_assoc, hμM, comp_X]
      have hm : M.coeff 1 ≠ 0 := by
        rw [← hM]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hM
      have hw : L.coeff 1 ≠ 0 := by
        rw [← hL]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hL
      set m := M.coeff 1
      set e := M.coeff 0
      have hMe : M = C m * (X + C (e / m)) := by
        rw [eq_X_add_C_of_natDegree_le_one hM.le, mul_add, ← C_mul, mul_div_cancel₀ _ hm]
      rw [hf, eq_X_add_C_of_natDegree_le_one hL.le] at hW
      simp only [add_comp, mul_comp, C_comp, X_comp, X_pow_comp] at hW
      rw [hPe, mul_pow, ← C_pow] at hW
      conv_rhs at hW => rw [hMe]
      rw [mul_pow, ← C_pow] at hW
      set b := β₁ ^ q
      have hb : b ≠ 0 := pow_ne_zero _ hβ
      have hinv : C b⁻¹ * C b = 1 := by rw [← C_mul, inv_mul_cancel₀ hb, C_1]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
      have key : X ^ r * (X + C δ) ^ (k + 3) =
          C (b⁻¹ * (L.coeff 1 * u * m ^ (r + (k + 3)))) * (X + C (e / m)) ^ (k + 3 + r) +
            C b⁻¹ * (C (L.coeff 1) * (C v * (C m * (X + C (e / m))) ^ r) + C (L.coeff 0)) := by
        rw [add_comm (k + 3) r, C_mul, C_mul, C_mul]
        linear_combination C b⁻¹ * hW - X ^ r * (X + C δ) ^ (k + 3) * hinv
      have hR : (C b⁻¹ * (C (L.coeff 1) * (C v * (C m * (X + C (e / m))) ^ r) +
          C (L.coeff 0))).natDegree ≤ r := by
        refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
        · refine (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
          refine natDegree_pow_le_of_le r ((natDegree_C_mul_le _ _).trans ?_) |>.trans
            (by rw [mul_one])
          rw [natDegree_X_add_C]
        · rw [natDegree_C]; exact Nat.zero_le _
      obtain ⟨hδ, -⟩ := eq_zero_of_X_pow_mul_X_add_C_pow_eq hs hR key
      refine ⟨β₁, hβ, ?_⟩
      rw [hPe, hδ, C_0, add_zero, mul_pow, ← C_pow, mul_left_comm, ← pow_add, add_comm r]
  refine ⟨?_, hmon⟩
  obtain ⟨κ, hκ, hW⟩ := hmon
  have hκq : κ ^ q ≠ 0 := pow_ne_zero _ hκ
  have hS : 2 ≤ (C (κ ^ q) * X ^ (s + q) : K[X]).natDegree := by
    rw [natDegree_C_mul_X_pow _ _ hκq]; omega
  have hS0 : (C (κ ^ q) * X ^ (s + q) : K[X]).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), natDegree_C_mul_X_pow _ _ hκq, coeff_C_mul_X_pow]
    simp [show s + q - 1 ≠ s + q by omega]
  have hf0 : f.nextCoeff = 0 := by
    rw [hf]; exact nextCoeff_C_mul_X_pow_add_C_mul_X_pow hu (by omega)
  rw [h, hW] at hf0
  set m₁ := μ.coeff 1
  have hμ0 := eq_C_mul_X_of_nextCoeff_comp hl hS hS0 hμ hf0
  have hcs : f.coeff s = v := by
    rw [hf]; simp [show q ≠ 0 by omega]
  rw [← hcs, h, hW, hμ0, coeff_comp_of_natDegree_eq_one hl _ hs, coeff_comp_C_mul_X,
    coeff_C_mul_X_pow]
  simp [show q ≠ 0 by omega]

/-! ### The shapes of the two levels -/

/-- The *left shape* `f = A ∘ Sₚ ∘ bx`, `g = A ∘ S_q ∘ cx` with a common linear `A`, where
`S n` is `xⁿ` or `Dₙ(x, 1)`. -/
def RittLeftShape (S : ℕ → K[X]) (p q : ℕ) (f g : K[X]) : Prop :=
  ∃ (A : K[X]) (b c : K), A.natDegree = 1 ∧ b ≠ 0 ∧ c ≠ 0 ∧ f = A.comp ((S p).comp (C b * X)) ∧
    g = A.comp ((S q).comp (C c * X))

/-- The *level shape* of a solution `f₀ ∘ g₁ = g₀ ∘ f₁`: `f₀ = A ∘ Sₚ ∘ bx`, `g₀ = A ∘ S_q ∘ cx`,
`bx ∘ g₁ = S_q ∘ ex` and `cx ∘ f₁ = Sₚ ∘ ex`. -/
def RittLevelShape (S : ℕ → K[X]) (p q : ℕ) (f₀ g₀ f₁ g₁ : K[X]) : Prop :=
  ∃ (A : K[X]) (b c e : K), A.natDegree = 1 ∧ b ≠ 0 ∧ c ≠ 0 ∧ e ≠ 0 ∧
    f₀ = A.comp ((S p).comp (C b * X)) ∧ g₀ = A.comp ((S q).comp (C c * X)) ∧
    (C b * X).comp g₁ = (S q).comp (C e * X) ∧ (C c * X).comp f₁ = (S p).comp (C e * X)

/-- The defining property of `POLY.Polynomial.RittLeftShape`. -/
theorem rittLeftShape_iff {S : ℕ → K[X]} {p q : ℕ} {f g : K[X]} :
    RittLeftShape S p q f g ↔ ∃ (A : K[X]) (b c : K), A.natDegree = 1 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      f = A.comp ((S p).comp (C b * X)) ∧ g = A.comp ((S q).comp (C c * X)) :=
  Iff.rfl

/-- The defining property of `POLY.Polynomial.RittLevelShape`. -/
theorem rittLevelShape_iff {S : ℕ → K[X]} {p q : ℕ} {f₀ g₀ f₁ g₁ : K[X]} :
    RittLevelShape S p q f₀ g₀ f₁ g₁ ↔ ∃ (A : K[X]) (b c e : K), A.natDegree = 1 ∧ b ≠ 0 ∧
      c ≠ 0 ∧ e ≠ 0 ∧ f₀ = A.comp ((S p).comp (C b * X)) ∧
      g₀ = A.comp ((S q).comp (C c * X)) ∧ (C b * X).comp g₁ = (S q).comp (C e * X) ∧
      (C c * X).comp f₁ = (S p).comp (C e * X) :=
  Iff.rfl

/-- The normalized Dickson polynomial `Dₙ(x, 1)` is centred of degree `n`. -/
theorem natDegree_dickson_one_one {n : ℕ} (hn : n ≠ 0) : (dickson 1 (1 : K) n).natDegree = n :=
  (isMonicOfDegree_dickson_one (1 : K) hn).natDegree_eq

/-- The normalized Dickson polynomial `Dₙ(x, 1)` is centred. -/
theorem nextCoeff_dickson_one_one {n : ℕ} (hn : n ≠ 0) : (dickson 1 (1 : K) n).nextCoeff = 0 := by
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_dickson_one_one hn]; omega),
    natDegree_dickson_one_one hn]
  exact coeff_dickson_one_eq_zero_of_odd 1 ⟨n - 1, by omega⟩

/-- `Dₙ(x, (α²)ᵏ) = (αᵏ)ⁿ Dₙ(x / αᵏ, 1)`. -/
theorem dickson_one_sq_pow_eq {α : K} (hα : α ≠ 0) (k n : ℕ) :
    dickson 1 ((α ^ 2) ^ k) n =
      (C ((α ^ k) ^ n) * X).comp ((dickson 1 1 n).comp (C (α ^ k)⁻¹ * X)) := by
  rw [← pow_mul, mul_comm 2 k, pow_mul]
  exact dickson_one_sq_eq (pow_ne_zero k hα) n

/-- A linear polynomial composed with linear polynomials is linear. -/
theorem natDegree_C_mul_X_comp {a : K} (ha : a ≠ 0) {μ : K[X]} (hμ : μ.natDegree = 1) :
    ((C a * X).comp μ).natDegree = 1 := by
  rw [natDegree_comp, natDegree_C_mul_X a ha, hμ]

/-- **Left shape of a Dickson solution.** If `f = l ∘ Dₚ(x, a^q) ∘ μ` and
`g = l ∘ D_q(x, aᵖ) ∘ ν` with `a = α² ≠ 0` are centred, then `(f, g)` has the left shape for
`Dₙ(x, 1)`, with `bx = (x / α^q) ∘ μ` and `cx = (x / αᵖ) ∘ ν`. -/
theorem rittLeftShape_dickson [CharZero K] {f g l μ ν : K[X]} {p q : ℕ} {α : K} (hα : α ≠ 0)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hl : l.natDegree = 1) (hμ : μ.natDegree = 1) (hν : ν.natDegree = 1)
    (hf : f = l.comp ((dickson 1 ((α ^ 2) ^ q) p).comp μ))
    (hg : g = l.comp ((dickson 1 ((α ^ 2) ^ p) q).comp ν)) (hf0 : f.nextCoeff = 0)
    (hg0 : g.nextCoeff = 0) :
    ∃ (A : K[X]) (b c : K), A.natDegree = 1 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      f = A.comp ((dickson 1 1 p).comp (C b * X)) ∧ g = A.comp ((dickson 1 1 q).comp (C c * X)) ∧
      C b * X = (C (α ^ q)⁻¹ * X).comp μ ∧ C c * X = (C (α ^ p)⁻¹ * X).comp ν := by
  have hαq : (α ^ q)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero q hα)
  have hαp : (α ^ p)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero p hα)
  set A := l.comp (C ((α ^ q) ^ p) * X)
  set M := (C (α ^ q)⁻¹ * X).comp μ
  set N := (C (α ^ p)⁻¹ * X).comp ν
  have hA : A.natDegree = 1 := by
    rw [natDegree_comp, natDegree_C_mul_X _ (pow_ne_zero p (pow_ne_zero q hα)), hl]
  have hM : M.natDegree = 1 := natDegree_C_mul_X_comp hαq hμ
  have hN : N.natDegree = 1 := natDegree_C_mul_X_comp hαp hν
  have hf' : f = A.comp ((dickson 1 1 p).comp M) := by
    rw [hf, dickson_one_sq_pow_eq hα]; simp only [A, M, comp_assoc]
  have hg' : g = A.comp ((dickson 1 1 q).comp N) := by
    rw [hg, dickson_one_sq_pow_eq hα, ← pow_mul, mul_comm p q, pow_mul]
    simp only [A, N, comp_assoc]
  have hDp := natDegree_dickson_one_one (K := K) (show p ≠ 0 by omega)
  have hDq := natDegree_dickson_one_one (K := K) (show q ≠ 0 by omega)
  have hM0 := eq_C_mul_X_of_nextCoeff_comp hA (by omega)
    (nextCoeff_dickson_one_one (show p ≠ 0 by omega)) hM (hf' ▸ hf0)
  have hN0 := eq_C_mul_X_of_nextCoeff_comp hA (by omega)
    (nextCoeff_dickson_one_one (show q ≠ 0 by omega)) hN (hg' ▸ hg0)
  refine ⟨A, M.coeff 1, N.coeff 1, hA, ?_, ?_, by rw [← hM0]; exact hf',
    by rw [← hN0]; exact hg', hM0.symm, hN0.symm⟩
  · rw [← hM]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hM
  · rw [← hN]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hN

/-- `(x / a) ∘ (a x) ∘ W = W`. -/
theorem C_inv_mul_X_comp_C_mul_X_comp {a : K} (ha : a ≠ 0) (W : K[X]) :
    (C a⁻¹ * X).comp ((C a * X).comp W) = W := by
  simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]

/-- **Level shape of a Dickson solution.** A Dickson solution
`f₀ = l₁ ∘ Dₚ(x, a^q) ∘ μ`, `μ ∘ g₁ = D_q(x, a) ∘ l₂`, `g₀ = l₁ ∘ D_q(x, aᵖ) ∘ ν`,
`ν ∘ f₁ = Dₚ(x, a) ∘ l₂` with `a = α² ≠ 0` and `f₀, g₀, g₁` centred has the level shape for
`Dₙ(x, 1)`. -/
theorem rittLevelShape_dickson [CharZero K] {f₀ g₀ f₁ g₁ l₁ l₂ μ ν : K[X]} {p q : ℕ} {α : K}
    (hα : α ≠ 0) (hp : 2 ≤ p) (hq : 2 ≤ q) (hl₁ : l₁.natDegree = 1) (hl₂ : l₂.natDegree = 1)
    (hμ : μ.natDegree = 1) (hν : ν.natDegree = 1) (hg₁q : g₁.natDegree = q)
    (hf₀ : f₀ = l₁.comp ((dickson 1 ((α ^ 2) ^ q) p).comp μ))
    (hg₁ : μ.comp g₁ = (dickson 1 (α ^ 2) q).comp l₂)
    (hg₀ : g₀ = l₁.comp ((dickson 1 ((α ^ 2) ^ p) q).comp ν))
    (hf₁ : ν.comp f₁ = (dickson 1 (α ^ 2) p).comp l₂) (hf₀0 : f₀.nextCoeff = 0)
    (hg₀0 : g₀.nextCoeff = 0) (hg₁0 : g₁.nextCoeff = 0) :
    RittLevelShape (fun n ↦ dickson 1 1 n) p q f₀ g₀ f₁ g₁ := by
  obtain ⟨A, b, c, hA, hb, hc, hf, hg, hbμ, hcν⟩ :=
    rittLeftShape_dickson hα hp hq hl₁ hμ hν hf₀ hg₀ hf₀0 hg₀0
  set E := (C α⁻¹ * X).comp l₂
  have hE : E.natDegree = 1 := natDegree_C_mul_X_comp (inv_ne_zero hα) hl₂
  have hbg : (C b * X).comp g₁ = (dickson 1 1 q).comp E := by
    rw [hbμ, comp_assoc, hg₁, dickson_one_sq_eq hα, comp_assoc,
      C_inv_mul_X_comp_C_mul_X_comp (pow_ne_zero q hα), comp_assoc]
  have hcf : (C c * X).comp f₁ = (dickson 1 1 p).comp E := by
    rw [hcν, comp_assoc, hf₁, dickson_one_sq_eq hα, comp_assoc,
      C_inv_mul_X_comp_C_mul_X_comp (pow_ne_zero p hα), comp_assoc]
  have hE0 : E = C (E.coeff 1) * X := by
    have h0 : ((C b * X).comp g₁).nextCoeff = 0 :=
      nextCoeff_comp_eq_zero (by rw [natDegree_C_mul_X _ hb]) (by omega) hg₁0
    rw [hbg, ← X_comp (p := (dickson 1 1 q).comp E)] at h0
    exact eq_C_mul_X_of_nextCoeff_comp natDegree_X
      (by rw [natDegree_dickson_one_one (show q ≠ 0 by omega)]; omega)
      (nextCoeff_dickson_one_one (show q ≠ 0 by omega)) hE h0
  have he : E.coeff 1 ≠ 0 := by rw [← hE]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hE
  exact ⟨A, b, c, E.coeff 1, hA, hb, hc, he, hf, hg, hE0 ▸ hbg, hE0 ▸ hcf⟩

/-- `xⁿ` is centred for `n ≥ 2`. -/
theorem nextCoeff_X_pow_eq_zero {n : ℕ} (hn : 2 ≤ n) : (X ^ n : K[X]).nextCoeff = 0 := by
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow]; omega), natDegree_X_pow, coeff_X_pow]
  simp [show n - 1 ≠ n by omega]

/-- `κ xⁿ` is centred for `n ≥ 2`. -/
theorem nextCoeff_C_mul_X_pow_eq_zero {n : ℕ} (hn : 2 ≤ n) (κ : K) :
    (C κ * X ^ n : K[X]).nextCoeff = 0 := by
  rw [nextCoeff_C_mul, nextCoeff_X_pow_eq_zero hn, mul_zero]

/-- **Left shape of a monomial solution.** If `f = l ∘ (κ^q xᵖ) ∘ μ` and `g = l ∘ x^q ∘ ν` are
centred, `κ ≠ 0` and `p, q ≥ 2`, then `(f, g)` has the left shape for `xⁿ`, with `bx = μ` and
`cx = (x / κ) ∘ ν`. -/
theorem rittLeftShape_X_pow [CharZero K] {f g l μ ν : K[X]} {p q : ℕ} {κ : K} (hκ : κ ≠ 0)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hl : l.natDegree = 1) (hμ : μ.natDegree = 1) (hν : ν.natDegree = 1)
    (hf : f = l.comp ((C (κ ^ q) * X ^ p).comp μ)) (hg : g = l.comp ((X ^ q).comp ν))
    (hf0 : f.nextCoeff = 0) (hg0 : g.nextCoeff = 0) :
    ∃ (A : K[X]) (b c : K), A.natDegree = 1 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      f = A.comp ((X ^ p).comp (C b * X)) ∧ g = A.comp ((X ^ q).comp (C c * X)) ∧
      C b * X = μ ∧ C c * X = (C κ⁻¹ * X).comp ν := by
  have hκq : κ ^ q ≠ 0 := pow_ne_zero q hκ
  set A := l.comp (C (κ ^ q) * X)
  have hA : A.natDegree = 1 := by rw [natDegree_comp, natDegree_C_mul_X _ hκq, hl]
  have hμ0 := eq_C_mul_X_of_nextCoeff_comp hl (by rw [natDegree_C_mul_X_pow _ _ hκq]; omega)
    (nextCoeff_C_mul_X_pow_eq_zero hp _) hμ (hf ▸ hf0)
  have hν0 := eq_C_mul_X_of_nextCoeff_comp hl (by rw [natDegree_X_pow]; omega)
    (nextCoeff_X_pow_eq_zero hq) hν (hg ▸ hg0)
  have hb : μ.coeff 1 ≠ 0 := by rw [← hμ]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hμ
  have hn : ν.coeff 1 ≠ 0 := by rw [← hν]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hν
  set b := μ.coeff 1
  set n := ν.coeff 1
  refine ⟨A, b, κ⁻¹ * n, hA, hb, mul_ne_zero (inv_ne_zero hκ) hn, ?_, ?_,
    hμ0.symm, ?_⟩
  · rw [hf, ← hμ0]
    simp only [A, comp_assoc, mul_comp, C_comp, X_comp, X_pow_comp]
  · rw [hg, hν0]
    simp only [A, comp_assoc, mul_comp, C_comp, X_comp, X_pow_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul]
    rw [← mul_pow, mul_inv_cancel₀ hκ, one_pow, one_mul]
  · conv_rhs => rw [hν0]
    simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]

/-- **The power solutions at two levels** (Dorfer–Woracek, Step 6). If both levels
`f₀ ∘ g₁ = g₀ ∘ f₁` and `f₁ ∘ g₂ = g₁ ∘ f₂` are power solutions of Ritt's second theorem, with
`3 ≤ q < p < 2q` and `f₀, g₀, f₁, g₁` centred, then the first level has the level shape and
`(f₁, g₁)` the left shape for `xⁿ`. -/
theorem rittLevelShape_X_pow [CharZero K] {f₀ g₀ f₁ g₁ l₁ l₂ μ ν P l₁' μ' ν' P' : K[X]}
    {p q r r' : ℕ} (hq : 3 ≤ q) (hqp : q < p) (hp2 : p < 2 * q) (hf₀p : f₀.natDegree = p)
    (hf₁p : f₁.natDegree = p) (hg₁q : g₁.natDegree = q) (hl₁ : l₁.natDegree = 1)
    (hl₂ : l₂.natDegree = 1) (hμ : μ.natDegree = 1) (hν : ν.natDegree = 1)
    (hl₁' : l₁'.natDegree = 1) (hμ' : μ'.natDegree = 1) (hν' : ν'.natDegree = 1)
    (hr : r + q * P.natDegree = p) (hf₀ : f₀ = l₁.comp ((X ^ r * P ^ q).comp μ))
    (hg₁ : μ.comp g₁ = (X ^ q).comp l₂) (hg₀ : g₀ = l₁.comp ((X ^ q).comp ν))
    (hf₁ : ν.comp f₁ = (X ^ r * P.comp (X ^ q)).comp l₂)
    (hr' : r' + q * P'.natDegree = p) (hf₁' : f₁ = l₁'.comp ((X ^ r' * P' ^ q).comp μ'))
    (hg₁' : g₁ = l₁'.comp ((X ^ q).comp ν')) (hf₀0 : f₀.nextCoeff = 0)
    (hg₀0 : g₀.nextCoeff = 0) (hf₁0 : f₁.nextCoeff = 0) (hg₁0 : g₁.nextCoeff = 0) :
    RittLevelShape (fun n ↦ X ^ n) p q f₀ g₀ f₁ g₁ ∧ RittLeftShape (fun n ↦ X ^ n) p q f₁ g₁ := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + q := ⟨p - q, by omega⟩
  have hs : 1 ≤ s := by omega
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero, zero_comp, comp_zero] at hf₀
    rw [hf₀, natDegree_C] at hf₀p
    omega
  have hP'0 : P' ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero, zero_comp, comp_zero] at hf₁'
    rw [hf₁', natDegree_C] at hf₁p
    omega
  have hPd : P.natDegree ≤ 1 := by
    have : q * P.natDegree < q * 2 := by omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
  have hP'd : P'.natDegree ≤ 1 := by
    have : q * P'.natDegree < q * 2 := by omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
  have hν0 := eq_C_mul_X_of_nextCoeff_comp hl₁ (by rw [natDegree_X_pow]; omega)
    (nextCoeff_X_pow_eq_zero (by omega)) hν (hg₀ ▸ hg₀0)
  have hl₂0 : l₂ = C (l₂.coeff 1) * X := by
    have h0 : (μ.comp g₁).nextCoeff = 0 :=
      nextCoeff_comp_eq_zero (by rw [hμ]) (by omega) hg₁0
    rw [hg₁, ← X_comp (p := (X ^ q).comp l₂)] at h0
    exact eq_C_mul_X_of_nextCoeff_comp natDegree_X (by rw [natDegree_X_pow]; omega)
      (nextCoeff_X_pow_eq_zero (by omega)) hl₂ h0
  have hn : ν.coeff 1 ≠ 0 := by rw [← hν]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hν
  have hℓ : l₂.coeff 1 ≠ 0 := by
    rw [← hl₂]; exact leadingCoeff_ne_zero_of_natDegree_eq_one hl₂
  set n := ν.coeff 1
  set ℓ := l₂.coeff 1
  have hf₁e : f₁ = C n⁻¹ * (X ^ r * P.comp (X ^ q)).comp (C ℓ * X) := by
    rw [← hl₂0, ← hf₁, hν0]
    simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hn, C_1, one_mul]
  -- the monomial forms of both levels
  obtain ⟨κ, hκ, hG₀, hB₀, κ', hκ', hG₀'⟩ : ∃ κ : K, κ ≠ 0 ∧
      X ^ r * P ^ q = C (κ ^ q) * X ^ (s + q) ∧ X ^ r * P.comp (X ^ q) = C κ * X ^ (s + q) ∧
      ∃ κ' : K, κ' ≠ 0 ∧ X ^ r' * P' ^ q = C (κ' ^ q) * X ^ (s + q) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hPd with hP' | hP'
    · rw [hP', mul_zero, add_zero] at hr
      subst hr
      have hα : P.coeff 0 ≠ 0 := fun h0 ↦ hP0 (by rw [eq_C_of_natDegree_eq_zero hP', h0, C_0])
      rw [eq_C_of_natDegree_eq_zero hP'] at hf₁e ⊢
      set α₀ := P.coeff 0
      have hf₁m : f₁ = C (n⁻¹ * α₀ * ℓ ^ (s + q)) * X ^ (s + q) + C 0 * X ^ s := by
        rw [hf₁e]
        simp only [C_comp, mul_comp, X_pow_comp, C_0, zero_mul, add_zero, mul_pow,
          ← C_pow, C_mul]
        ring
      obtain ⟨-, κ', hκ', hW⟩ := eq_C_mul_X_pow_of_comp_eq hq hs
        (mul_ne_zero (mul_ne_zero (inv_ne_zero hn) hα) (pow_ne_zero _ hℓ)) hf₁m hl₁' hμ' hP'd
        hP'0 hr' hf₁'
      exact ⟨α₀, hα, by rw [C_pow, mul_comm], by rw [C_comp, mul_comm], κ', hκ', hW⟩
    · rw [hP', mul_one] at hr
      obtain rfl : r = s := by omega
      have hα₁ : P.coeff 1 ≠ 0 := by rw [← hP']; exact leadingCoeff_ne_zero.mpr hP0
      have hPe := eq_X_add_C_of_natDegree_le_one hPd
      set α₁ := P.coeff 1
      set α₀ := P.coeff 0
      have hf₁m : f₁ = C (n⁻¹ * α₁ * ℓ ^ (r + q)) * X ^ (r + q) +
          C (n⁻¹ * α₀ * ℓ ^ r) * X ^ r := by
        rw [hf₁e, hPe]
        simp only [add_comp, mul_comp, C_comp, X_comp, X_pow_comp, mul_pow, ← C_pow, C_mul,
          pow_add]
        ring
      obtain ⟨hv, κ', hκ', hW⟩ := eq_C_mul_X_pow_of_comp_eq hq hs
        (mul_ne_zero (mul_ne_zero (inv_ne_zero hn) hα₁) (pow_ne_zero _ hℓ)) hf₁m hl₁' hμ' hP'd
        hP'0 hr' hf₁'
      have hα₀ : α₀ = 0 := by
        simpa [hn, hℓ] using hv
      rw [hα₀, C_0, add_zero] at hPe
      refine ⟨α₁, hα₁, ?_, ?_, κ', hκ', hW⟩
      · rw [hPe, mul_pow, ← C_pow, mul_left_comm, ← pow_add]
      · rw [hPe, mul_comp, C_comp, X_comp, mul_left_comm, ← pow_add]
  rw [hG₀] at hf₀
  rw [hG₀'] at hf₁'
  rw [hB₀] at hf₁
  obtain ⟨A, b, c, hA, hb, hc, hf, hg, hbμ, hcν⟩ :=
    rittLeftShape_X_pow hκ (by omega) (by omega) hl₁ hμ hν hf₀ hg₀ hf₀0 hg₀0
  refine ⟨⟨A, b, c, ℓ, hA, hb, hc, hℓ, hf, hg, ?_, ?_⟩, ?_⟩
  · rw [hbμ, hg₁, ← hl₂0]
  · rw [hcν, comp_assoc, hf₁, ← hl₂0, show (C κ * X ^ (s + q) : K[X]) =
      (C κ * X).comp (X ^ (s + q)) by rw [mul_comp, C_comp, X_comp], comp_assoc,
      C_inv_mul_X_comp_C_mul_X_comp hκ]
  · obtain ⟨A', b', c', hA', hb', hc', hf', hg', -, -⟩ :=
      rittLeftShape_X_pow hκ' (by omega) (by omega) hl₁' hμ' hν' hf₁' hg₁' hf₁0 hg₁0
    exact ⟨A', b', c', hA', hb', hc', hf', hg'⟩

/-- **The normal forms of Ritt's second theorem over an algebraically closed field.** A Ritt
solution is either a power solution or a Dickson solution
`Dₘ(x, aⁿ), Dₙ(x, a), Dₙ(x, aᵐ), Dₘ(x, a)` with `a = α² ≠ 0`. -/
theorem IsRittSolution.exists_pow_or_dickson [IsAlgClosed K] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) {G A H B : K[X]} (h : IsRittSolution m n G A H B) :
    ∃ l₁ l₂ μ ν : K[X], l₁.natDegree = 1 ∧ l₂.natDegree = 1 ∧ μ.natDegree = 1 ∧
      ν.natDegree = 1 ∧
      ((∃ (P : K[X]) (r : ℕ), r + n * P.natDegree = m ∧ G = l₁.comp ((X ^ r * P ^ n).comp μ) ∧
          μ.comp A = (X ^ n).comp l₂ ∧ H = l₁.comp ((X ^ n).comp ν) ∧
          ν.comp B = (X ^ r * P.comp (X ^ n)).comp l₂) ∨
        ∃ α : K, α ≠ 0 ∧ G = l₁.comp ((dickson 1 ((α ^ 2) ^ n) m).comp μ) ∧
          μ.comp A = (dickson 1 (α ^ 2) n).comp l₂ ∧
          H = l₁.comp ((dickson 1 ((α ^ 2) ^ m) n).comp ν) ∧
          ν.comp B = (dickson 1 (α ^ 2) m).comp l₂) := by
  obtain ⟨l₁, l₂, μ, ν, h1, h2, h3, h4, G₀, A₀, H₀, B₀, hG, hA, hH, hB, hcase⟩ :=
    isRittSolution_iff.mp h
  refine ⟨l₁, l₂, μ, ν, h1, h2, h3, h4, ?_⟩
  rcases hcase with ⟨P, r, hr, rfl, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨P, r, hr, hG, hA, hH, hB⟩
  by_cases ha : a = 0
  · subst ha
    refine Or.inl ⟨1, m, by rw [natDegree_one, mul_zero, add_zero], ?_, ?_, ?_, ?_⟩
    · rw [hG, zero_pow (by omega), dickson_one_zero (by omega), one_pow, mul_one]
    · rw [hA, dickson_one_zero (by omega)]
    · rw [hH, zero_pow (by omega), dickson_one_zero (by omega)]
    · rw [hB, dickson_one_zero (by omega), one_comp, mul_one]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  have hα0 : α ≠ 0 := by rintro rfl; exact ha (by rw [← hα, zero_pow two_ne_zero])
  subst hα
  exact Or.inr ⟨α, hα0, hG, hA, hH, hB⟩

/-- A linear right factor `l` with `μ ∘ g = Sₙ ∘ l`, `g` centred and `Sₙ` centred of degree
`≥ 2`, is a scaling. -/
theorem eq_C_mul_X_of_comp_eq_comp [CharZero K] {g μ l S : K[X]} (hμ : μ.natDegree = 1)
    (hl : l.natDegree = 1) (hS : 2 ≤ S.natDegree) (hS0 : S.nextCoeff = 0)
    (hg : 2 ≤ g.natDegree) (hg0 : g.nextCoeff = 0) (h : μ.comp g = S.comp l) :
    l = C (l.coeff 1) * X := by
  have h0 : (μ.comp g).nextCoeff = 0 := nextCoeff_comp_eq_zero (by rw [hμ]) hg hg0
  rw [h, ← X_comp (p := S.comp l)] at h0
  exact eq_C_mul_X_of_nextCoeff_comp natDegree_X hS hS0 hl h0

/-- **The shape of the two levels** (Dorfer–Woracek, Steps 5–7). Let `3 ≤ q < p < 2q`, and let
`f₀ ∘ g₁ = g₀ ∘ f₁` and `f₁ ∘ g₂ = g₁ ∘ f₂` be Ritt solutions with `f₀, g₀, f₁, g₁` centred. Then
for `Sₙ = xⁿ` or for `Sₙ = Dₙ(x, 1)` the first level has the level shape and `(f₁, g₁)` the left
shape. -/
theorem rittLevelShape_of_isRittSolution [IsAlgClosed K] [CharZero K] {p q : ℕ} (hq : 3 ≤ q)
    (hqp : q < p) (hp2 : p < 2 * q) {f₀ g₀ f₁ g₁ f₂ g₂ : K[X]} (hf₀p : f₀.natDegree = p)
    (hf₁p : f₁.natDegree = p) (hg₁q : g₁.natDegree = q) (hf₀0 : f₀.nextCoeff = 0)
    (hg₀0 : g₀.nextCoeff = 0) (hf₁0 : f₁.nextCoeff = 0) (hg₁0 : g₁.nextCoeff = 0)
    (h₀ : IsRittSolution p q f₀ g₁ g₀ f₁) (h₁ : IsRittSolution p q f₁ g₂ g₁ f₂) :
    (RittLevelShape (fun n ↦ X ^ n) p q f₀ g₀ f₁ g₁ ∧
        RittLeftShape (fun n ↦ X ^ n) p q f₁ g₁) ∨
      (RittLevelShape (fun n ↦ dickson 1 1 n) p q f₀ g₀ f₁ g₁ ∧
        RittLeftShape (fun n ↦ dickson 1 1 n) p q f₁ g₁) := by
  obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, h0⟩ :=
    IsRittSolution.exists_pow_or_dickson (by omega) (by omega) h₀
  obtain ⟨l₁', l₂', μ', ν', hl₁', -, hμ', hν', h1⟩ :=
    IsRittSolution.exists_pow_or_dickson (by omega) (by omega) h₁
  have hq0 : q ≠ 0 := by omega
  rcases h0 with ⟨P, r, hr, hf₀, hg₁, hg₀, hf₁⟩ | ⟨α, hα, hf₀, hg₁, hg₀, hf₁⟩ <;>
    rcases h1 with ⟨P', r', hr', hf₁', -, hg₁', -⟩ | ⟨α', hα', hf₁', -, hg₁', -⟩
  · exact Or.inl (rittLevelShape_X_pow hq hqp hp2 hf₀p hf₁p hg₁q hl₁ hl₂ hμ hν hl₁' hμ' hν' hr
      hf₀ hg₁ hg₀ hf₁ hr' hf₁' hg₁' hf₀0 hg₀0 hf₁0 hg₁0)
  · -- a power solution followed by a Dickson solution
    exfalso
    have hl₂0 := eq_C_mul_X_of_comp_eq_comp hμ hl₂ (by rw [natDegree_X_pow]; omega)
      (nextCoeff_X_pow_eq_zero (by omega)) (by omega) hg₁0 hg₁
    obtain ⟨A', -, c', hA', -, hc', -, hg, -, -⟩ := rittLeftShape_dickson hα' (by omega)
      (by omega) hl₁' hμ' hν' hf₁' hg₁' hf₁0 hg₁0
    rw [hg, hl₂0, ← comp_assoc, ← X_comp (p := (X ^ q).comp _)] at hg₁
    exact comp_dickson_ne_comp_X_pow (natDegree_comp.trans (by rw [hμ, hA'])) natDegree_X hq hc'
      hg₁
  · -- a Dickson solution followed by a power solution
    exfalso
    obtain ⟨A, b, c, e, hA, hb, hc, he, -, -, hbg, -⟩ := rittLevelShape_dickson hα (by omega)
      (by omega) hl₁ hl₂ hμ hν hg₁q hf₀ hg₁ hg₀ hf₁ hf₀0 hg₀0 hg₁0
    have hν'0 := eq_C_mul_X_of_nextCoeff_comp hl₁' (by rw [natDegree_X_pow]; omega)
      (nextCoeff_X_pow_eq_zero (by omega)) hν' (hg₁' ▸ hg₁0)
    rw [hg₁', hν'0, ← comp_assoc, ← X_comp (p := (dickson 1 1 q).comp _)] at hbg
    exact comp_dickson_ne_comp_X_pow natDegree_X
      (natDegree_comp.trans (by rw [natDegree_C_mul_X _ hb, hl₁'])) hq he hbg.symm
  · refine Or.inr ⟨rittLevelShape_dickson hα (by omega) (by omega) hl₁ hl₂ hμ hν hg₁q hf₀ hg₁
      hg₀ hf₁ hf₀0 hg₀0 hg₁0, ?_⟩
    obtain ⟨A', b', c', hA', hb', hc', hf, hg, -, -⟩ := rittLeftShape_dickson hα' (by omega)
      (by omega) hl₁' hμ' hν' hf₁' hg₁' hf₁0 hg₁0
    exact ⟨A', b', c', hA', hb', hc', hf, hg⟩

end Polynomial

end POLY
