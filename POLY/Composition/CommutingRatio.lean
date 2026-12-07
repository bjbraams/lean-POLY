/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.Commuting

/-!
# Semiconjugacies of monomials and Chebyshev polynomials

If a rational function `R = A / B` satisfies `R ∘ P = R ∘ Q` for polynomials `P, Q` of different
positive degrees, then `R` is constant: the degrees of `A(P) B(Q)` and `A(Q) B(P)` differ unless
`deg A = deg B`, and subtracting a multiple of `B` from `A` lowers `deg A`. Applied to the
logarithmic derivative `x H'/H` and to the Pell quotient `(1 - H²)/((1 - x²) H'²)`, this shows that
a polynomial `H` with `H(c₁ xᵖ) = a₁ Wᵖ` and `H(c₂ x^q) = a₂ W^q` is a monomial, and that a
polynomial `V` with `V(± Tₚ(βx)) = ± Tₚ(W)` and `V(± T_q(γx)) = ± T_q(W)`, `β² = γ²`, is `±T_d`.
In particular the polynomials commuting with `a xᴺ` are monomials and those commuting with
`± T_N` are `± Tₖ`.

## Main results

* `POLY.Polynomial.exists_eq_C_mul_of_comp_mul_comp_eq`: `A(P) B(Q) = A(Q) B(P)` with
  `deg P ≠ deg Q` forces `A = c B`.
* `POLY.Polynomial.eq_C_mul_X_pow_of_comp_C_mul_X_pow_eq`: the monomial semiconjugacy.
* `POLY.Polynomial.eq_chebyshev_T_or_eq_neg_of_comp_eq`: the Chebyshev semiconjugacy.
* `POLY.Polynomial.eq_C_mul_X_pow_of_comp_comm`, `POLY.Polynomial.eq_chebyshev_T_or_of_comp_comm`:
  the polynomials commuting with `a xᴺ` and with `± T_N`.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K]

/-! ### The ratio lemma -/

/-- If `A(P) B(Q) = A(Q) B(P)` with `A, B ≠ 0` and `P, Q` of different positive degrees, then
`deg A = deg B`. -/
theorem natDegree_eq_of_comp_mul_comp_eq {A B P Q : K[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree) (hPQ : P.natDegree ≠ Q.natDegree)
    (h : A.comp P * B.comp Q = A.comp Q * B.comp P) : A.natDegree = B.natDegree := by
  have e := congrArg natDegree h
  rw [natDegree_mul (comp_ne_zero_of_one_le_natDegree hA hP)
      (comp_ne_zero_of_one_le_natDegree hB hQ),
    natDegree_mul (comp_ne_zero_of_one_le_natDegree hA hQ)
      (comp_ne_zero_of_one_le_natDegree hB hP),
    natDegree_comp, natDegree_comp, natDegree_comp, natDegree_comp] at e
  rcases lt_trichotomy A.natDegree B.natDegree with hl | hl | hl
  · rcases lt_or_gt_of_ne hPQ with h' | h' <;> nlinarith
  · exact hl
  · rcases lt_or_gt_of_ne hPQ with h' | h' <;> nlinarith

/-- **The ratio lemma.** If `A(P) B(Q) = A(Q) B(P)` with `B ≠ 0` and `P, Q` of different
positive degrees, then `A = c B` for a constant `c`; that is, a rational function `R` with
`R ∘ P = R ∘ Q` is constant. -/
theorem exists_eq_C_mul_of_comp_mul_comp_eq {A B P Q : K[X]} (hB : B ≠ 0)
    (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree) (hPQ : P.natDegree ≠ Q.natDegree)
    (h : A.comp P * B.comp Q = A.comp Q * B.comp P) : ∃ c : K, A = C c * B := by
  set c := A.coeff B.natDegree / B.leadingCoeff
  refine ⟨c, ?_⟩
  set A' := A - C c * B with hA'
  have h' : A'.comp P * B.comp Q = A'.comp Q * B.comp P := by
    simp only [hA', sub_comp, mul_comp, C_comp]
    linear_combination h
  have hc : A'.coeff B.natDegree = 0 := by
    rw [hA', coeff_sub, coeff_C_mul, coeff_natDegree, div_mul_cancel₀ _
      (leadingCoeff_ne_zero.mpr hB), sub_self]
  by_contra hne
  have hA0 : A' ≠ 0 := sub_ne_zero.mpr hne
  have hd := natDegree_eq_of_comp_mul_comp_eq hA0 hB hP hQ hPQ h'
  exact hA0 (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, hd, hc]))

/-! ### Monomials -/

/-- A polynomial with `x H' = c H` is a monomial. -/
theorem eq_C_mul_X_pow_of_X_mul_derivative_eq [CharZero K] {H : K[X]} {c : K}
    (h : X * derivative H = C c * H) : H = C H.leadingCoeff * X ^ H.natDegree := by
  ext i
  have hi := congrArg (fun p ↦ p.coeff i) h
  simp only [coeff_C_mul] at hi
  rw [coeff_C_mul_X_pow]
  split_ifs with hik
  · rw [hik, leadingCoeff]
  by_contra hne
  have hci : c = i := by
    rcases i with _ | j
    · simp only [mul_coeff_zero, coeff_X_zero, zero_mul] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_right hne |>.trans (by simp)
    · rw [coeff_X_mul, coeff_derivative] at hi
      push_cast
      exact mul_right_cancel₀ hne (by linear_combination hi.symm)
  have hd : H.natDegree ≠ 0 ∨ H.natDegree = 0 := by tauto
  have hlc : H.leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hne
  have hn := congrArg (fun p ↦ p.coeff H.natDegree) h
  simp only [coeff_C_mul] at hn
  have hcn : c = H.natDegree := by
    rcases hN : H.natDegree with _ | N
    · rw [hN] at hn
      simp only [mul_coeff_zero, coeff_X_zero, zero_mul] at hn
      have := (mul_eq_zero.mp hn.symm).resolve_right (by rwa [← hN, ← leadingCoeff])
      simp [this]
    · rw [hN, coeff_X_mul, coeff_derivative] at hn
      have hl : H.coeff (N + 1) ≠ 0 := by rwa [← hN, ← leadingCoeff]
      push_cast
      exact mul_right_cancel₀ hl (by linear_combination hn.symm)
  exact hik (by exact_mod_cast hci.symm.trans hcn)

/-- From `H(c xᵖ) = a Wᵖ` one gets `(x H')(c xᵖ) W = H(c xᵖ) (x W')`. -/
theorem X_mul_derivative_comp_mul_eq [CharZero K] {H W : K[X]} {p : ℕ} {c a : K} (hp : 1 ≤ p)
    (h : H.comp (C c * X ^ p) = C a * W ^ p) :
    (X * derivative H).comp (C c * X ^ p) * W = H.comp (C c * X ^ p) * (X * derivative W) := by
  have hd := congrArg derivative h
  rw [derivative_comp, derivative_C_mul, derivative_C_mul, derivative_X_pow, derivative_pow] at hd
  have hp0 : (C (p : K)) ≠ 0 := by simpa using (by omega : p ≠ 0)
  have hXp : (X : K[X]) ^ p = X * X ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
  have hKp : W ^ p = W * W ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
  apply mul_left_cancel₀ hp0
  simp only [mul_comp, X_comp, h]
  linear_combination (X * W) * hd +
    (C (p : K) * C c * (derivative H).comp (C c * X ^ p) * W) * hXp -
    (C (p : K) * C a * X * derivative W) * hKp

/-- **Monomial semiconjugacy.** If `H(c₁ xᵖ) = a₁ Wᵖ` and `H(c₂ x^q) = a₂ W^q` with `p ≠ q`
positive and `W ≠ 0`, then `H` is a monomial. -/
theorem eq_C_mul_X_pow_of_comp_C_mul_X_pow_eq [CharZero K] {H W : K[X]} {p q : ℕ} {c₁ c₂ a₁ a₂ : K}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ q) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hK : W ≠ 0)
    (h₁ : H.comp (C c₁ * X ^ p) = C a₁ * W ^ p) (h₂ : H.comp (C c₂ * X ^ q) = C a₂ * W ^ q) :
    H = C H.leadingCoeff * X ^ H.natDegree := by
  rcases eq_or_ne H 0 with rfl | hH
  · simp
  have e₁ := X_mul_derivative_comp_mul_eq hp h₁
  have e₂ := X_mul_derivative_comp_mul_eq hq h₂
  have hdeg : ∀ (c : K) (n : ℕ), c ≠ 0 → (C c * X ^ n : K[X]).natDegree = n := fun c n hc ↦ by
    rw [natDegree_C_mul_X_pow _ _ hc]
  have hr : (X * derivative H).comp (C c₁ * X ^ p) * H.comp (C c₂ * X ^ q) =
      (X * derivative H).comp (C c₂ * X ^ q) * H.comp (C c₁ * X ^ p) := by
    apply mul_left_cancel₀ hK
    linear_combination H.comp (C c₂ * X ^ q) * e₁ - H.comp (C c₁ * X ^ p) * e₂
  obtain ⟨c, hc⟩ := exists_eq_C_mul_of_comp_mul_comp_eq hH (by rw [hdeg _ _ hc₁]; exact hp)
    (by rw [hdeg _ _ hc₂]; exact hq) (by rw [hdeg _ _ hc₁, hdeg _ _ hc₂]; exact hpq) hr
  exact eq_C_mul_X_pow_of_X_mul_derivative_eq hc

/-- **Polynomials commuting with `a xᴺ`** are monomials, for `N ≥ 2` and `a ≠ 0`. -/
theorem eq_C_mul_X_pow_of_comp_comm [CharZero K] {g : K[X]} {N : ℕ} {a : K} (hN : 2 ≤ N)
    (ha : a ≠ 0)
    (h : g.comp (C a * X ^ N) = (C a * X ^ N).comp g) : g = C g.leadingCoeff * X ^ g.natDegree := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  refine eq_C_mul_X_pow_of_comp_C_mul_X_pow_eq (p := N) (q := 1) (c₂ := 1) (a₁ := a) (a₂ := 1)
    (W := g) (by omega) le_rfl (by omega) ha one_ne_zero hg ?_ ?_
  · rw [h, mul_comp, C_comp, X_pow_comp]
  · simp

/-! ### Chebyshev polynomials -/

/-- The Pell identity `(1 - x²) Tₙ'² = n² (1 - Tₙ²)` composed with `β x`. -/
theorem one_sub_sq_mul_derivative_chebyshev_T_comp_sq [CharZero K] (n : ℕ) (β : K) :
    (1 - C β ^ 2 * X ^ 2) * ((derivative (Chebyshev.T K n)).comp (C β * X)) ^ 2 =
      (n : K[X]) ^ 2 * (1 - ((Chebyshev.T K n).comp (C β * X)) ^ 2) := by
  have h := congrArg (fun p ↦ p.comp (C β * X)) (one_sub_X_sq_mul_derivative_chebyshev_T_sq K n)
  simp only [mul_comp, sub_comp, one_comp, pow_comp, X_comp, natCast_comp] at h
  rw [← h, mul_pow]

/-- The key identity for the Chebyshev semiconjugacy: if `V(s₀ Tₚ(βx)) = s₁ Tₚ(W)` with
`s₀² = s₁² = 1`, then the Pell quotient `A/B`, `A = 1 - V²`, `B = (1 - x²) V'²`, satisfies
`A(P) (1 - β² x²) W'² = B(P) β² (1 - W²)` at `P = s₀ Tₚ(βx)`. -/
theorem pell_quotient_comp_eq [CharZero K] {V W : K[X]} {p : ℕ} {β s₀ s₁ : K} (hp : 1 ≤ p)
    (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (h : V.comp (C s₀ * (Chebyshev.T K p).comp (C β * X)) = C s₁ * (Chebyshev.T K p).comp W) :
    (1 - V ^ 2).comp (C s₀ * (Chebyshev.T K p).comp (C β * X)) *
        ((1 - C β ^ 2 * X ^ 2) * derivative W ^ 2) =
      ((1 - X ^ 2) * derivative V ^ 2).comp (C s₀ * (Chebyshev.T K p).comp (C β * X)) *
        (C β ^ 2 * (1 - W ^ 2)) := by
  have hd := congrArg derivative h
  rw [derivative_comp, derivative_C_mul, derivative_C_mul, derivative_comp, derivative_comp,
    derivative_C_mul, derivative_X, mul_one] at hd
  have pβ := one_sub_sq_mul_derivative_chebyshev_T_comp_sq p β
  have pK := congrArg (fun q ↦ q.comp W) (one_sub_X_sq_mul_derivative_chebyshev_T_sq K p)
  simp only [mul_comp, sub_comp, one_comp, pow_comp, X_comp, natCast_comp] at pK
  have hs₀' : C s₀ ^ 2 = 1 := by rw [← C_pow, hs₀, C_1]
  have hs₁' : C s₁ ^ 2 = 1 := by rw [← C_pow, hs₁, C_1]
  have hp0 : ((p : K[X]) ^ 2) ≠ 0 := by
    rw [← C_eq_natCast, ← C_pow]
    simpa using (by omega : p ≠ 0)
  apply mul_left_cancel₀ hp0
  simp only [mul_comp, sub_comp, one_comp, pow_comp, X_comp, h]
  set T := Chebyshev.T K p
  set u := (derivative V).comp (C s₀ * T.comp (C β * X))
  set a := (derivative T).comp (C β * X)
  set b := (derivative T).comp W
  set t := T.comp W
  set w := T.comp (C β * X)
  set M := (1 - C β ^ 2 * X ^ 2) * derivative W ^ 2
  set N := 1 - W ^ 2
  linear_combination (-(p : K[X]) ^ 2 * t ^ 2 * M - (1 - C β ^ 2 * X ^ 2) * N *
      derivative W ^ 2 * b ^ 2) * hs₁' - M * pK -
    (1 - C β ^ 2 * X ^ 2) * N * (C s₀ * (C β * a) * u + C s₁ * (derivative W * b)) * hd +
    ((1 - C β ^ 2 * X ^ 2) * N * (C β * a * u) ^ 2 +
      (p : K[X]) ^ 2 * w ^ 2 * u ^ 2 * C β ^ 2 * N) * hs₀' + u ^ 2 * C β ^ 2 * N * pβ

/-- The leading coefficients in the Pell identity: if `1 - V² = c (1 - x²) V'²` with
`deg V = d ≥ 1`, then `(1 - x²) V'² = d² (1 - V²)`. -/
theorem pell_of_one_sub_sq_eq {V : K[X]} {c : K} (hV : 1 ≤ V.natDegree)
    (h : 1 - V ^ 2 = C c * ((1 - X ^ 2) * derivative V ^ 2)) :
    (1 - X ^ 2) * derivative V ^ 2 = (V.natDegree : K[X]) ^ 2 * (1 - V ^ 2) := by
  have hlc : V.coeff V.natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hV)
  set d := V.natDegree with hd
  have hV' : (derivative V).natDegree ≤ d - 1 := (natDegree_derivative_le V).trans (by omega)
  have e1 : (derivative V ^ 2).coeff (2 * d) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le_of_le 2 hV').trans_lt (by omega))
  have e2 : (derivative V ^ 2).coeff (2 * d - 2) = ((d : K) * V.coeff d) ^ 2 := by
    rw [show 2 * d - 2 = 2 * (d - 1) by omega, coeff_pow_of_natDegree_le hV', coeff_derivative,
      Nat.sub_add_cancel hV, Nat.cast_sub hV, Nat.cast_one, sub_add_cancel]
    ring
  have e3 : (V ^ 2).coeff (2 * d) = V.coeff d ^ 2 := by
    rw [coeff_pow_of_natDegree_le (le_of_eq hd.symm)]
  have hcoeff := congrArg (fun p ↦ p.coeff (2 * d)) h
  have h1 : ¬2 * d = 0 := by omega
  have h2 : 2 ≤ 2 * d := by omega
  simp only [coeff_sub, coeff_one, coeff_C_mul, sub_mul, one_mul, coeff_X_pow_mul', e1, e2, e3,
    h1, h2, ite_true, ite_false] at hcoeff
  have hcd : c * (d : K) ^ 2 = 1 := by
    have : V.coeff d ^ 2 * (c * (d : K) ^ 2 - 1) = 0 := by linear_combination hcoeff
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hlc))
  have hd2 : ((d : K[X]) ^ 2) = C ((d : K) ^ 2) := by simp
  rw [hd2, h, ← mul_assoc, ← C_mul, mul_comm _ c, hcd, C_1, one_mul]

/-- **Chebyshev semiconjugacy.** Let `V, W ∈ K[x]` with `deg V ≥ 1` and `W' ≠ 0`, let
`p ≠ q` be positive, `β² = γ² ≠ 0`, and `s₀, s₁, t₀, t₁ ∈ {1, -1}`. If
`V(s₀ Tₚ(βx)) = s₁ Tₚ(W)` and `V(t₀ T_q(γx)) = t₁ T_q(W)`, then `V = ±T_d`, `d = deg V`. -/
theorem eq_chebyshev_T_or_eq_neg_of_comp_eq [CharZero K] {V W : K[X]} {p q : ℕ}
    {β γ s₀ s₁ t₀ t₁ : K} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ q) (hβ : β ≠ 0) (hβγ : β ^ 2 = γ ^ 2)
    (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (ht₀ : t₀ ^ 2 = 1) (ht₁ : t₁ ^ 2 = 1)
    (hV : 1 ≤ V.natDegree) (hK : derivative W ≠ 0)
    (h₁ : V.comp (C s₀ * (Chebyshev.T K p).comp (C β * X)) = C s₁ * (Chebyshev.T K p).comp W)
    (h₂ : V.comp (C t₀ * (Chebyshev.T K q).comp (C γ * X)) = C t₁ * (Chebyshev.T K q).comp W) :
    V = Chebyshev.T K V.natDegree ∨ V = -Chebyshev.T K V.natDegree := by
  have e₁ := pell_quotient_comp_eq hp hs₀ hs₁ h₁
  have e₂ := pell_quotient_comp_eq hq ht₀ ht₁ h₂
  rw [← C_pow, ← hβγ, C_pow] at e₂
  have hγ : γ ≠ 0 := by
    rintro rfl
    exact hβ (pow_eq_zero_iff two_ne_zero |>.mp (by rw [hβγ]; ring))
  have hdeg : ∀ (n : ℕ) (s b : K), s ^ 2 = 1 → b ≠ 0 →
      (C s * (Chebyshev.T K n).comp (C b * X)).natDegree = n := fun n s b hs hb ↦ by
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    rw [natDegree_C_mul hs0, natDegree_comp, natDegree_C_mul_X _ hb, Chebyshev.natDegree_T]
    simp
  have hM : (1 - C β ^ 2 * X ^ 2) * derivative W ^ 2 ≠ 0 := by
    refine mul_ne_zero (fun h0 ↦ ?_) (pow_ne_zero 2 hK)
    have := congrArg (eval 0) h0
    simp at this
  have hB : (1 - X ^ 2) * derivative V ^ 2 ≠ 0 := by
    refine mul_ne_zero (fun h0 ↦ ?_) (pow_ne_zero 2 (derivative_ne_zero.mpr (by omega)))
    have := congrArg (eval 0) h0
    simp at this
  obtain ⟨c, hc⟩ := exists_eq_C_mul_of_comp_mul_comp_eq hB (A := 1 - V ^ 2)
    (P := C s₀ * (Chebyshev.T K p).comp (C β * X)) (Q := C t₀ * (Chebyshev.T K q).comp (C γ * X))
    (by rw [hdeg _ _ _ hs₀ hβ]; exact hp) (by rw [hdeg _ _ _ ht₀ hγ]; exact hq)
    (by rw [hdeg _ _ _ hs₀ hβ, hdeg _ _ _ ht₀ hγ]; exact hpq) (mul_right_cancel₀ hM (by
      linear_combination ((1 - X ^ 2) * derivative V ^ 2).comp
          (C t₀ * (Chebyshev.T K q).comp (C γ * X)) * e₁ -
        ((1 - X ^ 2) * derivative V ^ 2).comp (C s₀ * (Chebyshev.T K p).comp (C β * X)) * e₂))
  exact eq_chebyshev_T_or_eq_neg_of_pell hV rfl (pell_of_one_sub_sq_eq hV hc)

/-- **Polynomials commuting with `± T_N`.** For `N ≥ 2` and `σ² = 1`, a polynomial `g` over a field
of characteristic zero, of degree `k ≥ 1`, commuting with `σ T_N` is `Tₖ` or `-Tₖ`. -/
theorem eq_chebyshev_T_or_of_comp_comm [CharZero K] {g : K[X]} {N : ℕ} {σ : K} (hN : 2 ≤ N)
    (hσ : σ ^ 2 = 1) (hg : 1 ≤ g.natDegree)
    (h : g.comp (C σ * Chebyshev.T K N) = (C σ * Chebyshev.T K N).comp g) :
    g = Chebyshev.T K g.natDegree ∨ g = -Chebyshev.T K g.natDegree := by
  refine eq_chebyshev_T_or_eq_neg_of_comp_eq (p := N) (q := 1) (β := 1) (γ := 1) (s₀ := σ)
    (s₁ := σ) (t₀ := 1) (t₁ := 1) (W := g) (by omega) le_rfl (by omega) one_ne_zero rfl hσ hσ
    (one_pow 2) (one_pow 2) hg (derivative_ne_zero.mpr (by omega)) ?_ ?_
  · rw [C_1, one_mul, comp_X, h, mul_comp, C_comp]
  · simp

end Polynomial

end POLY
