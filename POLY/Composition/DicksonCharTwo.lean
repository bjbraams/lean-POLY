/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Dickson polynomials of odd degree in characteristic `2`

In characteristic `2` the Dickson polynomial `D_{2n+1}(x, 1)` is `x R_n(x)²` for the polynomials
`R_0 = 1`, `R_1 = x + 1`, `R_{n+2} = x R_{n+1} + R_n` (Schinzel, Lemmas 16 and 17). Writing
`R_n = x A_n² + B_n²`, the pair `(A_n, B_n)` solves `x A² + B² + 1 + x A B = 0`, and over an
algebraically closed field of characteristic `2` it is the only solution with
`deg (x A² + B²) = n` (Lemma 13). Consequently `R_n` is the only polynomial of degree `n`
satisfying the differential equation `x³ R'² + 1 = R² + x² R R'` (Lemmas 14 and 15), and a
polynomial `R` with simple roots, `R(0) ≠ 0` and `t³ R'(t)² = λ` at every root `t` is a
Dickson polynomial up to scaling: `x R² = λ D_{2n+1}(x/γ, 1)` (Lemma 18).

## Main definitions

* `POLY.Polynomial.dicksonHalfPair R n`: the pair `(A_n, B_n)`.
* `POLY.Polynomial.dicksonHalf R n`: the polynomial `R_n = x A_n² + B_n²`.

## Main results

* `POLY.Polynomial.eq_of_natDegree_X_mul_sq_add_sq_eq`: Schinzel's Lemma 13.
* `POLY.Polynomial.eq_dicksonHalf_of_derivative`: Schinzel's Lemma 15.
* `POLY.Polynomial.dicksonHalfPair_eq`: Schinzel's Lemma 16.
* `POLY.Polynomial.X_mul_dicksonHalf_sq`: `x R_n² = D_{2n+1}(x, 1)` in characteristic `2`
  (Schinzel's Lemma 17).
* `POLY.Polynomial.X_mul_sq_eq_dickson`: Schinzel's Lemma 18.
* `POLY.Polynomial.X_sub_C_mul_sq_eq_dickson`: Lemma 18 at a translated point, as used in
  Schinzel's Lemma 19.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, Lemmas 13–18, pp. 42–45.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section CommRing

variable (R : Type*) [CommRing R]

/-- The pairs `(A_n, B_n)`: `(A_0, B_0) = (0, 1)`, `(A_1, B_1) = (1, 1)` and
`A_{n+2} = B_{n+1} + A_n`, `B_{n+2} = x A_{n+1} + B_n` (Schinzel, Lemma 16). -/
@[expose] noncomputable def dicksonHalfPair : ℕ → R[X] × R[X]
  | 0 => (0, 1)
  | 1 => (1, 1)
  | n + 2 => ((dicksonHalfPair (n + 1)).2 + (dicksonHalfPair n).1,
      X * (dicksonHalfPair (n + 1)).1 + (dicksonHalfPair n).2)

/-- The polynomial `R_n = x A_n² + B_n²`; in characteristic `2`, `x R_n² = D_{2n+1}(x, 1)`. -/
@[expose] noncomputable def dicksonHalf (n : ℕ) : R[X] :=
  X * (dicksonHalfPair R n).1 ^ 2 + (dicksonHalfPair R n).2 ^ 2

variable {R}

@[simp]
theorem dicksonHalfPair_zero : dicksonHalfPair R 0 = (0, 1) := rfl

@[simp]
theorem dicksonHalfPair_one : dicksonHalfPair R 1 = (1, 1) := rfl

theorem dicksonHalfPair_add_two (n : ℕ) :
    dicksonHalfPair R (n + 2) = ((dicksonHalfPair R (n + 1)).2 + (dicksonHalfPair R n).1,
      X * (dicksonHalfPair R (n + 1)).1 + (dicksonHalfPair R n).2) := rfl

theorem dicksonHalf_zero : dicksonHalf R 0 = 1 := by
  simp [dicksonHalf]

theorem dicksonHalf_one : dicksonHalf R 1 = X + 1 := by
  simp [dicksonHalf]

/-- **The recursion of `R_n`** in characteristic `2`: `R_{n+2} = x R_{n+1} + R_n`. -/
theorem dicksonHalf_add_two (h2 : (2 : R) = 0) (n : ℕ) :
    dicksonHalf R (n + 2) = X * dicksonHalf R (n + 1) + dicksonHalf R n := by
  have h2' : (2 : R[X]) = 0 := by rw [← C_ofNat, h2, C_0]
  simp only [dicksonHalf, dicksonHalfPair_add_two]
  linear_combination (X * (dicksonHalfPair R (n + 1)).2 * (dicksonHalfPair R n).1 +
    X * (dicksonHalfPair R (n + 1)).1 * (dicksonHalfPair R n).2) * h2'

/-- **Schinzel, Corollary 4**: in characteristic `2`, `D_{N+4} = x² D_{N+2} + D_N`. -/
theorem dickson_one_one_add_four (h2 : (2 : R) = 0) (N : ℕ) :
    dickson 1 (1 : R) (N + 4) = X ^ 2 * dickson 1 1 (N + 2) + dickson 1 1 N := by
  have h2' : (2 : R[X]) = 0 := by rw [← C_ofNat, h2, C_0]
  have e1 := dickson_add_two 1 (1 : R) (N + 2)
  have e2 := dickson_add_two 1 (1 : R) (N + 1)
  have e3 := dickson_add_two 1 (1 : R) N
  simp only [C_1, one_mul] at e1 e2 e3
  linear_combination e1 + X * e2 - e3 - X * dickson 1 1 (N + 1) * h2'

/-- **Schinzel, Lemma 17**: in characteristic `2`, `x R_n² = D_{2n+1}(x, 1)`. -/
theorem X_mul_dicksonHalf_sq (h2 : (2 : R) = 0) (n : ℕ) :
    X * dicksonHalf R n ^ 2 = dickson 1 (1 : R) (2 * n + 1) := by
  have h2' : (2 : R[X]) = 0 := by rw [← C_ofNat, h2, C_0]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [dicksonHalf_zero]
    | 1 =>
      rw [dicksonHalf_one, dickson_add_two, dickson_two, dickson_one]
      simp only [C_1, one_mul, Nat.cast_one]
      linear_combination (X ^ 2 + 2 * X) * h2'
    | n + 2 =>
      rw [dicksonHalf_add_two h2, show 2 * (n + 2) + 1 = (2 * n + 1) + 4 by ring,
        dickson_one_one_add_four h2, ← ih n (by omega),
        show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring, ← ih (n + 1) (by omega)]
      linear_combination (X ^ 2 * dicksonHalf R (n + 1) * dicksonHalf R n) * h2'

/-- **Schinzel, Lemma 16**: in characteristic `2`, the pairs `(A_n, B_n)` solve
`x A² + B² + 1 + x A B = 0`, and `x A_{n+1} A_n + B_{n+1} B_n = 1`. -/
theorem dicksonHalfPair_eq (h2 : (2 : R) = 0) (n : ℕ) :
    X * (dicksonHalfPair R n).1 ^ 2 + (dicksonHalfPair R n).2 ^ 2 + 1 +
        X * (dicksonHalfPair R n).1 * (dicksonHalfPair R n).2 = 0 ∧
      X * (dicksonHalfPair R (n + 1)).1 * (dicksonHalfPair R n).1 +
        (dicksonHalfPair R (n + 1)).2 * (dicksonHalfPair R n).2 = 1 := by
  have h2' : (2 : R[X]) = 0 := by rw [← C_ofNat, h2, C_0]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [zero_add, dicksonHalfPair_zero, dicksonHalfPair_one]
      exact ⟨by linear_combination h2', by ring⟩
    | 1 =>
      simp only [dicksonHalfPair_add_two, zero_add, dicksonHalfPair_zero, dicksonHalfPair_one]
      exact ⟨by linear_combination (X + 1) * h2', by linear_combination X * h2'⟩
    | n + 2 =>
      obtain ⟨e1, f1⟩ := ih (n + 1) (by omega)
      obtain ⟨e0, f0⟩ := ih n (by omega)
      set a₀ := (dicksonHalfPair R n).1
      set b₀ := (dicksonHalfPair R n).2
      set a₁ := (dicksonHalfPair R (n + 1)).1
      set b₁ := (dicksonHalfPair R (n + 1)).2
      have hp2 : dicksonHalfPair R (n + 2) = (b₁ + a₀, X * a₁ + b₀) := rfl
      have hp3 : dicksonHalfPair R (n + 3) = (X * a₁ + b₀ + a₁, X * (b₁ + a₀) + b₁) := rfl
      have hp2' : dicksonHalfPair R (n + 1 + 1) = (b₁ + a₀, X * a₁ + b₀) := rfl
      rw [hp2'] at f1
      rw [hp2, hp3]
      constructor
      · linear_combination X * e1 + e0 + X * f0 + (X * b₁ * a₀ + X * a₁ * b₀) * h2'
      · linear_combination f0 + (X ^ 2 * a₁ * b₁ + X ^ 2 * a₁ * a₀ + X * b₀ * b₁ + X * b₀ * a₀ +
          X * a₁ * b₁) * h2'

/-- `R_n` is monic of degree `n` in characteristic `2`. -/
theorem isMonicOfDegree_dicksonHalf [Nontrivial R] (h2 : (2 : R) = 0) (n : ℕ) :
    IsMonicOfDegree (dicksonHalf R n) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [dicksonHalf_zero]; exact isMonicOfDegree_zero_iff.2 rfl
    | 1 => rw [dicksonHalf_one, ← C_1]; exact isMonicOfDegree_X_add_one 1
    | n + 2 =>
      rw [dicksonHalf_add_two h2]
      have h1 := (isMonicOfDegree_X (R := R)).mul (ih (n + 1) (by omega))
      rw [show 1 + (n + 1) = n + 2 by omega] at h1
      exact h1.add_right (by rw [(ih n (by omega)).natDegree_eq]; omega)

/-- `deg R_n = n` in characteristic `2`. -/
theorem natDegree_dicksonHalf [Nontrivial R] (h2 : (2 : R) = 0) (n : ℕ) :
    (dicksonHalf R n).natDegree = n :=
  (isMonicOfDegree_dicksonHalf h2 n).natDegree_eq

end CommRing

section Field

variable {K : Type*} [Field K]

/-- The even and odd parts: `F = expand 2 F₀ + x · expand 2 F₁` with `F₀ = contract 2 F` and
`F₁ = contract 2 (divX F)`. -/
theorem eq_expand_add_X_mul_expand (F : K[X]) :
    F = expand K 2 (contract 2 F) + X * expand K 2 (contract 2 (divX F)) := by
  ext n
  rw [coeff_add]
  rcases n with _ | n
  · rw [coeff_expand two_pos, ite_eq_left (dvd_zero 2), Nat.zero_div,
      coeff_contract two_ne_zero, zero_mul, coeff_X_mul_zero, add_zero]
  · rw [coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos]
    by_cases hn : 2 ∣ n
    · have hn' : ¬ 2 ∣ n + 1 := by omega
      rw [ite_eq_right hn', ite_eq_left hn, coeff_contract two_ne_zero, coeff_divX,
        Nat.div_mul_cancel hn, zero_add]
    · have hn' : 2 ∣ n + 1 := by omega
      rw [ite_eq_left hn', ite_eq_right hn, coeff_contract two_ne_zero, Nat.div_mul_cancel hn',
        add_zero]

variable [CharP K 2]

/-- `2 = 0` in `K[X]`. -/
theorem two_eq_zero_of_charTwo : (2 : K[X]) = 0 := by
  rw [← C_ofNat, ← Nat.cast_ofNat, CharP.cast_eq_zero K 2, C_0]

/-- **Every polynomial is `x A² + B²`** in characteristic `2` over a perfect field. -/
theorem exists_eq_X_mul_sq_add_sq [PerfectRing K 2] (F : K[X]) :
    ∃ A B : K[X], F = X * A ^ 2 + B ^ 2 := by
  refine ⟨(contract 2 (divX F)).map (frobeniusEquiv K 2).symm,
    (contract 2 F).map (frobeniusEquiv K 2).symm, ?_⟩
  rw [← polynomial_expand_eq, ← polynomial_expand_eq, add_comm]
  exact eq_expand_add_X_mul_expand F

omit [CharP K 2] in
/-- A polynomial associated to a square is a square over an algebraically closed field. -/
theorem exists_eq_sq_of_associated [IsAlgClosed K] {P d : K[X]} (h : Associated (d ^ 2) P) :
    ∃ S : K[X], P = S ^ 2 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.1 u.isUnit
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  refine ⟨d * C b, ?_⟩
  rw [← hu, ← hau, ← hb, C_pow]
  ring

omit [CharP K 2] in
/-- If `P Q = W²` with `P`, `Q` coprime, then `P` is a square (algebraically closed field). -/
theorem exists_eq_sq_of_mul_eq_sq [IsAlgClosed K] {P Q W : K[X]} (h : IsCoprime P Q)
    (he : P * Q = W ^ 2) : ∃ S : K[X], P = S ^ 2 := by
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' h he
  exact exists_eq_sq_of_associated hd

/-- In characteristic `2`, `u² = v²` implies `u = v`. -/
theorem eq_of_sq_eq_sq_of_charTwo {u v : K[X]} (h : u ^ 2 = v ^ 2) : u = v := by
  have h2 := two_eq_zero_of_charTwo (K := K)
  have : (u + v) ^ 2 = 0 := by linear_combination h + (u * v + v ^ 2) * h2
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linear_combination this - v * h2

/-- **The descent of Schinzel's Lemma 13.** Over an algebraically closed field of
characteristic `2`, if `x A² + B² + 1 + x A B = 0`, then `B = x C² + D²` for a solution `(C, D)`
of the same equation, with `A = x C²`, `A + B = D²` or `A = D²`, `A + B = x C²`. -/
theorem exists_descent_of_charTwo [IsAlgClosed K] {A B : K[X]}
    (h : X * A ^ 2 + B ^ 2 + 1 + X * A * B = 0) :
    ∃ C D : K[X], X * C ^ 2 + D ^ 2 + 1 + X * C * D = 0 ∧ B = X * C ^ 2 + D ^ 2 ∧
      ((A = X * C ^ 2 ∧ A + B = D ^ 2) ∨ (A = D ^ 2 ∧ A + B = X * C ^ 2)) := by
  have h2 := two_eq_zero_of_charTwo (K := K)
  have hsq : X * A * (A + B) = (B + 1) ^ 2 := by
    linear_combination h - (B ^ 2 + B + 1) * h2
  have hcop : IsCoprime A (A + B) :=
    ⟨X * (A + B) + A, A + B, by
      linear_combination -h + (A ^ 2 + A * B + X * A * B + X * A ^ 2 + B ^ 2) * h2⟩
  have hB0 : ¬ X ∣ B := by
    intro hX
    obtain ⟨E, hE⟩ := hX
    rw [hE] at h
    have := congrArg (eval 0) h
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_zero] at this
    norm_num at this
  by_cases hXA : X ∣ A
  · have hXAB : ¬ X ∣ A + B := fun hd ↦ hB0 (by
      have := dvd_sub hd hXA
      rwa [add_sub_cancel_left] at this)
    have hcX : IsCoprime X (A + B) := (irreducible_X.coprime_iff_not_dvd).2 hXAB
    have hc1 : IsCoprime (X * A) (A + B) := IsCoprime.mul_left hcX hcop
    obtain ⟨S, hS⟩ := exists_eq_sq_of_mul_eq_sq hc1 hsq
    obtain ⟨D, hD⟩ := exists_eq_sq_of_mul_eq_sq hc1.symm (by rw [mul_comm, hsq])
    obtain ⟨C, hC⟩ : X ∣ S := prime_X.dvd_of_dvd_pow (hS ▸ dvd_mul_right X A)
    have hA : A = X * C ^ 2 := by
      rw [hC] at hS
      refine mul_left_cancel₀ X_ne_zero ?_
      rw [hS]
      ring
    have hB1 : B + 1 = X * C * D :=
      eq_of_sq_eq_sq_of_charTwo (by rw [← hsq, hD, hA]; ring)
    have hBe : B = X * C ^ 2 + D ^ 2 := by linear_combination hD - hA - X * C ^ 2 * h2
    refine ⟨C, D, ?_, hBe, Or.inl ⟨hA, hD⟩⟩
    linear_combination -hBe + hB1 + X * C * D * h2
  · have hcX : IsCoprime A X := ((irreducible_X.coprime_iff_not_dvd).2 hXA).symm
    have hc1 : IsCoprime A (X * (A + B)) := IsCoprime.mul_right hcX hcop
    have hsq' : A * (X * (A + B)) = (B + 1) ^ 2 := by rw [← hsq]; ring
    obtain ⟨D, hD⟩ := exists_eq_sq_of_mul_eq_sq hc1 hsq'
    obtain ⟨S, hS⟩ := exists_eq_sq_of_mul_eq_sq hc1.symm (by rw [mul_comm, hsq'])
    obtain ⟨C, hC⟩ : X ∣ S := prime_X.dvd_of_dvd_pow (hS ▸ dvd_mul_right X (A + B))
    have hAB : A + B = X * C ^ 2 := by
      rw [hC] at hS
      refine mul_left_cancel₀ X_ne_zero ?_
      rw [hS]
      ring
    have hB1 : B + 1 = X * C * D :=
      eq_of_sq_eq_sq_of_charTwo (by rw [← hsq, hAB, hD]; ring)
    have hBe : B = X * C ^ 2 + D ^ 2 := by linear_combination hAB - hD - D ^ 2 * h2
    refine ⟨C, D, ?_, hBe, Or.inr ⟨hD, hAB⟩⟩
    linear_combination -hBe + hB1 + X * C * D * h2

omit [CharP K 2] in
/-- `natDegree (P + 1) = natDegree P`. -/
private theorem natDegree_add_one' (P : K[X]) : (P + 1).natDegree = P.natDegree := by
  rw [← C_1, natDegree_add_C]

/-- A solution with `A = 0` is `(0, 1)`. -/
private theorem eq_one_of_sol_zero {B : K[X]} (h : X * 0 ^ 2 + B ^ 2 + 1 + X * 0 * B = 0) :
    B = 1 := by
  have h2 := two_eq_zero_of_charTwo (K := K)
  have : (B + 1) ^ 2 = 0 := by linear_combination h + B * h2
  linear_combination (pow_eq_zero_iff two_ne_zero).1 this - h2

/-- The degrees in a solution with `A ≠ 0`: either `deg A = deg B` and the index is
`2 deg B + 1`, or `deg A + 1 = deg B` and the index is `2 deg B`. -/
private theorem natDegree_sol {A B : K[X]} (h : X * A ^ 2 + B ^ 2 + 1 + X * A * B = 0)
    (hA : A ≠ 0) :
    ((X * A ^ 2 + B ^ 2).natDegree = 2 * B.natDegree + 1 ∧ A.natDegree = B.natDegree) ∨
      ((X * A ^ 2 + B ^ 2).natDegree = 2 * B.natDegree ∧ A.natDegree + 1 = B.natDegree) := by
  have h2 := two_eq_zero_of_charTwo (K := K)
  have hB : B ≠ 0 := by
    rintro rfl
    have := congrArg (eval 0) h
    simp at this
  have h1 : (X * A ^ 2).natDegree = 2 * A.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hA), natDegree_X, natDegree_pow]
    ring
  have h3 : (X * A * B).natDegree = 1 + A.natDegree + B.natDegree := by
    rw [natDegree_mul (mul_ne_zero X_ne_zero hA) hB, natDegree_mul X_ne_zero hA, natDegree_X]
  have he : X * A ^ 2 + B ^ 2 = X * A * B + 1 := by linear_combination h - (1 + X * A * B) * h2
  have hd : (X * A ^ 2 + B ^ 2).natDegree = 1 + A.natDegree + B.natDegree := by
    rw [he, natDegree_add_one', h3]
  have hB2 : (B ^ 2).natDegree = 2 * B.natDegree := natDegree_pow _ _
  rcases lt_or_gt_of_ne (show 2 * A.natDegree + 1 ≠ 2 * B.natDegree by omega) with hlt | hlt
  · rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hB2] at hd
    right
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hB2]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1] at hd
    left
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
    omega

/-- **Schinzel, Lemma 13**: over an algebraically closed field of characteristic `2`, two
solutions of `x A² + B² + 1 + x A B = 0` with the same `deg (x A² + B²)` are equal. -/
theorem eq_of_natDegree_X_mul_sq_add_sq_eq [IsAlgClosed K] {A B A' B' : K[X]}
    (h : X * A ^ 2 + B ^ 2 + 1 + X * A * B = 0) (h' : X * A' ^ 2 + B' ^ 2 + 1 + X * A' * B' = 0)
    (hn : (X * A ^ 2 + B ^ 2).natDegree = (X * A' ^ 2 + B' ^ 2).natDegree) :
    A = A' ∧ B = B' := by
  have h2 := two_eq_zero_of_charTwo (K := K)
  induction hk : (X * A ^ 2 + B ^ 2).natDegree using Nat.strong_induction_on
    generalizing A B A' B' with
  | _ k ih =>
  -- the solution `(0, 1)` is the only one of index `0`
  have hzero : ∀ {A B : K[X]}, X * A ^ 2 + B ^ 2 + 1 + X * A * B = 0 →
      (A = 0 ↔ (X * A ^ 2 + B ^ 2).natDegree = 0) := fun {A B} h ↦ by
    constructor
    · rintro rfl
      rw [eq_one_of_sol_zero h]
      simp
    · intro h0
      by_contra hA
      rcases natDegree_sol h hA with ⟨e, -⟩ | ⟨e, e'⟩ <;> omega
  by_cases hA : A = 0
  · have hA' : A' = 0 := (hzero h').2 (hn ▸ (hzero h).1 hA)
    subst hA hA'
    exact ⟨rfl, (eq_one_of_sol_zero h).trans (eq_one_of_sol_zero h').symm⟩
  have hA' : A' ≠ 0 := fun hA' ↦ hA ((hzero h).2 (hn.trans ((hzero h').1 hA')))
  have hb : B.natDegree = B'.natDegree := by
    rcases natDegree_sol h hA with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rcases natDegree_sol h' hA' with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
  have hlt : B.natDegree < k := by
    rcases natDegree_sol h hA with ⟨e, -⟩ | ⟨e, e'⟩ <;> omega
  obtain ⟨C, D, hCD, hB, -⟩ := exists_descent_of_charTwo h
  obtain ⟨C', D', hCD', hB', -⟩ := exists_descent_of_charTwo h'
  obtain ⟨rfl, rfl⟩ := ih _ hlt hCD hCD' (by rw [← hB, ← hB', hb]) (by rw [hB])
  rw [← hB'] at hB
  subst hB
  refine ⟨?_, rfl⟩
  have hfac : X * (A' - A) * (A' + A + B) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.1 hfac with hfac | hfac
  · exact (sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left X_ne_zero)).symm
  exfalso
  have hprod : X * A * A' = B ^ 2 + 1 := by
    linear_combination -h - X * A * hfac + (X * A ^ 2 + X * A * B + X * A * A') * h2
  have hd := congrArg natDegree hprod
  rw [natDegree_mul (mul_ne_zero X_ne_zero hA) hA', natDegree_mul X_ne_zero hA, natDegree_X,
    natDegree_add_one', natDegree_pow] at hd
  rcases natDegree_sol h hA with ⟨e, f⟩ | ⟨e, f⟩ <;>
    rcases natDegree_sol h' hA' with ⟨e', f'⟩ | ⟨e', f'⟩ <;> omega

/-- **Schinzel, Lemma 15**: over an algebraically closed field of characteristic `2`, a polynomial
`R` with `x³ R'² + 1 = R² + x² R R'` is `R_n` for `n = deg R`. -/
theorem eq_dicksonHalf_of_derivative [IsAlgClosed K] {R : K[X]}
    (h : X ^ 3 * derivative R ^ 2 + 1 = R ^ 2 + X ^ 2 * R * derivative R) :
    R = dicksonHalf K R.natDegree := by
  have h2 := two_eq_zero_of_charTwo (K := K)
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  obtain ⟨A, B, rfl⟩ := exists_eq_X_mul_sq_add_sq R
  have hd : derivative (X * A ^ 2 + B ^ 2) = A ^ 2 := by
    simp only [derivative_add, derivative_mul, derivative_X, derivative_sq, one_mul, C_ofNat]
    linear_combination (X * A * derivative A + B * derivative B) * h2
  rw [hd] at h
  have hsq : (X * A ^ 2 + B ^ 2 + 1 + X * A * B) ^ 2 = 0 := by
    linear_combination -h + (1 + X * A * B + X * A * B ^ 3 + X * A ^ 2 + X ^ 2 * A ^ 3 * B +
      B ^ 2) * h2
  have hsol := (pow_eq_zero_iff two_ne_zero).1 hsq
  obtain ⟨hAB, -⟩ := dicksonHalfPair_eq (R := K) (by exact h2K) (X * A ^ 2 + B ^ 2).natDegree
  obtain ⟨e1, e2⟩ := eq_of_natDegree_X_mul_sq_add_sq_eq hsol hAB (by
    rw [← dicksonHalf, natDegree_dicksonHalf h2K])
  rw [dicksonHalf, ← e1, ← e2]

/-- In characteristic `2` the derivative has even degree. -/
theorem even_natDegree_derivative (P : K[X]) : Even (derivative P).natDegree := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hP' : derivative P ≠ 0 := fun h ↦ by simp [h] at hodd
  have hc := leadingCoeff_ne_zero.2 hP'
  rw [leadingCoeff, coeff_derivative] at hc
  refine hc (mul_eq_zero_of_right _ ?_)
  obtain ⟨k, hk⟩ := hodd
  have : ((derivative P).natDegree : K) + 1 = ((2 * (k + 1) : ℕ) : K) := by
    rw [hk]
    push_cast
    ring
  rw [this, Nat.cast_mul, CharP.cast_eq_zero K 2, zero_mul]

omit [CharP K 2] in
/-- A separable polynomial over an algebraically closed field divides every nonzero polynomial
vanishing at its roots. -/
theorem dvd_of_separable_of_forall_isRoot [IsAlgClosed K] {R F : K[X]} (hR : R.Separable)
    (hF : F ≠ 0) (h : ∀ t, R.IsRoot t → F.IsRoot t) : R ∣ F := by
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R))]
  refine (C_mul_dvd (leadingCoeff_ne_zero.2 hR.ne_zero)).2
    ((Multiset.prod_X_sub_C_dvd_iff_le_roots hF _).2 ?_)
  refine (Multiset.le_iff_subset (nodup_roots hR)).2 fun t ht ↦ ?_
  exact (mem_roots hF).2 (h t ((mem_roots hR.ne_zero).1 ht))

omit [CharP K 2] in
/-- If `a ∣ b` with `deg b ≤ deg a`, then `b` is a constant multiple of `a`. -/
theorem exists_eq_C_mul_of_dvd {a b : K[X]} (ha : a ≠ 0) (hab : a ∣ b)
    (hd : b.natDegree ≤ a.natDegree) : ∃ γ : K, b = C γ * a := by
  obtain ⟨q, rfl⟩ := hab
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  rw [natDegree_mul ha hq] at hd
  rw [eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)]
  exact ⟨q.coeff 0, mul_comm _ _⟩

/-- **The differential equation of Schinzel's Lemma 18**, (50)–(54): over an algebraically
closed field of characteristic `2`, if `R` is separable of positive degree, `R(0) ≠ 0` and
`t³ R'(t)² = λ` at every root `t` of `R`, then `λ ≠ 0` and
`x³ R'² - λ = x² R R' - γ R²` for some `γ ≠ 0`. -/
theorem exists_derivative_eq_of_forall_isRoot [IsAlgClosed K] {R : K[X]} {l : K}
    (hR : R.Separable) (h0 : ¬ R.IsRoot 0) (hdeg : 0 < R.natDegree)
    (hl : ∀ t, R.IsRoot t → t ^ 3 * (derivative R).eval t ^ 2 = l) :
    l ≠ 0 ∧ ∃ γ : K, γ ≠ 0 ∧
      X ^ 3 * derivative R ^ 2 - C l = X ^ 2 * R * derivative R - C γ * R ^ 2 := by
  have h2 := two_eq_zero_of_charTwo (K := K)
  have hR' : derivative R ≠ 0 := fun h ↦ by
    have := hR
    rw [Separable, h, isCoprime_zero_right] at this
    exact hdeg.ne' (natDegree_eq_zero_of_isUnit this)
  obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root R (by
    rw [degree_eq_natDegree hR.ne_zero]; exact_mod_cast hdeg.ne')
  have hl0 : l ≠ 0 := by
    rw [← hl t₀ ht₀]
    refine mul_ne_zero (pow_ne_zero 3 fun h ↦ h0 (h ▸ ht₀)) (pow_ne_zero 2 ?_)
    simpa using hR.aeval_derivative_ne_zero (x := t₀) (by simpa using ht₀)
  refine ⟨hl0, ?_⟩
  set F := X ^ 3 * derivative R ^ 2 - C l with hF
  have hFd : F.natDegree = 3 + 2 * (derivative R).natDegree := by
    rw [hF, natDegree_sub_C, natDegree_mul (pow_ne_zero 3 X_ne_zero) (pow_ne_zero 2 hR'),
      natDegree_X_pow, natDegree_pow]
  have hF0 : F ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hFd; omega
  obtain ⟨V, hV⟩ := dvd_of_separable_of_forall_isRoot hR hF0 fun t ht ↦ by
    simp [hF, hl t ht]
  have hV0 : V ≠ 0 := fun h ↦ hF0 (by rw [hV, h, mul_zero])
  -- differentiating `(50)`
  have hdF : X ^ 2 * derivative R ^ 2 = derivative R * V + R * derivative V := by
    have := congrArg derivative hV
    simp only [hF, derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X_pow,
      derivative_sq, Nat.cast_ofNat, map_ofNat] at this
    linear_combination this - (X ^ 2 * derivative R ^ 2 +
      X ^ 3 * derivative R * derivative (derivative R)) * h2
  have hdvd : derivative R ∣ derivative V := by
    refine hR.symm.dvd_of_dvd_mul_left ?_
    rw [show R * derivative V = X ^ 2 * derivative R ^ 2 - derivative R * V by
      linear_combination -hdF]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _) (dvd_mul_right _ _)
  -- the degree count
  have hdeg' : (derivative V).natDegree ≤ (derivative R).natDegree := by
    have e := congrArg natDegree hV
    rw [natDegree_mul hR.ne_zero hV0, hFd] at e
    obtain ⟨a, ha⟩ := even_natDegree_derivative R
    obtain ⟨b, hb⟩ := even_natDegree_derivative V
    have h1 := natDegree_derivative_le R
    have h2 := natDegree_derivative_le V
    omega
  obtain ⟨γ, hγ⟩ := exists_eq_C_mul_of_dvd hR' hdvd hdeg'
  have hVe : V = X ^ 2 * derivative R - C γ * R := by
    refine mul_left_cancel₀ hR' ?_
    linear_combination -hdF - R * hγ
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have := congrArg (eval 0) hV
    exact hl0 (by simpa [hF, hVe] using this)
  exact ⟨γ, hγ0, by rw [hV, hVe]; ring⟩

/-- **Schinzel, Lemma 18**: over an algebraically closed field of characteristic `2`, if `R` is
separable of positive degree `n`, `R(0) ≠ 0` and `t³ R'(t)² = λ` at every root `t` of `R`, then
`λ ≠ 0` and `x R² = λ D_{2n+1}(x/γ, 1)` for some `γ ≠ 0`. -/
theorem X_mul_sq_eq_dickson [IsAlgClosed K] {R : K[X]} {l : K} (hR : R.Separable)
    (h0 : ¬ R.IsRoot 0) (hdeg : 0 < R.natDegree)
    (hl : ∀ t, R.IsRoot t → t ^ 3 * (derivative R).eval t ^ 2 = l) :
    l ≠ 0 ∧ ∃ γ : K, γ ≠ 0 ∧
      X * R ^ 2 = C l * (dickson 1 1 (2 * R.natDegree + 1)).comp (C γ⁻¹ * X) := by
  have h2 := two_eq_zero_of_charTwo (K := K)
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  obtain ⟨hl0, γ, hγ, h54⟩ := exists_derivative_eq_of_forall_isRoot hR h0 hdeg hl
  refine ⟨hl0, γ, hγ, ?_⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (l / γ) two_pos
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hα
    exact hα.elim hl0 hγ
  set q : K[X] := C γ * X
  set P := R.comp q
  set P' := (derivative R).comp q
  have hE := congrArg (·.comp q) h54
  simp only [sub_comp, mul_comp, pow_comp, X_comp, C_comp] at hE
  set R₁ := C α⁻¹ * P with hR₁
  have hR₁' : derivative R₁ = C α⁻¹ * (C γ * P') := by
    rw [hR₁, derivative_C_mul, derivative_comp, derivative_C_mul_X]
  have hu : C α * C α⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hα0, C_1]
  have hlc : C l = C α ^ 2 * C γ := by
    rw [← C_pow, ← C_mul, hα, div_mul_cancel₀ _ hγ]
  have hT : X ^ 3 * derivative R₁ ^ 2 + 1 = R₁ ^ 2 + X ^ 2 * R₁ * derivative R₁ := by
    refine mul_left_cancel₀ (C_ne_zero.2 hl0) ?_
    rw [hR₁', hR₁]
    linear_combination (C α⁻¹ ^ 2 * (C γ ^ 2 * X ^ 3 * P' ^ 2 - P ^ 2 - C γ * X ^ 2 * P * P')) *
        hlc + C γ * (C α * C α⁻¹ + 1) * (C γ ^ 2 * X ^ 3 * P' ^ 2 - P ^ 2 -
        C γ * X ^ 2 * P * P') * hu + hE + (C l - C γ * P ^ 2) * h2
  have hn : R₁.natDegree = R.natDegree := by
    rw [hR₁, natDegree_C_mul (inv_ne_zero hα0), natDegree_comp, natDegree_C_mul_X γ hγ, mul_one]
  have hD := X_mul_dicksonHalf_sq h2K R.natDegree
  rw [← hn, ← eq_dicksonHalf_of_derivative hT] at hD
  have hs : R₁.comp (C γ⁻¹ * X) = C α⁻¹ * R := by
    rw [hR₁, mul_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hγ, C_1, one_mul, comp_X]
  have hk : C l * C γ⁻¹ * C α⁻¹ ^ 2 = 1 := by
    have hk0 : l * γ⁻¹ * α⁻¹ ^ 2 = 1 := by
      rw [inv_pow, hα]
      field_simp
    rw [← C_pow, ← C_mul, ← C_mul, hk0, C_1]
  rw [← hn, ← hD, mul_comp, X_comp, pow_comp, hs]
  linear_combination (-(X * R ^ 2)) * hk

/-- **Lemma 18 at a translated point**: over an algebraically closed field of characteristic
`2`, if `Q` is separable of positive degree, `Q(η) ≠ 0` and `(y - η)³ Q'(y)² = λ` at every root
`y` of `Q`, then `λ ≠ 0` and `(x - η) Q² = λ D_{2 deg Q + 1}((x - η)/γ, 1)` for some `γ ≠ 0`. -/
theorem X_sub_C_mul_sq_eq_dickson [IsAlgClosed K] {Q : K[X]} {η l : K} (hQ : Q.Separable)
    (hη : ¬ Q.IsRoot η) (hdeg : 0 < Q.natDegree)
    (hl : ∀ y, Q.IsRoot y → (y - η) ^ 3 * (derivative Q).eval y ^ 2 = l) :
    l ≠ 0 ∧ ∃ γ : K, γ ≠ 0 ∧ (X - C η) * Q ^ 2 =
      C l * (dickson 1 1 (2 * Q.natDegree + 1)).comp (C γ⁻¹ * (X - C η)) := by
  set R := Q.comp (X + C η) with hRdef
  have hd : derivative R = (derivative Q).comp (X + C η) := by
    rw [hRdef, derivative_comp, derivative_X_add_C, one_mul]
  have hRn : R.natDegree = Q.natDegree := by
    rw [hRdef, natDegree_comp, natDegree_X_add_C, mul_one]
  have hR : R.Separable := by
    rw [Separable, hd]
    exact IsCoprime.map hQ (compRingHom (X + C η))
  have h0 : ¬ R.IsRoot 0 := by simpa [hRdef, IsRoot] using hη
  have hRl : ∀ t, R.IsRoot t → t ^ 3 * (derivative R).eval t ^ 2 = l := fun t ht ↦ by
    have := hl (t + η) (by simpa [hRdef, IsRoot] using ht)
    simpa [hd] using this
  obtain ⟨hl0, γ, hγ, he⟩ := X_mul_sq_eq_dickson hR h0 (hRn ▸ hdeg) hRl
  refine ⟨hl0, γ, hγ, ?_⟩
  have := congrArg (·.comp (X - C η)) he
  simp only [mul_comp, X_comp, pow_comp, C_comp, comp_assoc, hRn] at this
  rwa [hRdef, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X] at this

end Field

end Polynomial

end POLY
