/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic

public import Mathlib.Analysis.Complex.Polynomial.UnitTrinomial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree

/-!
# Trinomials with coefficients `±1` (Ljunggren, Selmer)

Let `n > 2m ≥ 2`, let `ε, ε' ∈ {1, -1}` (the units of `ℤ`), and write `d = gcd(n, m)`,
`n = d n₁`, `m = d m₁`. Ljunggren's theorem (synopsis item 5.9) classifies the reducible
trinomials `xⁿ + ε xᵐ + ε'`: the trinomial is irreducible over `ℚ` unless `n₁ + m₁ ≡ 0 (mod 3)`
and one of the following holds:

* `n₁` and `m₁` are both odd and `ε = 1`;
* `n₁` is even and `ε' = 1`;
* `m₁` is even and `ε = ε'`.

In these exceptional cases `xⁿ + ε xᵐ + ε' = (x^{2d} + ε^{m₁} ε'^{n₁} x^d + 1) g` with `g`
irreducible over `ℚ`. Since `xⁿ f(1/x)` replaces `m` by `n - m`, this covers every trinomial
`xⁿ ± xᵐ ± 1` with `n ≠ 2m`. The case `n = 2m` is excluded: `x³⁶ - x¹⁸ + 1 = Φ₁₀₈` is
irreducible.

In particular `xⁿ + x + 1` is irreducible over `ℚ` if and only if `n = 2` or `n ≢ 2 (mod 3)`
(for `n ≥ 1`); Selmer's theorem on `xⁿ - x - 1` is Mathlib's
`Polynomial.X_pow_sub_X_sub_one_irreducible_rat`. The proof determines the common roots of the
trinomial and its reversal, which are roots of unity of order dividing `6d`, by a residue table
modulo `6` checked by `decide`. Outside the exceptional cases Mathlib's
`Polynomial.IsUnitTrinomial.irreducible_of_coprime'` applies. In the exceptional cases these
common roots are simple roots of the trinomial and roots of the factor `x^{2d} + c x^d + 1`, so the
cofactor `g` has no root in common with its reversal; Ljunggren's argument (if `g = a b` then
`k = q a b*` satisfies `k k* = f f*`, so `k = ±f` or `±f*`) shows that `g` is irreducible. The
uniqueness of `±f, ±f*` follows the proof of Mathlib's
`Polynomial.IsUnitTrinomial.irreducible_of_coprime` and uses its lemma
`Polynomial.IsUnitTrinomial.irreducible_aux3`.

## Main definitions

* `POLY.Polynomial.IsLjunggrenExceptional n m ε ε'`: the exceptional cases of the
  classification.

## Main results

* `POLY.Polynomial.irreducible_X_pow_add_C_mul_X_pow_add_C`: outside the exceptional cases the
  trinomial is irreducible over `ℚ`.
* `POLY.Polynomial.IsLjunggrenExceptional.exists_eq_mul`: in the exceptional cases the
  trinomial is the product of `x^{2d} + ε^{m₁} ε'^{n₁} x^d + 1` and a polynomial irreducible
  over `ℚ`.
* `POLY.Polynomial.irreducible_X_pow_add_C_mul_X_pow_add_C_iff`: the trinomial is irreducible
  over `ℚ` iff the case is not exceptional.
* `POLY.Polynomial.irreducible_X_pow_add_X_add_one_iff`: `xⁿ + x + 1` is irreducible over `ℚ`
  iff `n = 2` or `n ≢ 2 (mod 3)`.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.3.5, p. 63 (Ljunggren), with
  Theorems 2.3.3 and 2.3.4, pp. 62–63, and the remarks on p. 64. Prasolov assumes `n ≥ 2m`; the
  sign `ε^{m₁} ε'^{n₁}` of the exceptional factor was fixed by computation in the synopsis.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The exceptional cases of Ljunggren's classification of the trinomials `xⁿ + ε xᵐ + ε'`:
with `d = gcd(n, m)`, `n₁ = n / d` and `m₁ = m / d`, the sum `n₁ + m₁` is divisible by `3`, and
either `n₁, m₁` are both odd and `ε = 1`, or `n₁` is even and `ε' = 1`, or `m₁` is even and
`ε = ε'`. -/
def IsLjunggrenExceptional (n m : ℕ) (ε ε' : ℤˣ) : Prop :=
  3 ∣ n / n.gcd m + m / n.gcd m ∧
    ((Odd (n / n.gcd m) ∧ Odd (m / n.gcd m) ∧ ε = 1) ∨ (Even (n / n.gcd m) ∧ ε' = 1) ∨
      (Even (m / n.gcd m) ∧ ε = ε'))

/-- The defining property of `POLY.Polynomial.IsLjunggrenExceptional`. -/
theorem isLjunggrenExceptional_iff {n m : ℕ} {ε ε' : ℤˣ} :
    IsLjunggrenExceptional n m ε ε' ↔
      3 ∣ n / n.gcd m + m / n.gcd m ∧
        ((Odd (n / n.gcd m) ∧ Odd (m / n.gcd m) ∧ ε = 1) ∨ (Even (n / n.gcd m) ∧ ε' = 1) ∨
          (Even (m / n.gcd m) ∧ ε = ε')) :=
  Iff.rfl

/-- The first coordinate of `ζᵏ` in the basis `1, ζ`, for a root `ζ` of `x² - x + 1`; it
depends only on `k mod 6`. -/
def sixthRootCoordA (k : ZMod 6) : ℤ :=
  if k = 0 then 1 else if k = 1 then 0 else if k = 2 then -1 else if k = 3 then -1
  else if k = 4 then 0 else 1

/-- The second coordinate of `ζᵏ` in the basis `1, ζ`, for a root `ζ` of `x² - x + 1`; it
depends only on `k mod 6`. -/
def sixthRootCoordB (k : ZMod 6) : ℤ :=
  if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 1 else if k = 3 then 0
  else if k = 4 then -1 else -1

/-- If `ζ² - ζ + 1 = 0`, then `ζᵏ = a + b ζ`, where `a` and `b` are the coordinates
`sixthRootCoordA` and `sixthRootCoordB` of `k mod 6`. -/
theorem pow_eq_sixthRootCoord {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 2 - ζ + 1 = 0)
    (k : ℕ) : ζ ^ k = sixthRootCoordA k + sixthRootCoordB k * ζ := by
  have h3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * hζ
  have h6 : ζ ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, h3]; norm_num
  rw [← Nat.mod_add_div k 6, pow_add, pow_mul, h6, one_pow, mul_one, Nat.cast_add,
    Nat.cast_mul, show ((6 : ℕ) : ZMod 6) = 0 from rfl, zero_mul, add_zero]
  have hk : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 6) <;> simp +decide [sixthRootCoordA, sixthRootCoordB]
  · linear_combination hζ
  · exact h3
  · linear_combination ζ * h3
  · linear_combination ζ ^ 2 * h3 - hζ

/-- A complex root `ζ` of `x² - x + 1` is not real, so `1` and `ζ` are linearly independent
over `ℤ`. -/
theorem eq_zero_of_add_mul_eq_zero {ζ : ℂ} (hζ : ζ ^ 2 - ζ + 1 = 0) {a b : ℤ}
    (h : (a : ℂ) + b * ζ = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hz : ζ = -a / b := by
      field_simp
      linear_combination h
    rw [hz] at hζ
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    have : ((a : ℂ) ^ 2 + a * b + b ^ 2) = 0 := by
      field_simp at hζ
      linear_combination hζ
    have : (a : ℝ) ^ 2 + a * b + b ^ 2 = 0 := by exact_mod_cast this
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    nlinarith [sq_nonneg ((a : ℝ) + b / 2), sq_pos_of_ne_zero this]
  subst hb
  simpa using h

/-- A primitive sixth root of unity satisfies `ζ² - ζ + 1 = 0`. -/
theorem sq_sub_add_one_eq_zero_of_isPrimitiveRoot {ζ : ℂ} (h : IsPrimitiveRoot ζ 6) :
    ζ ^ 2 - ζ + 1 = 0 := by
  have h6 := h.pow_eq_one
  have h3 : ζ ^ 3 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : ζ ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h3' : ζ ^ 3 = -1 := by
    have : (ζ ^ 3 - 1) * (ζ ^ 3 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) h3
    · linear_combination h0
  have : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination h3'
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd (by linear_combination (ζ - 1) * h0) h2
  · exact h0


/-- The residue table behind the common roots of `xⁿ + ε xᵐ + ε'` and its reversal, with
`N = n₁`, `M = m₁` modulo `6`, `e1 = ε`, `e2 = ε'` and `u = ζᴶ` for a primitive sixth root of
unity `ζ`: the conditions `u^{n₁ - 2m₁} = ε'` and `w² + εε' w + 1 = 0` for `w = u^{m₁}` force the
exceptional case and `u² + ε^{m₁} ε'^{n₁} u + 1 = 0`. Checked by `decide`. -/
theorem ljunggren_residues : ∀ (N M J : ZMod 6), ∀ e1 ∈ ({1, -1} : Finset ℤ),
    ∀ e2 ∈ ({1, -1} : Finset ℤ),
    ¬(N.val % 2 = 0 ∧ M.val % 2 = 0) → ¬(N.val % 3 = 0 ∧ M.val % 3 = 0) →
    sixthRootCoordA (J * (N - 2 * M)) = e2 → sixthRootCoordB (J * (N - 2 * M)) = 0 →
    sixthRootCoordA (2 * (J * M)) + e1 * e2 * sixthRootCoordA (J * M) + 1 = 0 →
    sixthRootCoordB (2 * (J * M)) + e1 * e2 * sixthRootCoordB (J * M) = 0 →
    ((N.val + M.val) % 3 = 0 ∧ ((N.val % 2 = 1 ∧ M.val % 2 = 1 ∧ e1 = 1) ∨
      (N.val % 2 = 0 ∧ e2 = 1) ∨ (M.val % 2 = 0 ∧ e1 = e2))) ∧
    sixthRootCoordA (2 * J) + e1 ^ (M.val % 2) * e2 ^ (N.val % 2) * sixthRootCoordA J + 1 = 0 ∧
    sixthRootCoordB (2 * J) + e1 ^ (M.val % 2) * e2 ^ (N.val % 2) * sixthRootCoordB J = 0 := by
  decide


/-- The residue table behind the factor `x^{2d} + c x^d + 1`, `c = ε^{m₁} ε'^{n₁}`: in the
exceptional cases both coordinates of `(-c)^{n₁} Tⁿ¹ + ε (-c)^{m₁} T^{m₁} + ε'` vanish, where
`T² - T + 1 = 0`. Checked by `decide`. -/
theorem ljunggren_residues_dvd : ∀ (N M : ZMod 6), ∀ e1 ∈ ({1, -1} : Finset ℤ),
    ∀ e2 ∈ ({1, -1} : Finset ℤ),
    ¬(N.val % 2 = 0 ∧ M.val % 2 = 0) → ¬(N.val % 3 = 0 ∧ M.val % 3 = 0) →
    ((N.val + M.val) % 3 = 0 ∧ ((N.val % 2 = 1 ∧ M.val % 2 = 1 ∧ e1 = 1) ∨
      (N.val % 2 = 0 ∧ e2 = 1) ∨ (M.val % 2 = 0 ∧ e1 = e2))) →
    (-(e1 ^ (M.val % 2) * e2 ^ (N.val % 2))) ^ (N.val % 2) * sixthRootCoordA N +
      e1 * (-(e1 ^ (M.val % 2) * e2 ^ (N.val % 2))) ^ (M.val % 2) * sixthRootCoordA M + e2 = 0 ∧
    (-(e1 ^ (M.val % 2) * e2 ^ (N.val % 2))) ^ (N.val % 2) * sixthRootCoordB N +
      e1 * (-(e1 ^ (M.val % 2) * e2 ^ (N.val % 2))) ^ (M.val % 2) * sixthRootCoordB M = 0 := by
  decide


/-- A unit of `ℤ` is `1` or `-1`. -/
theorem units_int_mem (ε : ℤˣ) : (ε : ℤ) ∈ ({1, -1} : Finset ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- A unit of `ℤ` squares to `1` in `ℂ`. -/
theorem units_int_sq (ε : ℤˣ) : (ε : ℂ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- A common root `z` of `xⁿ + ε xᵐ + ε'` and its reversal `1 + ε x^{n-m} + ε' xⁿ` satisfies
`z^{n-2m} = ε'` and `w² + εε' w + 1 = 0` for `w = zᵐ`. -/
theorem pow_eq_and_sq_add_of_common_root {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {ε ε' : ℤˣ} {z : ℂ} (h1 : z ^ n + ε * z ^ m + ε' = 0)
    (h2 : 1 + ε * z ^ (n - m) + ε' * z ^ n = 0) :
    z ^ (n - 2 * m) = ε' ∧ (z ^ m) ^ 2 + ((ε * ε' : ℤˣ) : ℤ) * z ^ m + 1 = 0 := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_pow (by omega), mul_zero, zero_add, zero_add] at h1
    simp at h1
  have hn : z ^ n = z ^ (n - 2 * m) * (z ^ m) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hnm : z ^ (n - m) = z ^ (n - 2 * m) * z ^ m := by
    rw [← pow_add]; congr 1; omega
  rw [hn] at h1 h2
  rw [hnm] at h2
  have he := units_int_sq ε
  have he' := units_int_sq ε'
  have hw : z ^ m ≠ 0 := pow_ne_zero _ hz
  have hA : z ^ (n - 2 * m) = ε' := by
    have : (ε : ℂ) * z ^ m * (ε' - z ^ (n - 2 * m)) = 0 := by
      linear_combination (ε' : ℂ) * h1 - h2 - he'
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by simp)
      · exact absurd h hw
    · exact (sub_eq_zero.1 h).symm
  refine ⟨hA, ?_⟩
  rw [hA] at h1
  push_cast
  linear_combination (ε' : ℂ) * h1 - ((z ^ m) ^ 2 + 1) * he'


/-- If `e² = 1` and `w² + e w + 1 = 0`, then `w³ = e`. -/
theorem pow_three_eq_of_sq_add {w e : ℂ} (he : e ^ 2 = 1) (h : w ^ 2 + e * w + 1 = 0) :
    w ^ 3 = e := by
  linear_combination (w - e) * h + w * he

/-- A common root `z` of the trinomial and its reversal satisfies `z^{6 gcd(n, m)} = 1`. -/
theorem pow_six_mul_gcd_eq_one {n m : ℕ} (hmn : 2 * m < n) {ε ε' : ℤˣ} {z : ℂ}
    (hA : z ^ (n - 2 * m) = ε') (hw : (z ^ m) ^ 2 + ((ε * ε' : ℤˣ) : ℤ) * z ^ m + 1 = 0) :
    z ^ (6 * n.gcd m) = 1 := by
  have he : (((ε * ε' : ℤˣ) : ℤ) : ℂ) ^ 2 = 1 := units_int_sq _
  have h3 := pow_three_eq_of_sq_add he hw
  have h6m : z ^ (6 * m) = 1 := by
    rw [show 6 * m = m * 3 * 2 by ring, pow_mul, pow_mul, h3, he]
  have h2 : z ^ (2 * (n - 2 * m)) = 1 := by
    rw [mul_comm, pow_mul, hA, units_int_sq]
  have hG := (pow_gcd_eq_one (a := z) (m := 6 * m) (n := 2 * (n - 2 * m))).2 ⟨h6m, h2⟩
  have hdvd : (6 * m).gcd (2 * (n - 2 * m)) ∣ 6 * n.gcd m := by
    rw [← Nat.gcd_mul_left]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
    have h6n : 6 * n = 3 * (2 * (n - 2 * m)) + 2 * (6 * m) := by omega
    rw [h6n]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, pow_mul, hG, one_pow]


/-- The primitive sixth root of unity `exp(2πi/6)`. -/
theorem isPrimitiveRoot_exp_six :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ))) 6 :=
  Complex.isPrimitiveRoot_exp 6 (by norm_num)

/-- If `ζᵏ` equals an integer `a`, then its coordinates are `(a, 0)`. -/
theorem coords_of_eq {ζ : ℂ} (hζ : ζ ^ 2 - ζ + 1 = 0) {k : ℕ} {a : ℤ} (h : ζ ^ k = a) :
    sixthRootCoordA k = a ∧ sixthRootCoordB k = 0 := by
  rw [pow_eq_sixthRootCoord hζ] at h
  have := eq_zero_of_add_mul_eq_zero hζ (a := sixthRootCoordA k - a) (b := sixthRootCoordB k)
    (by push_cast; linear_combination h)
  exact ⟨by linarith [this.1], this.2⟩

/-- The coordinates of the relation `(ζᵏ)² + e ζᵏ + 1 = 0`. -/
theorem coords_of_sq_add {ζ : ℂ} (hζ : ζ ^ 2 - ζ + 1 = 0) {k : ℕ} {e : ℤ}
    (h : (ζ ^ k) ^ 2 + e * ζ ^ k + 1 = 0) :
    sixthRootCoordA (2 * (k : ZMod 6)) + e * sixthRootCoordA k + 1 = 0 ∧
      sixthRootCoordB (2 * (k : ZMod 6)) + e * sixthRootCoordB k = 0 := by
  rw [← pow_mul, mul_comm, pow_eq_sixthRootCoord hζ, pow_eq_sixthRootCoord hζ] at h
  push_cast at h
  exact eq_zero_of_add_mul_eq_zero hζ (by push_cast; linear_combination h)

/-- Conversely, vanishing coordinates give `(ζᵏ)² + e ζᵏ + 1 = 0`. -/
theorem sq_add_of_coords {ζ : ℂ} (hζ : ζ ^ 2 - ζ + 1 = 0) {k : ℕ} {e : ℤ}
    (hA : sixthRootCoordA (2 * (k : ZMod 6)) + e * sixthRootCoordA k + 1 = 0)
    (hB : sixthRootCoordB (2 * (k : ZMod 6)) + e * sixthRootCoordB k = 0) :
    (ζ ^ k) ^ 2 + e * ζ ^ k + 1 = 0 := by
  rw [← pow_mul, mul_comm, pow_eq_sixthRootCoord hζ, pow_eq_sixthRootCoord hζ]
  push_cast
  have hA' : ((sixthRootCoordA (2 * (k : ZMod 6)) + e * sixthRootCoordA k + 1 : ℤ) : ℂ) = 0 := by
    rw [hA]; simp
  have hB' : ((sixthRootCoordB (2 * (k : ZMod 6)) + e * sixthRootCoordB k : ℤ) : ℂ) = 0 := by
    rw [hB]; simp
  push_cast at hA' hB'
  linear_combination hA' + ζ * hB'


/-- A power of a unit of `ℤ` depends only on the parity of the exponent, read modulo `6`. -/
theorem units_int_pow_cast (ε : ℤˣ) (k : ℕ) :
    ((ε ^ k : ℤˣ) : ℤ) = (ε : ℤ) ^ ((k : ZMod 6).val % 2) := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd k (by norm_num : 2 ∣ 6), Int.units_pow_eq_pow_mod_two,
    Units.val_pow_eq_pow_val]

/-- **Common roots**: if `xⁿ + ε xᵐ + ε'` and its reversal have a common complex root `z`, then
the case is exceptional and `u = z^d`, `d = gcd(n, m)`, is a root of
`u² + ε^{m₁} ε'^{n₁} u + 1`. Prasolov, Theorem 2.3.5, p. 63. -/
theorem isLjunggrenExceptional_of_common_root {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {ε ε' : ℤˣ} {z : ℂ} (h1 : z ^ n + ε * z ^ m + ε' = 0)
    (h2 : 1 + ε * z ^ (n - m) + ε' * z ^ n = 0) :
    IsLjunggrenExceptional n m ε ε' ∧ (z ^ n.gcd m) ^ 2 +
      (((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ) : ℂ) * z ^ n.gcd m + 1 = 0 := by
  unfold IsLjunggrenExceptional
  obtain ⟨hA, hw⟩ := pow_eq_and_sq_add_of_common_root hm hmn h1 h2
  have h6 := pow_six_mul_gcd_eq_one hmn hA hw
  have hd : 0 < n.gcd m := Nat.gcd_pos_of_pos_right _ hm
  have hn : n = n.gcd m * (n / n.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
  have hm' : m = n.gcd m * (m / n.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
  have hcop : Nat.Coprime (n / n.gcd m) (m / n.gcd m) := Nat.coprime_div_gcd_div_gcd hd
  set d := n.gcd m
  set n₁ := n / d
  set m₁ := m / d
  have h21 : 2 * m₁ ≤ n₁ := by
    have : d * (2 * m₁) < d * n₁ := by rw [← hn, mul_left_comm, ← hm']; exact hmn
    exact (Nat.lt_of_mul_lt_mul_left this).le
  have hζ := isPrimitiveRoot_exp_six
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ))
  have hζ2 := sq_sub_add_one_eq_zero_of_isPrimitiveRoot hζ
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := z ^ d) (by rw [← pow_mul, mul_comm]; exact h6)
  have hP : z ^ (n - 2 * m) = ζ ^ (j * (n₁ - 2 * m₁)) := by
    rw [pow_mul, hj, ← pow_mul, Nat.mul_sub, ← hn, mul_left_comm, ← hm']
  have hQ : z ^ m = ζ ^ (j * m₁) := by rw [pow_mul, hj, ← pow_mul, ← hm']
  rw [hP] at hA
  rw [hQ] at hw
  obtain ⟨hA1, hA2⟩ := coords_of_eq hζ2 hA
  obtain ⟨hw1, hw2⟩ := coords_of_sq_add hζ2 hw
  push_cast [Nat.cast_sub h21] at hA1 hA2 hw1 hw2
  have hc2 : ¬((n₁ : ZMod 6).val % 2 = 0 ∧ (m₁ : ZMod 6).val % 2 = 0) := by
    rw [ZMod.val_natCast, ZMod.val_natCast]
    rintro ⟨h1, h2⟩
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : n₁ % 2 = 0))
      (Nat.dvd_of_mod_eq_zero (by omega : m₁ % 2 = 0))
    rw [hcop] at this
    omega
  have hc3 : ¬((n₁ : ZMod 6).val % 3 = 0 ∧ (m₁ : ZMod 6).val % 3 = 0) := by
    rw [ZMod.val_natCast, ZMod.val_natCast]
    rintro ⟨h1, h2⟩
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : n₁ % 3 = 0))
      (Nat.dvd_of_mod_eq_zero (by omega : m₁ % 3 = 0))
    rw [hcop] at this
    omega
  obtain ⟨⟨hex1, hex2⟩, hr1, hr2⟩ := ljunggren_residues n₁ m₁ j ε (units_int_mem ε) ε'
    (units_int_mem ε') hc2 hc3 hA1 hA2 (by simpa using hw1) (by simpa using hw2)
  rw [ZMod.val_natCast, ZMod.val_natCast] at hex1 hex2
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rcases hex2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Nat.odd_iff.2 (by omega), Nat.odd_iff.2 (by omega), Units.val_eq_one.1 h3⟩
    · exact Or.inr (Or.inl ⟨Nat.even_iff.2 (by omega), Units.val_eq_one.1 h2⟩)
    · exact Or.inr (Or.inr ⟨Nat.even_iff.2 (by omega), Units.val_inj.1 h2⟩)
  · rw [← hj]
    refine sq_add_of_coords hζ2 ?_ ?_
    · rw [Units.val_mul, units_int_pow_cast, units_int_pow_cast]; exact hr1
    · rw [Units.val_mul, units_int_pow_cast, units_int_pow_cast]; exact hr2


/-- In the exceptional cases `x^{2d} + ε^{m₁} ε'^{n₁} x^d + 1` divides `xⁿ + ε xᵐ + ε'`. The
proof works modulo the factor, where `T = -c x^d` satisfies `T² - T + 1 = 0`. -/
theorem dvd_of_isLjunggrenExceptional {n m : ℕ} (hm : 1 ≤ m) {ε ε' : ℤˣ}
    (h : IsLjunggrenExceptional n m ε ε') :
    (X ^ (2 * n.gcd m) + C ((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ) *
      X ^ n.gcd m + 1 : ℤ[X]) ∣ X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) := by
  unfold IsLjunggrenExceptional at h
  have hd : 0 < n.gcd m := Nat.gcd_pos_of_pos_right _ hm
  have hn : n = n.gcd m * (n / n.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
  have hm' : m = n.gcd m * (m / n.gcd m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
  have hcop : Nat.Coprime (n / n.gcd m) (m / n.gcd m) := Nat.coprime_div_gcd_div_gcd hd
  set d := n.gcd m
  set n₁ := n / d
  set m₁ := m / d
  set c : ℤˣ := ε ^ m₁ * ε' ^ n₁ with hc
  set q : ℤ[X] := X ^ (2 * d) + C (c : ℤ) * X ^ d + 1
  set π := Ideal.Quotient.mk (Ideal.span {q})
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have hc2 : (C (c : ℤ)) ^ 2 = 1 := by
    rw [← C_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, C_1]
  have hq : π q = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  set T := π (C (-(c : ℤ)) * X ^ d)
  have hT : T ^ 2 - T + 1 = 0 := by
    rw [← hq]
    simp only [T, ← map_pow, ← map_sub, ← map_add, ← map_one π]
    congr 1
    simp only [q, C_neg]
    linear_combination (X ^ (2 * d) : ℤ[X]) * hc2
  have hπC (a : ℤ) : π (C a) = (a : ℤ[X] ⧸ Ideal.span {q}) := eq_intCast (π.comp C) a
  have hX : π (X ^ d) = (((-c : ℤˣ) : ℤ) : ℤ[X] ⧸ Ideal.span {q}) * T := by
    rw [← hπC, ← map_mul, ← mul_assoc, ← C_mul, Units.val_neg, neg_mul_neg, ← sq,
      ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, C_1, one_mul]
  have hpow (k : ℕ) : π (X ^ d) ^ k = ((((-c : ℤˣ) : ℤ) ^ ((k : ZMod 6).val % 2) : ℤ) :
      ℤ[X] ⧸ Ideal.span {q}) * (sixthRootCoordA k + sixthRootCoordB k * T) := by
    rw [hX, mul_pow, pow_eq_sixthRootCoord hT k, ← Int.cast_pow, ← Units.val_pow_eq_pow_val,
      units_int_pow_cast]
  have hc2' : ¬((n₁ : ZMod 6).val % 2 = 0 ∧ (m₁ : ZMod 6).val % 2 = 0) := by
    rw [ZMod.val_natCast, ZMod.val_natCast]
    rintro ⟨h1, h2⟩
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : n₁ % 2 = 0))
      (Nat.dvd_of_mod_eq_zero (by omega : m₁ % 2 = 0))
    rw [hcop] at this
    omega
  have hc3' : ¬((n₁ : ZMod 6).val % 3 = 0 ∧ (m₁ : ZMod 6).val % 3 = 0) := by
    rw [ZMod.val_natCast, ZMod.val_natCast]
    rintro ⟨h1, h2⟩
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : n₁ % 3 = 0))
      (Nat.dvd_of_mod_eq_zero (by omega : m₁ % 3 = 0))
    rw [hcop] at this
    omega
  have hex : ((n₁ : ZMod 6).val + (m₁ : ZMod 6).val) % 3 = 0 ∧
      (((n₁ : ZMod 6).val % 2 = 1 ∧ (m₁ : ZMod 6).val % 2 = 1 ∧ (ε : ℤ) = 1) ∨
      ((n₁ : ZMod 6).val % 2 = 0 ∧ (ε' : ℤ) = 1) ∨ ((m₁ : ZMod 6).val % 2 = 0 ∧ (ε : ℤ) = ε')) := by
    rw [ZMod.val_natCast, ZMod.val_natCast]
    obtain ⟨h3, h2⟩ := h
    refine ⟨by omega, ?_⟩
    rcases h2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl
        ⟨by rw [Nat.odd_iff] at h1; omega, by rw [Nat.odd_iff] at h2; omega, by rw [h3]; rfl⟩
    · exact Or.inr (Or.inl ⟨by rw [Nat.even_iff] at h1; omega, by rw [h2]; rfl⟩)
    · exact Or.inr (Or.inr ⟨by rw [Nat.even_iff] at h1; omega, by rw [h2]⟩)
  obtain ⟨k0, k1⟩ := ljunggren_residues_dvd n₁ m₁ ε (units_int_mem ε) ε' (units_int_mem ε')
    hc2' hc3' hex
  have hcv : ((-c : ℤˣ) : ℤ) =
      -((ε : ℤ) ^ ((m₁ : ZMod 6).val % 2) * (ε' : ℤ) ^ ((n₁ : ZMod 6).val % 2)) := by
    rw [Units.val_neg, hc, Units.val_mul, units_int_pow_cast, units_int_pow_cast]
  rw [← hcv] at k0 k1
  have k0' := congrArg (Int.cast : ℤ → ℤ[X] ⧸ Ideal.span {q}) k0
  have k1' := congrArg (Int.cast : ℤ → ℤ[X] ⧸ Ideal.span {q}) k1
  push_cast at k0' k1'
  rw [map_add, map_add, map_mul, hn, hm', pow_mul, pow_mul, map_pow π (X ^ d) n₁,
    map_pow π (X ^ d) m₁, hpow, hpow, hπC, hπC]
  push_cast
  linear_combination k0' + T * k1'


/-- A common root of the trinomial and its reversal is a simple root of the trinomial:
`z f'(z) = n zⁿ + ε m zᵐ = 0` together with `|zᵐ| = 1` would force `n = m`. -/
theorem not_sq_dvd_of_common_root {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {ε ε' : ℤˣ} {z : ℂ} (h1 : z ^ n + ε * z ^ m + ε' = 0)
    (h2 : 1 + ε * z ^ (n - m) + ε' * z ^ n = 0) :
    ¬(X - C z) ^ 2 ∣ (X ^ n + C ((ε : ℤ) : ℂ) * X ^ m + C ((ε' : ℤ) : ℂ) : ℂ[X]) := by
  rintro ⟨K, hK⟩
  have hd := congrArg (fun p ↦ (derivative p).eval z) hK
  simp only [derivative_add, derivative_C, derivative_mul, derivative_pow, derivative_sub,
    derivative_X, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, sub_self, eval_one,
    eval_zero] at hd
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
    add_zero, sub_zero, mul_one, zero_add, Nat.add_one_sub_one, pow_one] at hd
  obtain ⟨hA, hw⟩ := pow_eq_and_sq_add_of_common_root hm hmn h1 h2
  have hw3 := pow_three_eq_of_sq_add (units_int_sq _) hw
  have hnorm : ‖z ^ m‖ = 1 := by
    have h := congrArg norm hw3
    rw [norm_pow] at h
    have h' : ‖(((ε * ε' : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (ε * ε') with h0 | h0 <;> simp [h0]
    rw [h'] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hn : z ^ n = ε' * (z ^ m) ^ 2 := by
    rw [← hA, ← pow_mul, ← pow_add]; congr 1; omega
  have key : (n : ℂ) * ε' * z ^ m + ε * m = 0 := by
    have hzn : z * z ^ (n - 1) = z ^ n := by rw [← pow_succ']; congr 1; omega
    have hzm : z * z ^ (m - 1) = z ^ m := by rw [← pow_succ']; congr 1; omega
    have : (z ^ m) * ((n : ℂ) * ε' * z ^ m + ε * m) = 0 := by
      linear_combination z * hd - (n : ℂ) * hn - (n : ℂ) * hzn - (ε : ℂ) * m * hzm
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hz)
  have h3 := congrArg norm (eq_neg_of_add_eq_zero_left key)
  rw [norm_neg, norm_mul, norm_mul, norm_mul, hnorm] at h3
  have he : ‖((ε : ℤ) : ℂ)‖ = 1 := by rcases Int.units_eq_one_or ε with h0 | h0 <;> simp [h0]
  have he' : ‖((ε' : ℤ) : ℂ)‖ = 1 := by rcases Int.units_eq_one_or ε' with h0 | h0 <;> simp [h0]
  rw [he, he', Complex.norm_natCast, Complex.norm_natCast] at h3
  have : (n : ℝ) = m := by linarith
  exact absurd (by exact_mod_cast this : n = m) (by omega)

section LjunggrenArgument

/-- For a unit trinomial `p`, the only `q ∈ ℤ[x]` with `q q* = p p*` are `±p` and `±p*`. This is
extracted from the proof of Mathlib's `Polynomial.IsUnitTrinomial.irreducible_of_coprime`. -/
theorem IsUnitTrinomial.eq_of_mul_mirror_eq {p q : ℤ[X]} (hp : p.IsUnitTrinomial)
    (hpq : p * p.mirror = q * q.mirror) :
    q = p ∨ q = -p ∨ q = p.mirror ∨ q = -p.mirror := by
  have hq : IsUnitTrinomial q := (isUnitTrinomial_iff'' hpq).mp hp
  obtain ⟨k, m, n, hkm, hmn, u, v, w, hp⟩ := hp
  obtain ⟨k', m', n', hkm', hmn', x, y, z, hq⟩ := hq
  have hk : k = k' := by
    rw [← mul_right_inj' (show 2 ≠ 0 from two_ne_zero), ←
      trinomial_natTrailingDegree hkm hmn u.ne_zero, ← hp, ← natTrailingDegree_mul_mirror, hpq,
      natTrailingDegree_mul_mirror, hq, trinomial_natTrailingDegree hkm' hmn' x.ne_zero]
  have hn : n = n' := by
    rw [← mul_right_inj' (show 2 ≠ 0 from two_ne_zero), ← trinomial_natDegree hkm hmn w.ne_zero, ←
      hp, ← natDegree_mul_mirror, hpq, natDegree_mul_mirror, hq,
      trinomial_natDegree hkm' hmn' z.ne_zero]
  subst hk
  subst hn
  rcases eq_or_eq_neg_of_sq_eq_sq (y : ℤ) (v : ℤ)
      ((Int.isUnit_sq y.isUnit).trans (Int.isUnit_sq v.isUnit).symm) with
    (h1 | h1)
  · rw [h1] at hq
    rcases IsUnitTrinomial.irreducible_aux3 hkm hmn hkm' hmn' u v w x z hp hq hpq with (h2 | h2)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h2))
  · rw [h1] at hq
    rw [trinomial_def] at hp
    rw [← neg_inj, neg_add, neg_add, ← neg_mul, ← neg_mul, ← neg_mul, ← C_neg, ← C_neg, ← C_neg]
      at hp
    rw [← neg_mul_neg, ← mirror_neg] at hpq
    rcases IsUnitTrinomial.irreducible_aux3 hkm hmn hkm' hmn' (-u) (-v) (-w) x z hp hq hpq with
      (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr p.mirror_neg))

/-- A factor `a` of a factor `h` of a unit trinomial, with `a* = ±a`, is a unit when `h` and `h*`
have no common complex root. -/
theorem isUnit_of_mirror_eq {g h a : ℤ[X]} (hg : g.IsUnitTrinomial) (hhg : h ∣ g) (hah : a ∣ h)
    (hroot : ∀ z : ℂ, ¬(aeval z h = 0 ∧ aeval z h.mirror = 0))
    (ha : a.mirror = a ∨ a.mirror = -a) : IsUnit a := by
  have hag : a ∣ g := hah.trans hhg
  rcases Nat.eq_zero_or_pos a.natDegree with h0 | (hpos : 0 < a.natDegree)
  · obtain ⟨b, hb⟩ := hag
    have hl := hg.leadingCoeff_isUnit
    rw [hb, leadingCoeff_mul] at hl
    rw [eq_C_of_natDegree_eq_zero h0, isUnit_C, ← h0]
    exact isUnit_of_mul_isUnit_left hl
  exfalso
  rw [natDegree_pos_iff_degree_pos,
    ← degree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int] at hpos
  obtain ⟨z, hz⟩ := Complex.exists_root hpos
  rw [IsRoot, eval_map_algebraMap] at hz
  obtain ⟨b, rfl⟩ := hah
  refine hroot z ⟨by rw [map_mul, hz, zero_mul], ?_⟩
  rw [mirror_mul_of_domain, map_mul]
  rcases ha with ha | ha <;> rw [ha] <;> simp [hz]

/-- **Ljunggren's argument**: let `g = q h` be a unit trinomial with `q* = q`. If `h` is not a unit
and `h` and `h*` have no common complex root, then `h` is irreducible: a factorization `h = a b`
gives `k = q a b*` with `k k* = g g*`, so `k = ±g` or `k = ±g*`, whence `b* = ±b` or `a* = ±a`. -/
theorem irreducible_of_eq_mul_of_mirror_eq {g q h : ℤ[X]} (hg : g.IsUnitTrinomial)
    (hgq : g = q * h) (hq : q.mirror = q) (hh : ¬IsUnit h)
    (hroot : ∀ z : ℂ, ¬(aeval z h = 0 ∧ aeval z h.mirror = 0)) : Irreducible h := by
  have hg0 := hg.ne_zero
  have hq0 : q ≠ 0 := by rintro rfl; rw [zero_mul] at hgq; exact hg0 hgq
  refine ⟨hh, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; rw [hab, mul_zero] at hgq; exact hg0 hgq
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; rw [hab, mul_zero] at hgq; exact hg0 hgq
  have hhg : h ∣ g := ⟨q, by rw [hgq, mul_comm]⟩
  have key : g * g.mirror = (q * a * b.mirror) * (q * a * b.mirror).mirror := by
    simp only [hgq, hab, mirror_mul_of_domain, mirror_mirror, hq]
    ring
  rcases IsUnitTrinomial.eq_of_mul_mirror_eq hg key with hk | hk | hk | hk
  · refine Or.inr (isUnit_of_mirror_eq hg hhg ⟨a, by rw [hab, mul_comm]⟩ hroot (Or.inl ?_))
    rw [hgq, hab, ← mul_assoc] at hk
    exact mul_left_cancel₀ (mul_ne_zero hq0 ha0) hk
  · refine Or.inr (isUnit_of_mirror_eq hg hhg ⟨a, by rw [hab, mul_comm]⟩ hroot (Or.inr ?_))
    rw [hgq, hab, ← mul_assoc, ← mul_neg] at hk
    exact mul_left_cancel₀ (mul_ne_zero hq0 ha0) hk
  · refine Or.inl (isUnit_of_mirror_eq hg hhg ⟨b, hab⟩ hroot (Or.inl ?_))
    rw [hgq, hab, mirror_mul_of_domain, mirror_mul_of_domain, hq, ← mul_assoc] at hk
    exact (mul_left_cancel₀ hq0 (mul_right_cancel₀ (mirror_eq_zero.not.2 hb0) hk)).symm
  · refine Or.inl (isUnit_of_mirror_eq hg hhg ⟨b, hab⟩ hroot (Or.inr ?_))
    rw [hgq, hab, mirror_mul_of_domain, mirror_mul_of_domain, hq, ← mul_assoc, ← neg_mul,
      ← mul_neg] at hk
    exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hq0
      (mul_right_cancel₀ (mirror_eq_zero.not.2 hb0) hk)).symm


end LjunggrenArgument

section Main

/-- `xⁿ + ε xᵐ + ε'` as a Mathlib trinomial. -/
theorem X_pow_add_eq_trinomial (n m : ℕ) (ε ε' : ℤˣ) :
    (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = trinomial 0 m n (ε' : ℤ) ε 1 := by
  simp only [trinomial, pow_zero, mul_one, C_1, one_mul]
  ring

/-- Common complex roots of `xⁿ + ε xᵐ + ε'` and its mirror, written out. -/
theorem aeval_common_root {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) {ε ε' : ℤˣ} {z : ℂ}
    (h : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0 ∧
      aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).mirror = 0) :
    z ^ n + ε * z ^ m + ε' = 0 ∧ 1 + ε * z ^ (n - m) + ε' * z ^ n = 0 := by
  rw [X_pow_add_eq_trinomial n m ε ε', trinomial_mirror (by omega) (by omega)
    (by simp) (by simp)] at h
  simp only [trinomial, map_add, map_mul, aeval_X_pow, eq_intCast, pow_zero, mul_one, one_mul,
    add_zero, map_intCast, map_one] at h
  refine ⟨by linear_combination h.1, by linear_combination h.2⟩

/-- `xⁿ + ε xᵐ + ε'` is monic for `0 < m < n`. -/
theorem monic_X_pow_add {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (ε ε' : ℤˣ) :
    (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).Monic := by
  rw [X_pow_add_eq_trinomial]
  exact trinomial_monic (by omega) hmn

/-- `xⁿ + ε xᵐ + ε'` is a unit trinomial for `0 < m < n`. -/
theorem isUnitTrinomial_X_pow_add {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (ε ε' : ℤˣ) :
    (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).IsUnitTrinomial :=
  ⟨0, m, n, by omega, hmn, ε', ε, 1, X_pow_add_eq_trinomial n m ε ε'⟩

/-- **Ljunggren's theorem, irreducible case**: let `n > 2m ≥ 2` and `ε, ε' = ±1`. Outside the
exceptional cases of `POLY.Polynomial.IsLjunggrenExceptional`, the trinomial
`xⁿ + ε xᵐ + ε'` is irreducible over `ℚ`. Prasolov, Theorem 2.3.5, p. 63. -/
theorem irreducible_X_pow_add_C_mul_X_pow_add_C {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {ε ε' : ℤˣ} (h : ¬ IsLjunggrenExceptional n m ε ε') :
    Irreducible ((X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).map (Int.castRingHom ℚ)) := by
  have hut := isUnitTrinomial_X_pow_add (n := n) (m := m) hm (by omega) ε ε'
  have hirr : Irreducible (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) :=
    hut.irreducible_of_coprime' fun z hz ↦ by
      obtain ⟨h1, h2⟩ := aeval_common_root hm hmn hz
      exact h (isLjunggrenExceptional_of_common_root hm hmn h1 h2).1
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_X_pow_add (n := n) (m := m) hm (by omega) ε ε').isPrimitive).mp hirr

/-- The factor `x^{2d} + c x^d + 1` has degree `2d` and is monic. -/
theorem natDegree_exceptional_factor (d : ℕ) (hd : 0 < d) (c : ℤ) :
    (X ^ (2 * d) + C c * X ^ d + 1 : ℤ[X]).natDegree = 2 * d ∧
      (X ^ (2 * d) + C c * X ^ d + 1 : ℤ[X]).Monic := by
  have h : (X ^ (2 * d) + C c * X ^ d + 1 : ℤ[X]) = trinomial 0 d (2 * d) 1 c 1 := by
    simp only [trinomial, pow_zero, mul_one, C_1]
    ring
  rw [h]
  exact ⟨trinomial_natDegree hd (by omega) one_ne_zero, trinomial_monic hd (by omega)⟩

/-- The factor `x^{2d} + c x^d + 1` is its own mirror. -/
theorem mirror_exceptional_factor (d : ℕ) (hd : 0 < d) (c : ℤ) :
    (X ^ (2 * d) + C c * X ^ d + 1 : ℤ[X]).mirror = X ^ (2 * d) + C c * X ^ d + 1 := by
  have h : (X ^ (2 * d) + C c * X ^ d + 1 : ℤ[X]) = trinomial 0 d (2 * d) 1 c 1 := by
    simp only [trinomial, pow_zero, mul_one, C_1]
    ring
  rw [h, trinomial_mirror hd (by omega) one_ne_zero one_ne_zero]
  congr 1
  omega

/-- The cofactor of `x^{2d} + c x^d + 1` in `xⁿ + ε xᵐ + ε'` is monic of positive degree. -/
theorem cofactor_of_eq_mul {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) {ε ε' : ℤˣ} {c : ℤ}
    {g : ℤ[X]} (hg : (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) =
      (X ^ (2 * n.gcd m) + C c * X ^ n.gcd m + 1) * g) :
    g.Monic ∧ 0 < g.natDegree := by
  have hd : 0 < n.gcd m := Nat.gcd_pos_of_pos_right _ hm
  have hdm : n.gcd m ≤ m := Nat.gcd_le_right (m := n) hm
  obtain ⟨hqdeg, hqmon⟩ := natDegree_exceptional_factor (n.gcd m) hd c
  have hmon := monic_X_pow_add (n := n) (m := m) hm (by omega) ε ε'
  have hgmon : g.Monic := hqmon.of_mul_monic_left (hg ▸ hmon)
  have hdeg : (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).natDegree = n := by
    rw [X_pow_add_eq_trinomial]
    exact trinomial_natDegree (by omega) (by omega) one_ne_zero
  rw [hg, hqmon.natDegree_mul hgmon, hqdeg] at hdeg
  exact ⟨hgmon, by omega⟩

/-- **Ljunggren's theorem, exceptional case**: let `n > 2m ≥ 2`, `ε, ε' = ±1`, `d = gcd(n, m)`,
`n₁ = n / d` and `m₁ = m / d`. In the exceptional cases the trinomial factors as
`xⁿ + ε xᵐ + ε' = (x^{2d} + ε^{m₁} ε'^{n₁} x^d + 1) g` with `g ∈ ℤ[x]` irreducible over `ℚ`.
Prasolov, Theorem 2.3.5, p. 63. -/
theorem IsLjunggrenExceptional.exists_eq_mul {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {ε ε' : ℤˣ} (h : IsLjunggrenExceptional n m ε ε') :
    ∃ g : ℤ[X], (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) =
        (X ^ (2 * n.gcd m) + C ((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ) *
          X ^ n.gcd m + 1) * g ∧
      Irreducible (g.map (Int.castRingHom ℚ)) := by
  obtain ⟨g, hg⟩ := dvd_of_isLjunggrenExceptional hm h
  refine ⟨g, hg, ?_⟩
  obtain ⟨hgmon, hgdeg⟩ := cofactor_of_eq_mul hm hmn hg
  have hd : 0 < n.gcd m := Nat.gcd_pos_of_pos_right _ hm
  set d := n.gcd m
  set c : ℤ := ((ε ^ (m / d) * ε' ^ (n / d) : ℤˣ) : ℤ)
  have hroot (z : ℂ) : ¬(aeval z g = 0 ∧ aeval z g.mirror = 0) := by
    rintro ⟨hz1, hz2⟩
    have hgz : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]) = 0 := by
      rw [hg, map_mul, hz1, mul_zero]
    have hgz' : aeval z (X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).mirror = 0 := by
      rw [hg, mirror_mul_of_domain, mirror_exceptional_factor d hd c, map_mul, hz2, mul_zero]
    obtain ⟨h1, h2⟩ := aeval_common_root hm hmn ⟨hgz, hgz'⟩
    have hq := (isLjunggrenExceptional_of_common_root hm hmn h1 h2).2
    apply not_sq_dvd_of_common_root hm hmn h1 h2
    have e : (X ^ n + C ((ε : ℤ) : ℂ) * X ^ m + C ((ε' : ℤ) : ℂ) : ℂ[X]) =
        (X ^ (2 * d) + C c * X ^ d + 1 : ℤ[X]).map (algebraMap ℤ ℂ) * g.map (algebraMap ℤ ℂ) := by
      rw [← Polynomial.map_mul, ← hg]
      simp
    rw [e, sq]
    refine mul_dvd_mul (dvd_iff_isRoot.2 ?_) (dvd_iff_isRoot.2 ?_)
    · rw [IsRoot, eval_map_algebraMap]
      simp only [map_add, map_mul, aeval_X_pow, map_one, eq_intCast, map_intCast]
      rw [pow_mul']
      exact hq
    · rw [IsRoot, eval_map_algebraMap, hz1]
  have hirr := irreducible_of_eq_mul_of_mirror_eq
    (isUnitTrinomial_X_pow_add (n := n) (m := m) hm (by omega) ε ε') hg
    (mirror_exceptional_factor d hd c)
    (fun hu ↦ by rw [natDegree_eq_zero_of_isUnit hu] at hgdeg; exact lt_irrefl 0 hgdeg) hroot
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hgmon.isPrimitive).mp hirr

/-- **Ljunggren's classification**: for `n > 2m ≥ 2` and `ε, ε' = ±1`, the trinomial
`xⁿ + ε xᵐ + ε'` is irreducible over `ℚ` if and only if the case is not exceptional in the sense
of `POLY.Polynomial.IsLjunggrenExceptional`. Prasolov, Theorem 2.3.5, p. 63. -/
theorem irreducible_X_pow_add_C_mul_X_pow_add_C_iff {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {ε ε' : ℤˣ} :
    Irreducible ((X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).map (Int.castRingHom ℚ)) ↔
      ¬ IsLjunggrenExceptional n m ε ε' := by
  refine ⟨fun hirr hex ↦ ?_, irreducible_X_pow_add_C_mul_X_pow_add_C hm hmn⟩
  obtain ⟨g, hg, -⟩ := hex.exists_eq_mul hm hmn
  obtain ⟨-, hgdeg⟩ := cofactor_of_eq_mul hm hmn hg
  have hd : 0 < n.gcd m := Nat.gcd_pos_of_pos_right _ hm
  obtain ⟨hqdeg, -⟩ := natDegree_exceptional_factor (n.gcd m) hd
    ((ε ^ (m / n.gcd m) * ε' ^ (n / n.gcd m) : ℤˣ) : ℤ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  rw [hg, Polynomial.map_mul] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_of_injective hinj, hqdeg] at this
    omega
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_of_injective hinj] at this
    omega

end Main

/-- A common complex root of `xⁿ + x + 1` and `x² + x + 1` is a primitive cube root of unity, so
it exists only if `n ≡ 2 (mod 3)`. -/
theorem X_pow_add_X_add_one_aux {n : ℕ} (hn : n % 3 ≠ 2) (z : ℂ) :
    ¬(z ^ n = -z - 1 ∧ z ^ 2 + z + 1 = 0) := by
  rintro ⟨h1, h2⟩
  have h3 : z ^ 3 = 1 := by linear_combination (z - 1) * h2
  have key : z ^ n = 1 ∨ z ^ n = z := by
    rw [← Nat.mod_add_div n 3, pow_add, pow_mul, h3, one_pow, mul_one]
    have : n % 3 < 3 := Nat.mod_lt n zero_lt_three
    interval_cases hn3 : n % 3
    · simp
    · simp
    · omega
  rcases key with key | key
  · have hz : z = -2 := by linear_combination h1 - key
    rw [hz] at h2
    norm_num at h2
  · have hz : 2 * z = -1 := by linear_combination h1 - key
    have : (2 * z) ^ 2 + 2 * (2 * z) + 4 = 0 := by linear_combination 4 * h2
    rw [hz] at this
    norm_num at this

/-- For `n ≥ 2` and `n ≢ 2 (mod 3)`, `xⁿ + x + 1` is irreducible in `ℤ[x]`: it is a unit
trinomial without common root with its reversal `xⁿ + xⁿ⁻¹ + 1`. -/
theorem irreducible_X_pow_add_X_add_one_int {n : ℕ} (hn : 2 ≤ n) (hn3 : n % 3 ≠ 2) :
    Irreducible (X ^ n + X + 1 : ℤ[X]) := by
  have hp : (X ^ n + X + 1 : ℤ[X]) = trinomial 0 1 n 1 1 1 := by
    simp only [trinomial, C_1]
    ring
  rw [hp]
  apply IsUnitTrinomial.irreducible_of_coprime' ⟨0, 1, n, zero_lt_one, hn, 1, 1, 1, rfl⟩
  rintro z ⟨h1, h2⟩
  apply X_pow_add_X_add_one_aux hn3 z
  rw [trinomial_mirror zero_lt_one hn (1 : ℤˣ).ne_zero (1 : ℤˣ).ne_zero] at h2
  simp_rw [trinomial, aeval_add, aeval_mul, aeval_X_pow, aeval_C, Units.val_one, map_one] at h1 h2
  replace h1 : z ^ n = -z - 1 := by linear_combination h1
  replace h2 := mul_eq_zero_of_left h2 z
  have hz : z ^ (n - 1 + 0) * z = z ^ n := by
    rw [add_zero, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hz, h1] at h2
  exact ⟨h1, by linear_combination -h2⟩

/-- For `n ≥ 2` and `n ≢ 2 (mod 3)`, `xⁿ + x + 1` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_add_X_add_one {n : ℕ} (hn : 2 ≤ n) (hn3 : n % 3 ≠ 2) :
    Irreducible (X ^ n + X + 1 : ℚ[X]) := by
  have hm : (X ^ n + X + 1 : ℤ[X]).Monic := by
    have : (X ^ n + X + 1 : ℤ[X]) = trinomial 0 1 n 1 1 1 := by
      simp only [trinomial, C_1]
      ring
    rw [this]
    exact trinomial_monic zero_lt_one hn
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (irreducible_X_pow_add_X_add_one_int hn hn3)
  simpa using h

/-- For `n ≥ 5` with `n ≡ 2 (mod 3)`, `x² + x + 1` divides `xⁿ + x + 1`, which is therefore
reducible over `ℚ`. -/
theorem not_irreducible_X_pow_add_X_add_one {n : ℕ} (hn : 5 ≤ n) (hn3 : n % 3 = 2) :
    ¬ Irreducible (X ^ n + X + 1 : ℚ[X]) := by
  intro h
  have hdvd : (X ^ 2 + X + 1 : ℚ[X]) ∣ X ^ n + X + 1 := by
    have h3 : (X ^ 2 + X + 1 : ℚ[X]) ∣ (X ^ 3) ^ (n / 3) - 1 ^ (n / 3) :=
      (Dvd.intro_left (X - 1) (by ring)).trans (sub_dvd_pow_sub_pow _ _ _)
    have he : (X ^ n + X + 1 : ℚ[X]) =
        X ^ 2 * ((X ^ 3) ^ (n / 3) - 1 ^ (n / 3)) + (X ^ 2 + X + 1) := by
      rw [one_pow, ← pow_mul, mul_sub, ← pow_add, mul_one]
      nth_rw 1 [← Nat.mod_add_div n 3, hn3]
      ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right h3 _) dvd_rfl
  obtain ⟨q, hq⟩ := hdvd
  have hdeg2 : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hdegn : (X ^ n + X + 1 : ℚ[X]).natDegree = n := by
    compute_degree!
    all_goals omega
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    simp [hq] at hdegn
    omega
  rcases h.isUnit_or_isUnit hq with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have := natDegree_eq_zero_of_isUnit hu
    rw [hq, natDegree_mul (by rintro h0; simp [h0] at hdeg2) hq0] at hdegn
    omega

/-- **Selmer's theorem on `xⁿ + x + 1`**: for `n ≥ 1`, the polynomial `xⁿ + x + 1` is
irreducible over `ℚ` if and only if `n = 2` or `n ≢ 2 (mod 3)`. For `n ≡ 2 (mod 3)`, `n ≥ 5`,
it is divisible by `x² + x + 1`. A consequence of Prasolov, Theorem 2.3.5, p. 63. -/
theorem irreducible_X_pow_add_X_add_one_iff {n : ℕ} (hn : n ≠ 0) :
    Irreducible (X ^ n + X + 1 : ℚ[X]) ↔ n = 2 ∨ n % 3 ≠ 2 := by
  constructor
  · intro h
    by_contra! hn'
    exact not_irreducible_X_pow_add_X_add_one (by omega) hn'.2 h
  · rintro (rfl | hn')
    · have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      refine irreducible_of_degree_le_three_of_not_isRoot (by simp [hd]) fun x hx ↦ ?_
      simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx
      nlinarith [sq_nonneg (2 * x + 1)]
    · rcases Nat.lt_or_ge n 2 with hn1 | hn1
      · obtain rfl : n = 1 := by omega
        refine irreducible_of_degree_eq_one ?_
        rw [pow_one, ← two_mul, ← C_ofNat, degree_add_eq_left_of_degree_lt] <;>
          simp
      · exact irreducible_X_pow_add_X_add_one hn1 hn'

end Polynomial

end POLY
