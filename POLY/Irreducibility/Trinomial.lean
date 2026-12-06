/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs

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
trinomial and its reversal, which are roots of unity of order dividing `6d`, and applies
Mathlib's `Polynomial.IsUnitTrinomial.irreducible_of_coprime` to the cofactor.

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

/-- **Ljunggren's theorem, irreducible case**: let `n > 2m ≥ 2` and `ε, ε' = ±1`. Outside the
exceptional cases of `POLY.Polynomial.IsLjunggrenExceptional`, the trinomial
`xⁿ + ε xᵐ + ε'` is irreducible over `ℚ`. Prasolov, Theorem 2.3.5, p. 63. -/
theorem irreducible_X_pow_add_C_mul_X_pow_add_C {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {ε ε' : ℤˣ} (h : ¬ IsLjunggrenExceptional n m ε ε') :
    Irreducible ((X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).map (Int.castRingHom ℚ)) := by
  sorry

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
  sorry

/-- **Ljunggren's classification**: for `n > 2m ≥ 2` and `ε, ε' = ±1`, the trinomial
`xⁿ + ε xᵐ + ε'` is irreducible over `ℚ` if and only if the case is not exceptional in the sense
of `POLY.Polynomial.IsLjunggrenExceptional`. Prasolov, Theorem 2.3.5, p. 63. -/
theorem irreducible_X_pow_add_C_mul_X_pow_add_C_iff {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {ε ε' : ℤˣ} :
    Irreducible ((X ^ n + C (ε : ℤ) * X ^ m + C (ε' : ℤ) : ℤ[X]).map (Int.castRingHom ℚ)) ↔
      ¬ IsLjunggrenExceptional n m ε ε' := by
  sorry

/-- **Selmer's theorem on `xⁿ + x + 1`**: for `n ≥ 1`, the polynomial `xⁿ + x + 1` is
irreducible over `ℚ` if and only if `n = 2` or `n ≢ 2 (mod 3)`. For `n ≡ 2 (mod 3)`, `n ≥ 5`,
it is divisible by `x² + x + 1`. A consequence of Prasolov, Theorem 2.3.5, p. 63. -/
theorem irreducible_X_pow_add_X_add_one_iff {n : ℕ} (hn : n ≠ 0) :
    Irreducible (X ^ n + X + 1 : ℚ[X]) ↔ n = 2 ∨ n % 3 ≠ 2 := by
  sorry

end Polynomial

end POLY
