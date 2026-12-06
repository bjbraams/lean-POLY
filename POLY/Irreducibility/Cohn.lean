/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Cohn's irreducibility criterion

Let `b ≥ 2` and let `p ≥ b` be a prime with base-`b` expansion `p = ∑ aᵢ bⁱ`. Then the
**digit polynomial** `∑ aᵢ xⁱ` is irreducible in `ℤ[x]` (synopsis item 5.7). For `b = 10` this
is Cohn's theorem; the general base is due to Brillhart, Filaseta and Odlyzko. The proof bounds
the complex roots of the digit polynomial away from `b`, so that a factorization `f = gh` would
give a factorization `p = g(b) h(b)` into integers of absolute value greater than one.

The digit polynomial is Mathlib's `Nat.ofDigits` evaluated at the variable `X`, applied to the
little-endian digit list `Nat.digits b n`. The hypothesis `p ≥ b` ensures that the polynomial
has positive degree; the leading digit is nonzero.

## Main definitions

* `POLY.Polynomial.digitPolynomial b n`: the polynomial `∑ aᵢ xⁱ ∈ ℤ[x]` whose coefficients are
  the base-`b` digits `aᵢ` of `n`.

## Main results

* `POLY.Polynomial.eval_digitPolynomial`: the digit polynomial takes the value `n` at `b`
  (proved).
* `POLY.Polynomial.irreducible_digitPolynomial`: the theorem of Cohn and
  Brillhart–Filaseta–Odlyzko.

## References

* G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, Springer (1976), Part VIII,
  Problem 128, p. 133, deduced from Problem 127 (the case `b = 10`).
* P. Borwein, *Computational Excursions in Analysis and Number Theory*, Springer (2002),
  Chapter 8, Exercise E4, p. 63 (the case `b = 2`, citing Brillhart, Filaseta and Odlyzko for
  the general base).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The **digit polynomial** of `n` in base `b`: the polynomial `∑ aᵢ xⁱ ∈ ℤ[x]` whose
coefficient of `xⁱ` is the `i`-th base-`b` digit `aᵢ` of `n` (counted from the units digit),
so that `n = ∑ aᵢ bⁱ`. It is zero for `n = 0`. -/
noncomputable def digitPolynomial (b n : ℕ) : ℤ[X] :=
  Nat.ofDigits X (Nat.digits b n)

/-- The digit polynomial of `n` in base `b` is `Nat.ofDigits X (Nat.digits b n)`. -/
theorem digitPolynomial_def (b n : ℕ) :
    digitPolynomial b n = Nat.ofDigits X (Nat.digits b n) :=
  (rfl)

/-- The digit polynomial of `0` is zero. -/
@[simp]
theorem digitPolynomial_zero (b : ℕ) : digitPolynomial b 0 = 0 := by
  simp [digitPolynomial, Nat.ofDigits]

/-- Evaluating `Nat.ofDigits X L` at an integer `b` gives `Nat.ofDigits b L`. -/
theorem eval_ofDigits_X (b : ℤ) (L : List ℕ) :
    (Nat.ofDigits (X : ℤ[X]) L).eval b = Nat.ofDigits b L := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih => simp [Nat.ofDigits, ih]

/-- The digit polynomial of `n` in base `b` takes the value `n` at `b`. -/
@[simp]
theorem eval_digitPolynomial (b n : ℕ) : (digitPolynomial b n).eval (b : ℤ) = n := by
  rw [digitPolynomial, eval_ofDigits_X, ← Nat.coe_ofDigits, Nat.ofDigits_digits]

/-- **Cohn's criterion** (Brillhart–Filaseta–Odlyzko for a general base): if `b ≥ 2` and
`p ≥ b` is a prime, then the polynomial `∑ aᵢ xⁱ` formed from the base-`b` digits of
`p = ∑ aᵢ bⁱ` is irreducible in `ℤ[x]`. Pólya–Szegő, Part VIII, Problem 128, p. 133 (`b = 10`);
Borwein, Chapter 8, Exercise E4, p. 63. -/
theorem irreducible_digitPolynomial {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hbp : b ≤ p) :
    Irreducible (digitPolynomial b p) := by
  sorry

end Polynomial

end POLY
