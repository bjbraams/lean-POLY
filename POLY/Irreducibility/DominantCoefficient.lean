/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Irreducibility criteria with a dominant coefficient

Let `f = xⁿ + a_{n-1} xⁿ⁻¹ + ⋯ + a₀ ∈ ℤ[x]` be monic with `n ≥ 1` and `a₀ ≠ 0`. This file
states three classical criteria (synopsis item 5.5) in which one coefficient dominates the others
and `f` is irreducible over `ℚ`:

* Perron: `|a_{n-1}| > 1 + |a_{n-2}| + ⋯ + |a₀|`, or `≥` together with `f(1) f(-1) ≠ 0`;
* Osada: `a₀ = ±p` with `p` prime and `p > 1 + |a_{n-1}| + ⋯ + |a₁|`;
* Brauer: `xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` with integers `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1`.

Irreducibility over `ℚ` is expressed as irreducibility of the image of `f` in `ℚ[X]`; since the
polynomials are monic, it is equivalent to irreducibility in `ℤ[X]` by Gauss's lemma. The
hypothesis `a₀ ≠ 0` cannot be dropped in Perron's criterion: `x² + 2x = x (x + 2)`.

The proofs rest on locating the complex roots: under Perron's hypothesis exactly one root has
absolute value at least `1` (Rouché's theorem, or an estimate on the unit circle), after which
TauCeti's `Polynomial.Monic.irreducible_of_card_outer_roots_eq_one` applies; Osada's criterion
bounds the roots of the factors; Brauer's criterion applies Perron's root count to `(x - 1) f`.

## Main results

* `POLY.Polynomial.irreducible_of_perron`: Perron's criterion, strict inequality.
* `POLY.Polynomial.irreducible_of_perron_of_eval_ne_zero`: Perron's criterion, the case of
  equality when `f(1) f(-1) ≠ 0`.
* `POLY.Polynomial.irreducible_of_osada`: Osada's criterion.
* `POLY.Polynomial.irreducible_of_brauer`: Brauer's criterion.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), §2.2.2: Theorem 2.2.5 (Perron), p. 56,
  Theorem 2.2.6 (Brauer), p. 57, and Theorem 2.2.7 (Osada), p. 58.
-/

public section

open Polynomial Finset

namespace POLY

namespace Polynomial

/-- **Perron's criterion**: let `f ∈ ℤ[x]` be monic of degree `n ≥ 1` with nonzero constant
term. If `|a_{n-1}| > 1 + |a_{n-2}| + ⋯ + |a₀|`, then `f` is irreducible over `ℚ`.
Prasolov, Theorem 2.2.5, p. 56. -/
theorem irreducible_of_perron {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree)
    (h0 : f.coeff 0 ≠ 0)
    (h : 1 + ∑ i ∈ range (f.natDegree - 1), |f.coeff i| < |f.coeff (f.natDegree - 1)|) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  sorry

/-- **Perron's criterion, case of equality**: let `f ∈ ℤ[x]` be monic of degree `n ≥ 1` with
nonzero constant term. If `|a_{n-1}| ≥ 1 + |a_{n-2}| + ⋯ + |a₀|` and `f(1) f(-1) ≠ 0`, then `f`
is irreducible over `ℚ`. Without the condition on `f(±1)` this fails: `x² + 2x + 1 = (x + 1)²`.
Prasolov, Theorem 2.2.5, p. 56. -/
theorem irreducible_of_perron_of_eval_ne_zero {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree)
    (h0 : f.coeff 0 ≠ 0)
    (h : 1 + ∑ i ∈ range (f.natDegree - 1), |f.coeff i| ≤ |f.coeff (f.natDegree - 1)|)
    (h1 : f.eval 1 * f.eval (-1) ≠ 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  sorry

/-- **Osada's criterion**: let `f ∈ ℤ[x]` be monic of degree `n ≥ 1` whose constant term is
`±p` for a prime `p`. If `p > 1 + |a_{n-1}| + ⋯ + |a₁|`, then `f` is irreducible over `ℚ`.
Prasolov, Theorem 2.2.7, p. 58. -/
theorem irreducible_of_osada {f : ℤ[X]} (hf : f.Monic) (hn : 0 < f.natDegree) {p : ℕ}
    (hp : p.Prime) (h0 : f.coeff 0 = p ∨ f.coeff 0 = -p)
    (h : 1 + ∑ i ∈ Ioo 0 f.natDegree, |f.coeff i| < p) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  sorry

/-- **Brauer's criterion**: if `n ≥ 1` and `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1` are integers, then
`xⁿ - c₁xⁿ⁻¹ - c₂xⁿ⁻² - ⋯ - cₙ` is irreducible over `ℚ`. The source assumes `n ≥ 2`; for
`n = 1` the polynomial has degree one. Prasolov, Theorem 2.2.6, p. 57. -/
theorem irreducible_of_brauer {n : ℕ} (hn : 0 < n) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 n)) (hcn : 1 ≤ c n) :
    Irreducible ((X ^ n - ∑ i ∈ Icc 1 n, C (c i) * X ^ (n - i) : ℤ[X]).map
      (Int.castRingHom ℚ)) := by
  sorry

end Polynomial

end POLY
