/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# Smyth's theorem on non-reciprocal polynomials

Let `θ₀ = 1.32471795…` be the real root of `X³ - X - 1` (the smallest Pisot number). Smyth's
theorem (synopsis item 16.7) says that `M(f) ≥ θ₀` for every irreducible non-reciprocal
`f ∈ ℤ[X]` with `f(0) f(1) ≠ 0`, and more generally for every `f ∈ ℤ[X]` with `f(0) ≠ 0` and
`f* ≠ ± f`, where `f*(X) = X^(deg f) f(1/X)` is the reciprocal polynomial (Mathlib's
`Polynomial.reverse`, which agrees with `f*` when `f(0) ≠ 0`). The bound is attained by
`X³ - X - 1`.

The constant `θ₀` enters the statements through its defining equation `θ³ = θ + 1`, which has
exactly one real solution. The Mahler measure is Mathlib's `Polynomial.mahlerMeasure` of the
image in `ℂ[X]`.

## Main results

* `POLY.Polynomial.smyth`: Smyth's theorem for irreducible non-reciprocal polynomials.
* `POLY.Polynomial.smyth_of_reverse_ne`: the general form.
* `POLY.Polynomial.mahlerMeasure_X_pow_three_sub_X_sub_one`: `M(X³ - X - 1) = θ₀`.

## References

* P. Borwein, *Computational Excursions in Analysis and Number Theory*, p. 17.
* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Theorem 2.1, p. 14.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Corollary 5, p. 407, with the
  notation `J` on p. 10 and Definition 28, p. 391.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- **Smyth's theorem.** Let `θ₀` be the real root of `X³ - X - 1`. If `f ∈ ℤ[X]` is
irreducible, not reciprocal (`f* ≠ f`), and `f(0) f(1) ≠ 0`, then `M(f) ≥ θ₀`.
(Borwein, p. 17; Brunault–Zudilin, Theorem 2.1, p. 14.) -/
theorem smyth {θ : ℝ} (hθ : θ ^ 3 = θ + 1) {f : ℤ[X]} (hirr : Irreducible f)
    (hrec : f.reverse ≠ f) (h01 : f.eval 0 * f.eval 1 ≠ 0) :
    θ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  sorry

/-- **Smyth's theorem, general form.** Let `θ₀` be the real root of `X³ - X - 1`. If
`f ∈ ℤ[X]` has `f(0) ≠ 0` and `f* ≠ ± f`, then `M(f) ≥ θ₀`. (Schinzel, Corollary 5, p. 407.) -/
theorem smyth_of_reverse_ne {θ : ℝ} (hθ : θ ^ 3 = θ + 1) {f : ℤ[X]} (h0 : f.coeff 0 ≠ 0)
    (hrec : f.reverse ≠ f) (hrec' : f.reverse ≠ -f) :
    θ ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  sorry

/-- The bound of Smyth's theorem is attained: `M(X³ - X - 1) = θ₀`, the real root of
`X³ - X - 1`. (Borwein, p. 17.) -/
theorem mahlerMeasure_X_pow_three_sub_X_sub_one {θ : ℝ} (hθ : θ ^ 3 = θ + 1) :
    ((X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure = θ := by
  sorry

end Polynomial

end POLY
