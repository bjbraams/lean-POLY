/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.FieldTheory.GaloisGroups.Label

/-!
# Ferrari's reduction of the quartic

Let `f = x⁴ + bx² + cx + d` be a reduced quartic over a commutative ring, with roots
`α₁, …, α₄`, so that `f = ∏ᵢ (x - αᵢ)`. **Ferrari's reduction**: for a fixed root `αᵢ`, the
three sums `βⱼ = αᵢ + αⱼ`, `j ≠ i`, satisfy

* the squares `βⱼ²` are the roots of the cubic `x³ + 2bx² + (b² - 4d)x - c²`;
* `∏ⱼ βⱼ = -c`;
* `∑ⱼ βⱼ = 2αᵢ`, so `αᵢ = (β₁ + β₂ + β₃)/2` when `2` is invertible.

Thus the roots of a quartic are obtained from those of a cubic by extracting square roots. The
cubic is the resolvent cubic `R = ∏ (x - θⱼ)` of the quartic shifted by `x ↦ x + b`, since
`βⱼ² = θⱼ - b` for the sums `θⱼ` of products of pairs of roots. The classification of quartic
Galois groups by the resolvent cubic is TauCeti's (`TauCeti.hasGaloisLabel_four_one_iff` and its
companions); this file adds the example `x⁴ - 10x² + 1` over `ℚ`, the minimal polynomial of
`√2 + √3`, with Galois group `V₄` (label `4T2`, 0-based index `1`).

## Main results

* `POLY.Polynomial.ferrari_prod_X_sub_C_sq`: the squares `βⱼ²` are the roots of
  `x³ + 2bx² + (b² - 4d)x - c²`.
* `POLY.Polynomial.ferrari_prod`: `∏ⱼ βⱼ = -c`.
* `POLY.Polynomial.ferrari_sum`: `∑ⱼ βⱼ = 2αᵢ`.
* `POLY.Polynomial.ferrari_root_eq`: `αᵢ = (∑ⱼ βⱼ)/2`.
* `POLY.Polynomial.hasGaloisLabel_X_pow_four_sub_ten_mul_X_sq_add_one`: `Gal(x⁴ - 10x² + 1) = V₄`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), §1.4, pp. 28–29, and §18.5,
  pp. 214–217.
* J.-P. Escofier, *Galois Theory*, Springer GTM 204 (2001), §10.8, pp. 186–187.
* S. Roman, *Field Theory*, 2nd ed., Springer GTM 158 (2006), Theorem 7.5.4, p. 190.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R] {b c d : R} {α : Fin 4 → R}

/-- **Ferrari's resolvent.** If `x⁴ + bx² + cx + d = ∏ᵢ (x - αᵢ)`, then for each root `αᵢ` the
squares of the three sums `αᵢ + αⱼ`, `j ≠ i`, are the roots of `x³ + 2bx² + (b² - 4d)x - c²`
(Stewart, §1.4, pp. 28–29; Escofier, §10.8, pp. 186–187). -/
theorem ferrari_prod_X_sub_C_sq
    (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) (i : Fin 4) :
    ∏ j ∈ Finset.univ.erase i, (X - C ((α i + α j) ^ 2)) =
      X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * d) * X - C (c ^ 2) := by
  sorry

/-- In Ferrari's reduction, the product of the three sums `αᵢ + αⱼ`, `j ≠ i`, is `-c`
(Stewart, §1.4, pp. 28–29). -/
theorem ferrari_prod (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) :
    ∏ j ∈ Finset.univ.erase i, (α i + α j) = -c := by
  sorry

/-- In Ferrari's reduction, the sum of the three sums `αᵢ + αⱼ`, `j ≠ i`, is `2αᵢ`, because the
roots of a reduced quartic add up to `0`. -/
theorem ferrari_sum (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) :
    ∑ j ∈ Finset.univ.erase i, (α i + α j) = 2 * α i := by
  sorry

end CommRing

/-- **Ferrari's formula for the roots.** Over a field of characteristic different from `2`, if
`x⁴ + bx² + cx + d = ∏ᵢ (x - αᵢ)`, then each root is `αᵢ = (β₁ + β₂ + β₃)/2` with
`βⱼ = αᵢ + αⱼ`, `j ≠ i`; the `βⱼ` are square roots of the roots of the cubic of
`POLY.Polynomial.ferrari_prod_X_sub_C_sq` with product `-c` (Stewart, §1.4, pp. 28–29). -/
theorem ferrari_root_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {b c d : K} {α : Fin 4 → K}
    (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) (i : Fin 4) :
    α i = (∑ j ∈ Finset.univ.erase i, (α i + α j)) / 2 := by
  rw [ferrari_sum hf i, mul_div_cancel_left₀ _ h2]

/-- **`x⁴ - 10x² + 1` has Galois group `V₄` over `ℚ`** (label `4T2`): it is irreducible, and its
resolvent cubic splits over `ℚ` (Roman, Theorem 7.5.4, p. 190). Its roots are `±√2 ± √3`. -/
theorem hasGaloisLabel_X_pow_four_sub_ten_mul_X_sq_add_one :
    TauCeti.HasGaloisLabel (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X])
      (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 4) := by
  sorry

end Polynomial

end POLY
