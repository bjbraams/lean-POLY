/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Computable

/-!
# Tables of coefficients of cyclotomic polynomials

Kernel evaluations of TauCeti's verified coefficient list `TauCeti.cyclotomicCoeffs`
(`TauCeti.ofCoeffList_reverse_cyclotomicCoeffs`): the coefficients of `Φ₁₀₅`, and the fact that
all coefficients of `Φₙ` lie in `{-1, 0, 1}` for `n < 105`. These evaluations are slow; they are
kept apart from `POLY.Cyclotomic.Coefficients`, which uses them.

## Main results

* `POLY.Polynomial.coeff_cyclotomic_eq_getD`: the coefficients of `Φₙ` read off the list.
* `POLY.Polynomial.cyclotomicCoeffs_105`: the coefficient list of `Φ₁₀₅`.
* `POLY.Polynomial.forall_mem_cyclotomicCoeffs_of_lt_105`: for `n < 105` the list has entries in
  `{-1, 0, 1}`.

## References

* S. Lang, *Algebra*, p. 281 (the coefficients of `Φ₁₀₅`).
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- The coefficients of `Φₙ` read off TauCeti's computed coefficient list
`TauCeti.cyclotomicCoeffs n`, which lists them from the leading one down. -/
theorem coeff_cyclotomic_eq_getD (n i : ℕ) :
    (cyclotomic n ℤ).coeff i = (TauCeti.cyclotomicCoeffs n).reverse.getD i 0 := by
  rw [← TauCeti.ofCoeffList_reverse_cyclotomicCoeffs, coeff_ofCoeffList]

set_option maxRecDepth 100000 in
/-- The coefficients of `Φ₁₀₅`, from `x⁴⁸` down to `x⁰`, computed in the kernel. -/
theorem cyclotomicCoeffs_105 : TauCeti.cyclotomicCoeffs 105 =
    [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0,
      -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- For `n < 105` every entry of TauCeti's coefficient list of `Φₙ` is `-1`, `0` or `1`; this is
checked by evaluation in the kernel. -/
theorem forall_mem_cyclotomicCoeffs_of_lt_105 :
    ∀ n < 105, ∀ x ∈ TauCeti.cyclotomicCoeffs n, x = -1 ∨ x = 0 ∨ x = 1 := by
  decide +kernel

end Polynomial

end POLY
