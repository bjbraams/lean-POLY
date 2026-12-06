/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.GaloisGroups.Label

import TauCeti.FieldTheory.GaloisGroups.Cubic

/-!
# Cardano's formula

Let `f = x³ + px + q` be a depressed cubic over a field `K` containing a primitive cube root of
unity `ω` (so `char K ≠ 3`). **Cardano's formula**: if `u, v ∈ K` satisfy `u³ + v³ = -q` and
`uv = -p/3`, then the roots of `f` are `u + v`, `ωu + ω²v` and `ω²u + ωv`; that is,
`f = (x - (u + v))(x - (ωu + ω²v))(x - (ω²u + ωv))`.

The Galois group of an irreducible cubic is decided by its discriminant
(TauCeti's `TauCeti.hasGaloisLabel_three_zero_iff` and `TauCeti.hasGaloisLabel_three_one_iff`).
This file adds the two classical examples over `ℚ`: `x³ - 3x + 1`, of discriminant `81`, has
Galois group `A₃` (label `3T1`), and `x³ - x + 1`, of discriminant `-23`, has Galois group `S₃`
(label `3T2`). Labels are TauCeti's `TauCeti.HasGaloisLabel`, with 0-based indices; the proofs
follow TauCeti's treatment of `x³ - 3x - 1` and `x³ - 2` in
`TauCeti.FieldTheory.GaloisGroups.Cubic`.

## Main results

* `POLY.Polynomial.cardano`: Cardano's formula.
* `POLY.Polynomial.discr_X_pow_three_sub_three_mul_X_add_one`,
  `POLY.Polynomial.discr_X_pow_three_sub_X_add_one`: the discriminants `81` and `-23`.
* `POLY.Polynomial.hasGaloisLabel_X_pow_three_sub_three_mul_X_add_one`: `Gal(x³ - 3x + 1) = A₃`.
* `POLY.Polynomial.hasGaloisLabel_X_pow_three_sub_X_add_one`: `Gal(x³ - x + 1) = S₃`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), §1.4, pp. 25–26, formula (1.8).
* J.-P. Escofier, *Galois Theory*, Springer GTM 204 (2001), §10.7, pp. 184–186.
* S. Lang, *Algebra*, revised 3rd ed., Springer GTM 211 (2002), Chapter VI, §2, Example 2,
  p. 270.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

/-- **Cardano's formula.** Let `ω` be a primitive cube root of unity in a field `K`, and let
`u, v ∈ K` satisfy `u³ + v³ = -q` and `uv = -p/3`. Then
`x³ + px + q = (x - (u + v))(x - (ωu + ω²v))(x - (ω²u + ωv))`
(Stewart, §1.4, pp. 25–26, formula (1.8)). The existence of `ω` forces `char K ≠ 3`. -/
theorem cardano {K : Type*} [Field K] {ω p q u v : K} (hω : IsPrimitiveRoot ω 3)
    (huv₃ : u ^ 3 + v ^ 3 = -q) (huv : u * v = -p / 3) :
    X ^ 3 + C p * X + C q =
      (X - C (u + v)) * (X - C (ω * u + ω ^ 2 * v)) * (X - C (ω ^ 2 * u + ω * v)) := by
  have hω3 : ω ^ 2 + ω + 1 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    linear_combination this
  have h3 : (3 : K) ≠ 0 := by
    have := hω.neZero'
    exact_mod_cast this.out
  have hp : p = -3 * (u * v) := by rw [huv]; field_simp
  have hq : q = -(u ^ 3 + v ^ 3) := by linear_combination huv₃
  subst hp hq
  have hs : (C ω) ^ 2 + C ω + 1 = 0 := by simpa using congrArg C hω3
  simp only [map_neg, map_mul, map_add, map_pow, map_ofNat]
  linear_combination (-(-(-X + C u + C v) * (-X * C u - X * C v + C u ^ 2 * C ω - C u ^ 2 +
    C u * C v * C ω ^ 2 - C u * C v * C ω + C u * C v + C v ^ 2 * C ω - C v ^ 2))) * hs

/-- The discriminant of `x³ - 3x + 1` is `81 = 9²`. -/
theorem discr_X_pow_three_sub_three_mul_X_add_one : (X ^ 3 - 3 * X + 1 : ℚ[X]).discr = 81 := by
  rw [discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num

/-- The discriminant of `x³ - x + 1` is `-23`. -/
theorem discr_X_pow_three_sub_X_add_one : (X ^ 3 - X + 1 : ℚ[X]).discr = -23 := by
  rw [discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  norm_num

/-- `x³ - 3x + 1` is irreducible over `ℚ`: it has no root modulo `2`, so no rational root. -/
theorem irreducible_X_pow_three_sub_three_mul_X_add_one :
    Irreducible (X ^ 3 - 3 * X + 1 : ℚ[X]) := by
  have := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := (X ^ 3 - 3 * X + 1 : ℤ[X]))
    (by monicity!) (by compute_degree!) fun m hm => by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_one, eval_ofNat] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa using this

/-- `x³ - x + 1` is irreducible over `ℚ`: it has no root modulo `2`, hence no rational root. -/
theorem irreducible_X_pow_three_sub_X_add_one : Irreducible (X ^ 3 - X + 1 : ℚ[X]) := by
  have := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := (X ^ 3 - X + 1 : ℤ[X]))
    (by monicity!) (by compute_degree!) fun m hm => by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_add, eval_sub, eval_pow, eval_X, eval_one] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa using this

/-- **`x³ - 3x + 1` has Galois group `A₃` over `ℚ`** (label `3T1`): it is irreducible and its
discriminant `81` is a square (Lang, Chapter VI, §2, Example 2, p. 270). -/
theorem hasGaloisLabel_X_pow_three_sub_three_mul_X_add_one :
    TauCeti.HasGaloisLabel (X ^ 3 - 3 * X + 1 : ℚ[X])
      (⟨0, by simp⟩ : TauCeti.TransitiveGroupIndex 3) :=
  (TauCeti.hasGaloisLabel_three_zero_iff (by simp)).mpr
    ⟨irreducible_X_pow_three_sub_three_mul_X_add_one.separable,
      irreducible_X_pow_three_sub_three_mul_X_add_one, by compute_degree!,
      discr_X_pow_three_sub_three_mul_X_add_one ▸ ⟨9, by norm_num⟩⟩

/-- **`x³ - x + 1` has Galois group `S₃` over `ℚ`** (label `3T2`): it is irreducible and its
discriminant `-23` is not a square (Lang, Chapter VI, §2, Example 2, p. 270). -/
theorem hasGaloisLabel_X_pow_three_sub_X_add_one :
    TauCeti.HasGaloisLabel (X ^ 3 - X + 1 : ℚ[X])
      (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 3) :=
  (TauCeti.hasGaloisLabel_three_one_iff (by simp)).mpr
    ⟨irreducible_X_pow_three_sub_X_add_one, by compute_degree!, by
      rw [discr_X_pow_three_sub_X_add_one]
      rintro ⟨r, hr⟩
      nlinarith [mul_self_nonneg r]⟩

end Polynomial

end POLY
