/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Quintics `x⁵ - ax + b` with Galois group `S₅`

Let `a, b` be natural numbers with `b < a`, and `p` a prime with `p ∣ a`, `p ∣ b` and
`p² ∤ b`. Then `x⁵ - ax + b` is irreducible over `ℚ` by Eisenstein's criterion, has at most three
real roots by Rolle's theorem and at least two by the intermediate value theorem, hence exactly
two nonreal roots; an irreducible polynomial of prime degree with exactly two nonreal roots has
Galois group the full symmetric group (Mathlib's
`Polynomial.Gal.galActionHom_bijective_of_prime_degree'`). The argument is adapted from Thomas
Browning's proof for `x⁵ - 4x + 2` in Mathlib's `Archive/Wiedijk100Theorems/AbelRuffini.lean`;
"Galois group `S₅`" is TauCeti's `Polynomial.HasFullSymmetricGaloisGroup`.

## Main results

* `POLY.Polynomial.irreducible_X_pow_five_sub_C_mul_X_add_C`: Eisenstein's criterion.
* `POLY.Polynomial.card_rootSet_real_X_pow_five_sub_C_mul_X_add_C_le`: at most three real roots.
* `POLY.Polynomial.two_le_card_rootSet_real_X_pow_five_sub_C_mul_X_add_C`: at least two.
* `POLY.Polynomial.hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C`: Galois group `S₅`.

## References

* S. Lang, *Algebra*, revised 3rd ed., Springer GTM 211 (2002), Chapter VI, §2, Example 6,
  p. 273.
* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), Theorem 15.10, p. 177.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

attribute [local instance] Gal.splits_ℚ_ℂ

variable {a b : ℕ}

/-- The polynomial `x⁵ - ax + b` has degree `5`. -/
theorem natDegree_X_pow_five_sub_C_mul_X_add_C {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) : (X ^ 5 - C a * X + C b).natDegree = 5 := by
  compute_degree!

/-- The polynomial `x⁵ - ax + b` is monic. -/
theorem monic_X_pow_five_sub_C_mul_X_add_C {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) : (X ^ 5 - C a * X + C b).Monic := by
  monicity!

/-- **Eisenstein's criterion for `x⁵ - ax + b`.** If a prime `p` divides `a` and `b` and `p²`
does not divide `b`, then `x⁵ - ax + b` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_five_sub_C_mul_X_add_C {p : ℕ} (hp : p.Prime) (hpa : p ∣ a)
    (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) :
    Irreducible (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) := by
  have hmap : (X ^ 5 - C (a : ℤ) * X + C (b : ℤ)).map (Int.castRingHom ℚ) =
      X ^ 5 - C (a : ℚ) * X + C (b : ℚ) := by simp
  rw [← hmap, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_X_pow_five_sub_C_mul_X_add_C _ _).isPrimitive]
  apply irreducible_of_eisenstein_criterion
  · rwa [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero),
      Int.prime_iff_natAbs_prime]
  · rw [(monic_X_pow_five_sub_C_mul_X_add_C _ _).leadingCoeff, Ideal.mem_span_singleton]
    exact mod_cast mt Nat.dvd_one.mp hp.ne_one
  · intro n hn
    rw [Ideal.mem_span_singleton]
    rw [degree_eq_natDegree (monic_X_pow_five_sub_C_mul_X_add_C _ _).ne_zero,
      natDegree_X_pow_five_sub_C_mul_X_add_C] at hn
    norm_cast at hn
    interval_cases n <;>
    simp [coeff_X_pow, coeff_X, Int.natCast_dvd_natCast.mpr, hpa, hpb]
  · rw [degree_eq_natDegree (monic_X_pow_five_sub_C_mul_X_add_C _ _).ne_zero,
      natDegree_X_pow_five_sub_C_mul_X_add_C]
    decide
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_zero, coeff_C_zero]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa using mt Int.natCast_dvd_natCast.mp hp2b
  · exact (monic_X_pow_five_sub_C_mul_X_add_C _ _).isPrimitive

attribute [local simp] map_ofNat in
/-- `x⁵ - ax + b` has at most three real roots: its second derivative `20x³` has one. -/
theorem card_rootSet_real_X_pow_five_sub_C_mul_X_add_C_le :
    Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℝ) ≤ 3 := by
  rw [← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices ((C (20 : ℚ) * X ^ 3).rootSet ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

/-- For `b < a`, `x⁵ - ax + b` has two distinct real roots, by the intermediate value theorem. -/
theorem exists_two_real_roots_X_pow_five_sub_C_mul_X_add_C (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) = 0 ∧
      aeval y (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (X ^ 5 - C (a : ℚ) * X + C (b : ℚ))
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s =>
    (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

/-- For `b < a`, `x⁵ - ax + b` has at least two real roots. -/
theorem two_le_card_rootSet_real_X_pow_five_sub_C_mul_X_add_C (hab : b < a) :
    2 ≤ Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℝ) := by
  have q_ne_zero : X ^ 5 - C (a : ℚ) * X + C (b : ℚ) ≠ 0 :=
    (monic_X_pow_five_sub_C_mul_X_add_C _ _).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_two_real_roots_X_pow_five_sub_C_mul_X_add_C hab
  have key : (({x, y} : Finset ℝ) : Set ℝ) ⊆ (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℝ := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact (mem_rootSet_of_ne q_ne_zero).2 hx
    · exact (mem_rootSet_of_ne q_ne_zero).2 hy
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

/-- **`x⁵ - ax + b` has Galois group `S₅`** over `ℚ` when `b < a` and a prime `p` satisfies
`p ∣ a`, `p ∣ b` and `p² ∤ b`: it is irreducible of prime degree with exactly two nonreal roots
(Lang, Chapter VI, §2, Example 6, p. 273; Stewart, Theorem 15.10, p. 177). -/
theorem hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C {p : ℕ} (hp : p.Prime)
    (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) (hab : b < a) :
    (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).HasFullSymmetricGaloisGroup := by
  have hirr := irreducible_X_pow_five_sub_C_mul_X_add_C hp hpa hpb hp2b
  have hC : Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℂ) = 5 :=
    (card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _)).trans
      (natDegree_X_pow_five_sub_C_mul_X_add_C _ _)
  rw [hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ]
  refine ⟨hirr.separable, (Gal.galActionHom_bijective_of_prime_degree' hirr ?_ ?_ ?_).2⟩
  · rw [natDegree_X_pow_five_sub_C_mul_X_add_C]
    decide
  · rw [hC]
    have := card_rootSet_real_X_pow_five_sub_C_mul_X_add_C_le (a := a) (b := b)
    omega
  · rw [hC]
    have := two_le_card_rootSet_real_X_pow_five_sub_C_mul_X_add_C hab
    omega

end Polynomial

end POLY
