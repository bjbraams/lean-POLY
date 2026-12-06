/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Fermat

/-!
# Constructible numbers and the theorem of Gauss and Wantzel

A complex number is **constructible** (with ruler and compass, from `0` and `1`) if it lies in
the smallest subfield of `ℂ` that is closed under square roots. Equivalently, it lies at the
top of a tower `ℚ = K₀ ⊆ K₁ ⊆ ⋯ ⊆ Kᵣ` with `Kᵢ = Kᵢ₋₁(βᵢ)` and `βᵢ² ∈ Kᵢ₋₁`. The regular
`n`-gon is constructible exactly when the primitive `n`-th root of unity `e^{2πi/n}` is.

**Gauss–Wantzel**: for `n ≥ 1` (in particular for `n ≥ 3`), `e^{2πi/n}` is constructible if
and only if `φ(n)` is a power of `2`, if and only if `n = 2ᵏ p₁ ⋯ pᵣ` with `k ≥ 0` and distinct
Fermat primes `pᵢ = 2^{2^m} + 1`. The number-theoretic equivalence holds for every `n`.

## Main definitions

* `POLY.Complex.constructibleField`: the smallest subfield of `ℂ` closed under square roots.
* `POLY.Complex.IsConstructible z`: `z` lies in `constructibleField`.

## Main results

* `POLY.Complex.isConstructible_iff_exists_tower`: constructible numbers are the elements of
  towers of quadratic extensions of `ℚ`.
* `POLY.Complex.isConstructible_exp_iff_totient`: Gauss–Wantzel, first equivalence.
* `POLY.Nat.totient_eq_two_pow_iff`: `φ(n)` is a power of `2` iff `n` is a power of `2` times a
  product of distinct Fermat primes.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), Theorem 20.13, p. 234.
* J.-P. Escofier, *Galois Theory*, Springer GTM 204 (2001), §5.5, p. 83, and §5.7, p. 85.
-/

public section

open Complex IntermediateField

namespace POLY

namespace Complex

/-- The field of **constructible numbers**: the smallest subfield of `ℂ` that contains the
square roots of all its elements. -/
noncomputable def constructibleField : Subfield ℂ :=
  sInf {K : Subfield ℂ | ∀ z : ℂ, z ^ 2 ∈ K → z ∈ K}

/-- The defining formula of the field of constructible numbers. -/
theorem constructibleField_def :
    constructibleField = sInf {K : Subfield ℂ | ∀ z : ℂ, z ^ 2 ∈ K → z ∈ K} := by
  rw [constructibleField]

/-- A complex number is **constructible** if it lies in the smallest subfield of `ℂ` closed
under square roots. -/
def IsConstructible (z : ℂ) : Prop :=
  z ∈ constructibleField

/-- The defining property of constructible numbers. -/
theorem isConstructible_iff {z : ℂ} : IsConstructible z ↔ z ∈ constructibleField :=
  Iff.rfl

/-- A square root of a constructible number is constructible. -/
theorem IsConstructible.of_sq {z : ℂ} (hz : IsConstructible (z ^ 2)) : IsConstructible z := by
  rw [isConstructible_iff, constructibleField_def, Subfield.mem_sInf] at hz ⊢
  exact fun K hK ↦ hK z (hz K hK)

/-- The field of constructible numbers is contained in every subfield of `ℂ` closed under
square roots. -/
theorem constructibleField_le {K : Subfield ℂ} (hK : ∀ z : ℂ, z ^ 2 ∈ K → z ∈ K) :
    constructibleField ≤ K :=
  sInf_le hK

/-- **Constructible numbers and quadratic towers.** A complex number is constructible exactly
when it lies in `ℚ(β₀, …, β_{r-1})` for some `β₀, …, β_{r-1} ∈ ℂ` with
`βᵢ² ∈ ℚ(β₀, …, βᵢ₋₁)` (Escofier, §5.5, p. 83, and §5.7, p. 85). -/
theorem isConstructible_iff_exists_tower {z : ℂ} :
    IsConstructible z ↔ ∃ (r : ℕ) (β : Fin r → ℂ),
      (∀ i, β i ^ 2 ∈ adjoin ℚ (β '' {j | j < i})) ∧ z ∈ adjoin ℚ (Set.range β) := by
  sorry

/-- **The theorem of Gauss and Wantzel.** For `n ≥ 1`, the primitive `n`-th root of unity
`e^{2πi/n}` is constructible, that is, the regular `n`-gon (for `n ≥ 3`) can be constructed
with ruler and compass, exactly when `φ(n)` is a power of `2` (Stewart, Theorem 20.13,
p. 234). For `n = 0` the left side holds and the right side fails. -/
theorem isConstructible_exp_iff_totient {n : ℕ} (hn : n ≠ 0) :
    IsConstructible (exp (2 * Real.pi * I / n)) ↔ ∃ k : ℕ, n.totient = 2 ^ k := by
  sorry

end Complex

namespace Nat

/-- **Euler's function and Fermat primes.** `φ(n)` is a power of `2` exactly when
`n = 2ᵏ p₁ ⋯ pᵣ` for some `k ≥ 0` and distinct primes `pᵢ` of the form `2^{2^m} + 1`
(Stewart, Theorem 20.13, p. 234). -/
theorem totient_eq_two_pow_iff (n : ℕ) :
    (∃ k : ℕ, n.totient = 2 ^ k) ↔
      ∃ (k : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, p = _root_.Nat.fermatNumber m) ∧
        n = 2 ^ k * ∏ p ∈ s, p := by
  sorry

end Nat

end POLY
