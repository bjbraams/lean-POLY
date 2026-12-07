/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Fermat
public import POLY.Galois.Tower

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import POLY.Galois.QuadraticTower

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
* `POLY.Complex.finrank_adjoin_exp`: `[ℚ(e^{2πi/n}) : ℚ] = φ(n)`.
* `POLY.Complex.isConstructible_exp_iff_totient`: Gauss–Wantzel, first equivalence.
* `POLY.Nat.totient_eq_two_pow_iff`: `φ(n)` is a power of `2` iff `n` is a power of `2` times a
  product of distinct Fermat primes.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), Theorem 20.13, p. 234.
* J.-P. Escofier, *Galois Theory*, Springer GTM 204 (2001), §5.5, p. 83, and §5.7, p. 85.
-/

public section

open Complex IntermediateField Module Polynomial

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

/-- The subfield of elements of `ℚ`-towers of quadratic extensions in `ℂ`. -/
private noncomputable def towerSubfield : Subfield ℂ where
  carrier := {z | ∃ K : IntermediateField ℚ ℂ, IsRootTower (· = 2) K ∧ z ∈ K}
  mul_mem' := by
    rintro _ _ ⟨K₁, h₁, hx⟩ ⟨K₂, h₂, hy⟩
    obtain ⟨K, hK, hK₁, hK₂⟩ := h₁.exists_le_le h₂
    exact ⟨K, hK, mul_mem (hK₁ hx) (hK₂ hy)⟩
  one_mem' := ⟨⊥, isRootTower_bot _, one_mem _⟩
  add_mem' := by
    rintro _ _ ⟨K₁, h₁, hx⟩ ⟨K₂, h₂, hy⟩
    obtain ⟨K, hK, hK₁, hK₂⟩ := h₁.exists_le_le h₂
    exact ⟨K, hK, add_mem (hK₁ hx) (hK₂ hy)⟩
  zero_mem' := ⟨⊥, isRootTower_bot _, zero_mem _⟩
  neg_mem' := by
    rintro _ ⟨K, hK, hx⟩
    exact ⟨K, hK, neg_mem hx⟩
  inv_mem' := by
    rintro _ ⟨K, hK, hx⟩
    exact ⟨K, hK, inv_mem hx⟩

/-- Quadratic towers in the form of `POLY.IsRootTower` with exponent `2`. -/
theorem exists_tower_iff_exists_isRootTower {z : ℂ} : (∃ (r : ℕ) (β : Fin r → ℂ),
      (∀ i, β i ^ 2 ∈ adjoin ℚ (β '' {j | j < i})) ∧ z ∈ adjoin ℚ (Set.range β)) ↔
    ∃ K : IntermediateField ℚ ℂ, IsRootTower (· = 2) K ∧ z ∈ K := by
  constructor
  · rintro ⟨r, β, hβ, hz⟩
    exact ⟨_, (isRootTower_iff _).2 ⟨r, β, fun _ ↦ 2, fun i ↦ ⟨rfl, hβ i⟩, rfl⟩, hz⟩
  · rintro ⟨K, hK, hz⟩
    obtain ⟨r, β, m, hβ, rfl⟩ := (isRootTower_iff _).1 hK
    exact ⟨r, β, fun i ↦ (hβ i).1 ▸ (hβ i).2, hz⟩

/-- **Constructible numbers and quadratic towers.** A complex number is constructible exactly
when it lies in `ℚ(β₀, …, β_{r-1})` for some `β₀, …, β_{r-1} ∈ ℂ` with
`βᵢ² ∈ ℚ(β₀, …, βᵢ₋₁)` (Escofier, §5.5, p. 83, and §5.7, p. 85). -/
theorem isConstructible_iff_exists_tower {z : ℂ} :
    IsConstructible z ↔ ∃ (r : ℕ) (β : Fin r → ℂ),
      (∀ i, β i ^ 2 ∈ adjoin ℚ (β '' {j | j < i})) ∧ z ∈ adjoin ℚ (Set.range β) := by
  rw [exists_tower_iff_exists_isRootTower]
  constructor
  · intro hz
    refine constructibleField_le (K := towerSubfield) (fun w hw ↦ ?_) hz
    obtain ⟨K, hK, hw⟩ := hw
    obtain ⟨K', hK', -, hw'⟩ := hK.exists_le_of_pow_mem rfl hw
    exact ⟨K', hK', hw'⟩
  · rintro ⟨K, hK, hz⟩
    let S : IntermediateField ℚ ℂ := constructibleField.toIntermediateField fun q ↦
      SubfieldClass.ratCast_mem _ q
    have : K ≤ S := hK.le_of_forall_pow_mem fun x n hn hx ↦ by
      subst hn
      exact IsConstructible.of_sq hx
    exact this hz

/-- `[ℚ(e^{2πi/n}) : ℚ] = φ(n)`, since the minimal polynomial is the cyclotomic polynomial. -/
theorem finrank_adjoin_exp {n : ℕ} (hn : n ≠ 0) :
    finrank ℚ ℚ⟮exp (2 * Real.pi * I / n)⟯ = n.totient := by
  have hζ := Complex.isPrimitiveRoot_exp n hn
  rw [adjoin.finrank (hζ.isIntegral (Nat.pos_of_ne_zero hn)).tower_top,
    ← cyclotomic_eq_minpoly_rat hζ (Nat.pos_of_ne_zero hn), natDegree_cyclotomic]

/-- **The theorem of Gauss and Wantzel.** For `n ≥ 1`, the primitive `n`-th root of unity
`e^{2πi/n}` is constructible, that is, the regular `n`-gon (for `n ≥ 3`) can be constructed
with ruler and compass, exactly when `φ(n)` is a power of `2` (Stewart, Theorem 20.13,
p. 234). For `n = 0` the left side holds and the right side fails. A constructible number lies
in a quadratic tower, of `2`-power degree, which contains `ℚ(e^{2πi/n})` of degree `φ(n)`;
conversely `ℚ(e^{2πi/n})/ℚ` is Galois of degree `φ(n)`, hence a tower of quadratic
extensions when `φ(n)` is a power of `2` (`POLY.eq_top_of_finrank_eq_two_pow`). -/
theorem isConstructible_exp_iff_totient {n : ℕ} (hn : n ≠ 0) :
    IsConstructible (exp (2 * Real.pi * I / n)) ↔ ∃ k : ℕ, n.totient = 2 ^ k := by
  set ζ := exp (2 * Real.pi * I / n)
  constructor
  · intro h
    obtain ⟨K, hK, hζK⟩ := exists_tower_iff_exists_isRootTower.1
      (isConstructible_iff_exists_tower.1 h)
    obtain ⟨hfin, k, hk⟩ := hK.finiteDimensional_and_exists_finrank_eq_two_pow
    have hdvd : finrank ℚ ℚ⟮ζ⟯ ∣ finrank ℚ K :=
      finrank_dvd_of_le_right (adjoin_simple_le_iff.2 hζK)
    rw [finrank_adjoin_exp hn, hk] at hdvd
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    exact ⟨m, hm⟩
  · rintro ⟨k, hk⟩
    have hζ := Complex.isPrimitiveRoot_exp n hn
    have : NeZero n := ⟨hn⟩
    have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    have := IsCyclotomicExtension.isGalois {n} ℚ ℚ⟮ζ⟯
    have := IsCyclotomicExtension.finiteDimensional {n} ℚ ℚ⟮ζ⟯
    let S : IntermediateField ℚ ℚ⟮ζ⟯ :=
      (constructibleField.toIntermediateField fun q ↦ SubfieldClass.ratCast_mem _ q).comap
        ℚ⟮ζ⟯.val
    have hS := eq_top_of_finrank_eq_two_pow (S := S) (by rw [finrank_adjoin_exp hn, hk])
      two_ne_zero fun z hz ↦ ?_
    · have : (⟨ζ, mem_adjoin_simple_self ℚ ζ⟩ : ℚ⟮ζ⟯) ∈ S := hS ▸ mem_top
      exact this
    · have hz' : ((z ^ 2 : ℚ⟮ζ⟯) : ℂ) ∈ constructibleField := hz
      rw [IntermediateField.coe_pow] at hz'
      exact IsConstructible.of_sq hz'


end Complex

namespace Nat

/-- A product of powers of two is a power of two. -/
theorem exists_prod_eq_two_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, ∃ j, f i = 2 ^ j) : ∃ j, ∏ i ∈ s, f i = 2 ^ j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨j₁, h₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨j₂, h₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨j₁ + j₂, by rw [Finset.prod_insert ha, h₁, h₂, pow_add]⟩

/-- Euler's function of a product of distinct primes `p` is the product of the `p - 1`. -/
theorem totient_prod_of_prime (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (hs' p hp)).2
        (fun h ↦ ha (h ▸ hp))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime (hs a (Finset.mem_insert_self a s)), ih hs']

/-- An odd prime `p` such that `p - 1` is a power of `2` is a Fermat number `2^{2^m} + 1`. -/
theorem exists_eq_fermatNumber {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : p - 1 = 2 ^ j) :
    ∃ m, p = _root_.Nat.fermatNumber m := by
  have hp1 : p = 2 ^ j + 1 := by have := hp.two_le; omega
  have hj0 : j ≠ 0 := by rintro rfl; simp at hp1; exact hp2 hp1
  obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime one_lt_two hj0 (hp1 ▸ hp)
  exact ⟨m, hp1⟩

/-- **Euler's function and Fermat primes.** `φ(n)` is a power of `2` exactly when
`n = 2ᵏ p₁ ⋯ pᵣ` for some `k ≥ 0` and distinct primes `pᵢ` of the form `2^{2^m} + 1`
(Stewart, Theorem 20.13, p. 234). -/
theorem totient_eq_two_pow_iff (n : ℕ) :
    (∃ k : ℕ, n.totient = 2 ^ k) ↔
      ∃ (k : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, p = _root_.Nat.fermatNumber m) ∧
        n = 2 ^ k * ∏ p ∈ s, p := by
  constructor
  · rintro ⟨k, hk⟩
    have hn : n ≠ 0 := by rintro rfl; simp at hk; exact (pow_ne_zero k two_ne_zero) hk.symm
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
    have hdvd : ∀ d, d ∣ m → ∃ j, d.totient = 2 ^ j := fun d hd ↦
      (Nat.dvd_prime_pow Nat.prime_two).1
        (hk ▸ Nat.totient_dvd_of_dvd (hd.trans (dvd_mul_left m (2 ^ a))))
      |>.imp fun _ h ↦ h.2
    have hodd : ∀ p, p.Prime → p ∣ m → p ≠ 2 := by
      rintro p - hpm rfl
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hpm)
    have hsq : Squarefree m := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      obtain ⟨j, hj⟩ := hdvd (p * p) hpp
      rw [← sq, Nat.totient_prime_pow hp two_pos, show 2 - 1 = 1 from rfl, pow_one] at hj
      have : p ∣ 2 ^ j := hj ▸ dvd_mul_right p (p - 1)
      exact hodd p hp ((dvd_mul_right p p).trans hpp) (Nat.prime_dvd_prime_iff_eq hp
        Nat.prime_two |>.1 (hp.dvd_of_dvd_pow this))
    refine ⟨a, m.primeFactors, fun p hp ↦ ?_, by rw [Nat.prod_primeFactors_of_squarefree hsq]⟩
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨j, hj⟩ := hdvd p hpm
    rw [Nat.totient_prime hp'] at hj
    exact ⟨hp', exists_eq_fermatNumber hp' (hodd p hp' hpm) hj⟩
  · rintro ⟨k, s, hs, rfl⟩
    have hodd : ∀ p ∈ s, Odd p := fun p hp ↦ by
      obtain ⟨-, m, rfl⟩ := hs p hp
      exact Nat.odd_fermatNumber m
    have hcop : (2 ^ k).Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_two_left.2 (hodd p hp)))
    rw [Nat.totient_mul hcop, totient_prod_of_prime s fun p hp ↦ (hs p hp).1]
    obtain ⟨j₂, h₂⟩ := exists_prod_eq_two_pow s (· - 1) fun p hp ↦ by
      obtain ⟨-, m, rfl⟩ := hs p hp
      exact ⟨2 ^ m, by simp [Nat.fermatNumber]⟩
    rw [h₂]
    rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨j₂, by simp⟩
    · exact ⟨k - 1 + j₂, by rw [Nat.totient_prime_pow Nat.prime_two hk, pow_add]; simp⟩

end Nat

end POLY
