/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Discriminants and resultants of cyclotomic polynomials

For the integer cyclotomic polynomials `Φₙ = Polynomial.cyclotomic n ℤ` this file proves the
discriminant formula and the resultant of two cyclotomic polynomials (synopsis item 8.5).

The conventions are Mathlib's: `Polynomial.discr f` is the discriminant normalized so that for
monic `f` with roots `α₁, …, αₙ` it equals `∏_{i<j} (αᵢ - αⱼ)²`, and
`Polynomial.resultant f g` is the Sylvester determinant, which for monic `f` equals
`∏ᵢ g(αᵢ)` over the roots of `f`. These are the conventions of Prasolov.

## Main results

* `POLY.Polynomial.discr_cyclotomic_mul_prod_primeFactors`:
  `Disc(Φₙ) · ∏_{p ∣ n} p ^ (φ(n)/(p-1)) = (-1) ^ (φ(n)/2) · n ^ φ(n)`.
* `POLY.Polynomial.discr_cyclotomic`: the same as a quotient, in the form of Mathlib's field
  discriminant `IsCyclotomicExtension.Rat.discr`.
* `POLY.Polynomial.resultant_cyclotomic_mul_prime_pow`: `Res(Φₙ, Φ_{n pᵏ}) = p ^ φ(n)` for a
  prime `p` and `k ≥ 1`.
* `POLY.Polynomial.resultant_cyclotomic_eq_one`: `Res(Φₙ, Φₘ) = 1` for `n < m` when `m / n` is
  not a prime power.

The discriminant formula is reduced to Mathlib's computation of the discriminant of the
cyclotomic field, `IsCyclotomicExtension.Rat.discr`: the ring of integers of `ℚ(ζₙ)` has the
integral power basis `1, ζₙ, …` (`IsPrimitiveRoot.integralPowerBasis`), and TauCeti's
`Algebra.discr_powerBasis_eq_minpoly_discr` identifies the discriminant of a power basis with the
polynomial discriminant of the minimal polynomial `Φₙ` of its generator
(`POLY.Polynomial.discr_cyclotomic_eq_numberField_discr`).

The resultants follow Prasolov. `Res(Φₙ, g)` is the norm of `g(ζₙ)` from `ℚ(ζₙ)`
(`POLY.Polynomial.algebraMap_resultant_cyclotomic_eq_norm`). For `g = x^m - 1` the element
`ζₙ^m - 1` comes from `ℚ(ζ_{n₁})`, `n₁ = n / gcd(n, m)`, so by transitivity of the norm and
Mathlib's `IsPrimitiveRoot.sub_one_norm_eq_eval_cyclotomic` its norm is a power of `Φ_{n₁}(1)`,
which is `p` if `n₁` is a power of the prime `p` and `1` otherwise. As `Res(Φₙ, Φₘ)` divides
`Res(Φₙ, x^m - 1)` and, up to sign, `Res(Φₘ, x^n - 1)`, it is `±1` in the cases of
`POLY.Polynomial.resultant_cyclotomic_eq_one`; for `m = n p^k` the product of the `Res(Φₙ, Φ_d)`
over the divisors `d` of `m` not dividing `m / p` is `Res(Φₙ, (x^m - 1)/(x^{m/p} - 1)) = p^{φ(n)}`,
and all factors but `Res(Φₙ, Φₘ)` are `±1`. The sign is fixed by
`POLY.Polynomial.resultant_cyclotomic_cyclotomic_nonneg`: the primitive roots of unity of order
`n ≥ 3` come in complex-conjugate pairs.

## References

* V. V. Prasolov, *Polynomials*, §3.3.5, p. 94 (discriminant), and §3.3.6, pp. 95–96
  (resultants).
-/

public section

open Polynomial NumberField

open scoped nonZeroDivisors

namespace POLY

namespace Polynomial

/-- The discriminant of `Φₙ` over `ℤ` is the absolute discriminant of any `n`-th cyclotomic
field `K` over `ℚ`, `n ≥ 1`. -/
theorem discr_cyclotomic_eq_numberField_discr {n : ℕ} [NeZero n] {K : Type*} [Field K]
    [CharZero K] [IsCyclotomicExtension {n} ℚ K] :
    haveI : NumberField K := IsCyclotomicExtension.numberField {n} ℚ K
    (cyclotomic n ℤ).discr = NumberField.discr K := by
  have : NumberField K := IsCyclotomicExtension.numberField {n} ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  let pB₁ := hζ.integralPowerBasis
  apply (algebraMap ℤ ℚ).injective_int
  rw [← NumberField.discr_eq_discr _ pB₁.basis, ← Algebra.discr_localizationLocalization ℤ ℤ⁰ K]
  have h1 : (algebraMap ℤ ℚ) (cyclotomic n ℤ).discr =
      Algebra.discr ℚ (IsPrimitiveRoot.powerBasis ℚ hζ).basis := by
    rw [Algebra.discr_powerBasis_eq_minpoly_discr, IsPrimitiveRoot.powerBasis_gen,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (NeZero.pos _)),
      ← map_cyclotomic_int n ℚ, Polynomial.Monic.discr_map (cyclotomic.monic n ℤ)]
    rfl
  rw [h1]
  have : pB₁.dim = (IsPrimitiveRoot.powerBasis ℚ hζ).dim := by
    rw [← PowerBasis.finrank, ← PowerBasis.finrank]
    exact RingOfIntegers.rank _
  rw [← Algebra.discr_reindex _ _ (finCongr this)]
  congr 1
  ext i
  simp_rw [Function.comp_apply, Module.Basis.localizationLocalization_apply,
    PowerBasis.coe_basis, pB₁, IsPrimitiveRoot.integralPowerBasis_gen]
  rw [map_pow, IsPrimitiveRoot.powerBasis_gen]
  rfl

/-- The product `∏_{p ∣ n} p ^ (φ(n)/(p-1))` divides `n ^ φ(n)`. -/
theorem prod_primeFactors_pow_dvd (n : ℕ) :
    ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) ∣ n ^ n.totient := by
  calc ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))
      ∣ ∏ p ∈ n.primeFactors, p ^ n.totient :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p (Nat.div_le_self _ _)
    _ = (∏ p ∈ n.primeFactors, p) ^ n.totient := Finset.prod_pow _ _ _
    _ ∣ n ^ n.totient := pow_dvd_pow_of_dvd (Nat.prod_primeFactors_dvd n) _

/-- **Discriminant of the cyclotomic polynomial**: for every `n`,
`Disc(Φₙ) = (-1) ^ (φ(n)/2) · n ^ φ(n) / ∏_{p ∣ n} p ^ (φ(n)/(p-1))`, the division being exact.
See Prasolov, *Polynomials*, §3.3.5, p. 94. -/
theorem discr_cyclotomic (n : ℕ) :
    (cyclotomic n ℤ).discr = (-1) ^ (n.totient / 2) *
      ((n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cyclotomic_zero, ← C_1, discr_C]
    simp
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  have : @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ DivisionRing.toRatAlgebra := by
    convert CyclotomicField.isCyclotomicExtension n ℚ
    exact Subsingleton.elim _ _
  rw [discr_cyclotomic_eq_numberField_discr (K := CyclotomicField n ℚ),
    IsCyclotomicExtension.Rat.discr n]
  push_cast
  rfl

/-- **Discriminant of the cyclotomic polynomial**, in multiplicative form: for every `n`,
`Disc(Φₙ) · ∏_{p ∣ n} p ^ (φ(n)/(p-1)) = (-1) ^ (φ(n)/2) · n ^ φ(n)`, the product over the
prime divisors of `n`. The source states the formula for `n ≥ 3`; it also holds for `n = 1, 2`
(both sides equal `1` and `2`) and for the degenerate value `Φ₀ = 1`.
See Prasolov, *Polynomials*, §3.3.5, p. 94. -/
theorem discr_cyclotomic_mul_prod_primeFactors (n : ℕ) :
    (cyclotomic n ℤ).discr * ∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.totient / (p - 1)) =
      (-1) ^ (n.totient / 2) * (n : ℤ) ^ n.totient := by
  rw [discr_cyclotomic, mul_assoc]
  congr 1
  exact_mod_cast Nat.div_mul_cancel (prod_primeFactors_pow_dvd n)

/-- Over an algebraically closed field `E` of characteristic zero, `Res(Φₙ, g)` is the product of
the values of `g` at the primitive `n`-th roots of unity, `n ≥ 1`. -/
theorem algebraMap_resultant_cyclotomic {E : Type*} [Field E] [IsAlgClosed E] [CharZero E]
    {n : ℕ} (hn : 0 < n) (g : ℤ[X]) :
    ((resultant (cyclotomic n ℤ) g : ℤ) : E) = ∏ ζ ∈ primitiveRoots n E, aeval ζ g := by
  have : NeZero (n : E) := ⟨by exact_mod_cast hn.ne'⟩
  have hinj : Function.Injective (algebraMap ℤ E) := (algebraMap ℤ E).injective_int
  rw [← eq_intCast (algebraMap ℤ E), ← resultant_map_map,
    ← natDegree_map_eq_of_injective hinj (cyclotomic n ℤ),
    ← natDegree_map_eq_of_injective hinj g, map_cyclotomic,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _), (cyclotomic.monic n E).leadingCoeff,
    one_pow, one_mul, cyclotomic.roots_eq_primitiveRoots_val, Finset.prod_map_val]
  simp [aeval_def, eval₂_eq_eval_map]

/-- `Res(Φₙ, g) = N_{L/ℚ}(g(ζ))` for a primitive `n`-th root of unity `ζ` generating the
cyclotomic field `L`. -/
theorem algebraMap_resultant_cyclotomic_eq_norm {n : ℕ} (hn : 0 < n) {L : Type*} [Field L]
    [CharZero L] [Algebra ℚ L] [IsCyclotomicExtension {n} ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (g : ℤ[X]) :
    ((resultant (cyclotomic n ℤ) g : ℤ) : ℚ) = Algebra.norm ℚ (aeval ζ g) := by
  let E := AlgebraicClosure L
  have : NeZero n := ⟨hn.ne'⟩
  have := IsCyclotomicExtension.finiteDimensional {n} ℚ L
  apply (algebraMap ℚ E).injective
  rw [map_intCast, algebraMap_resultant_cyclotomic hn,
    Algebra.norm_eq_prod_embeddings]
  rw [← Finset.prod_coe_sort]
  refine (Fintype.prod_equiv (hζ.embeddingsEquivPrimitiveRoots E
    (cyclotomic.irreducible_rat hn)) (fun σ ↦ σ (aeval ζ g)) (fun η ↦ aeval (η : E) g)
    fun σ ↦ ?_).symm
  rw [IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe]
  exact (aeval_algHom_apply (σ.restrictScalars ℤ) ζ g).symm

/-- The computation behind `POLY.Polynomial.natAbs_resultant_cyclotomic_X_pow_sub_one`, inside a
given `n`-th cyclotomic field: `ζ^m` is a primitive `n₁`-th root of unity, `n₁ = n / gcd(n, m)`,
and the norm of `ζ^m - 1` is a power of the norm `Φ_{n₁}(1)` of `ζ^m - 1` from `ℚ(ζ^m)`. -/
theorem natAbs_resultant_cyclotomic_X_pow_sub_one_aux {n m : ℕ} (hn : 0 < n) {L : Type*}
    [Field L] [CharZero L] [Algebra ℚ L] [IsCyclotomicExtension {n} ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (h : 1 < n / n.gcd m) :
    ∃ e, (resultant (cyclotomic n ℤ) (X ^ m - 1)).natAbs =
      ((cyclotomic (n / n.gcd m) ℤ).eval 1).natAbs ^ e := by
  set g := n.gcd m
  set n₁ := n / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hn₁ : n = g * n₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
  have hη : IsPrimitiveRoot (ζ ^ m) n₁ := by
    have h1 := hζ.pow hn hn₁
    have h2 := h1.pow_of_coprime (m / g) (Nat.coprime_div_gcd_div_gcd hg).symm
    rwa [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)] at h2
  have key := algebraMap_resultant_cyclotomic_eq_norm hn hζ (X ^ m - 1)
  simp only [map_sub, map_pow, aeval_X, map_one] at key
  rcases (show n₁ = 2 ∨ 2 < n₁ by lia) with h2 | h2
  · rw [h2] at hη
    rw [hη.eq_neg_one_of_two_right, show (-1 : L) - 1 = algebraMap ℚ L (-2) by simp; ring,
      Algebra.norm_algebraMap] at key
    refine ⟨Module.finrank ℚ L, ?_⟩
    have : resultant (cyclotomic n ℤ) (X ^ m - 1) = (-2) ^ Module.finrank ℚ L := by
      exact_mod_cast key
    rw [this, h2, cyclotomic_two, eval_add, eval_X, eval_one]
    simp [Int.natAbs_pow]
  · have : NeZero n₁ := ⟨by lia⟩
    let F := IntermediateField.adjoin ℚ {ζ ^ m}
    have hF : IsCyclotomicExtension {n₁} ℚ F := by
      convert hη.intermediateField_adjoin_isCyclotomicExtension ℚ
      exact Subsingleton.elim _ _
    have hη' : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ (ζ ^ m)) n₁ :=
      IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
    have hnorm := hη'.sub_one_norm_eq_eval_cyclotomic h2 (cyclotomic.irreducible_rat (by lia))
    have hx : ζ ^ m - 1 =
        algebraMap F L (IntermediateField.AdjoinSimple.gen ℚ (ζ ^ m) - 1) := by
      rw [map_sub, map_one, IntermediateField.algebraMap_apply,
        IntermediateField.AdjoinSimple.coe_gen]
    rw [hx, ← Algebra.norm_norm (S := F),
      Algebra.norm_algebraMap, map_pow, hnorm] at key
    refine ⟨Module.finrank F L, ?_⟩
    have : resultant (cyclotomic n ℤ) (X ^ m - 1) =
        (eval 1 (cyclotomic n₁ ℤ)) ^ Module.finrank F L := by
      exact_mod_cast key
    rw [this, Int.natAbs_pow]

/-- **The resultant of `Φₙ` and `x^m - 1`**: if `n₁ = n / gcd(n, m) > 1`, then
`|Res(Φₙ, x^m - 1)|` is a power of `|Φ_{n₁}(1)|`. See Prasolov, *Polynomials*, §3.3.6, p. 95. -/
theorem natAbs_resultant_cyclotomic_X_pow_sub_one {n m : ℕ} (hn : 0 < n)
    (h : 1 < n / n.gcd m) :
    ∃ e, (resultant (cyclotomic n ℤ) (X ^ m - 1)).natAbs =
      ((cyclotomic (n / n.gcd m) ℤ).eval 1).natAbs ^ e := by
  have : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ DivisionRing.toRatAlgebra := by
    convert CyclotomicField.isCyclotomicExtension n ℚ
    exact Subsingleton.elim _ _
  exact natAbs_resultant_cyclotomic_X_pow_sub_one_aux hn
    (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)) h

/-- For `r > 1`, `|Φ_r(1)|` divides `r` (it is `p` if `r` is a power of the prime `p`, and `1`
otherwise). -/
theorem natAbs_eval_one_cyclotomic_dvd {r : ℕ} (hr : 1 < r) :
    ((cyclotomic r ℤ).eval 1).natAbs ∣ r := by
  by_cases h : ∃ p k, p.Prime ∧ r = p ^ (k + 1)
  · obtain ⟨p, k, hp, rfl⟩ := h
    have := Fact.mk hp
    rw [eval_one_cyclotomic_prime_pow, Int.natAbs_natCast]
    exact dvd_pow_self p k.succ_ne_zero
  · push Not at h
    rw [eval_one_cyclotomic_not_prime_pow]
    · simp
    · intro p hp k hk
      rcases k with _ | k
      · simp at hk; lia
      · exact h p k hp hk.symm

/-- `Res(Φₙ, Φₘ)` divides `Res(Φₙ, x^m - 1)`, since `Φₘ` divides `x^m - 1`. -/
theorem resultant_cyclotomic_dvd_resultant_X_pow_sub_one (n : ℕ) {m : ℕ} (hm : 0 < m) :
    resultant (cyclotomic n ℤ) (cyclotomic m ℤ) ∣ resultant (cyclotomic n ℤ) (X ^ m - 1) := by
  obtain ⟨h, hh⟩ := cyclotomic.dvd_X_pow_sub_one m ℤ
  have hmon : (X ^ m - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hm.ne'
  have hh0 : h.Monic := (cyclotomic.monic m ℤ).of_mul_monic_left (hh ▸ hmon)
  rw [hh, resultant, natDegree_mul (cyclotomic.monic m ℤ).ne_zero hh0.ne_zero]
  rw [← resultant, resultant_mul_right _ _ _ _ le_rfl]
  exact dvd_mul_right _ _

/-- `Res(Φₙ, Φₘ)` is a unit if and only if `Res(Φₘ, Φₙ)` is. -/
theorem isUnit_resultant_cyclotomic_comm {n m : ℕ} :
    IsUnit (resultant (cyclotomic n ℤ) (cyclotomic m ℤ)) ↔
      IsUnit (resultant (cyclotomic m ℤ) (cyclotomic n ℤ)) := by
  rw [resultant_comm, IsUnit.mul_iff]
  simp [(Int.isUnit_iff.mpr (neg_one_pow_eq_or ℤ _))]

/-- If `n ∤ m`, then `n / gcd(n, m) > 1`. -/
private lemma one_lt_div_gcd {n m : ℕ} (hn : 0 < n) (hnm : ¬ n ∣ m) : 1 < n / n.gcd m := by
  by_contra h
  have h0 : 0 < n / n.gcd m := Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)
  have := Nat.eq_of_dvd_of_div_eq_one (Nat.gcd_dvd_left n m) (by lia)
  exact hnm (this ▸ Nat.gcd_dvd_right n m)

/-- If neither of `n, m ≥ 1` divides the other, `Res(Φₙ, Φₘ) = ±1`: it divides powers of
`|Φ_{n₁}(1)|` and of `|Φ_{m₁}(1)|`, which are coprime divisors of the coprime numbers
`n₁ = n / gcd(n, m)` and `m₁ = m / gcd(n, m)`. -/
theorem isUnit_resultant_cyclotomic_of_not_dvd {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : ¬ n ∣ m) (hmn : ¬ m ∣ n) : IsUnit (resultant (cyclotomic n ℤ) (cyclotomic m ℤ)) := by
  have hg : 0 < n.gcd m := Nat.gcd_pos_of_pos_left _ hn
  have h1 := one_lt_div_gcd hn hnm
  have h2 := one_lt_div_gcd hm hmn
  obtain ⟨a, ha⟩ := natAbs_resultant_cyclotomic_X_pow_sub_one hn h1
  obtain ⟨b, hb⟩ := natAbs_resultant_cyclotomic_X_pow_sub_one hm h2
  have hd1 := Int.natAbs_dvd_natAbs.mpr (resultant_cyclotomic_dvd_resultant_X_pow_sub_one n hm)
  have hd2 := Int.natAbs_dvd_natAbs.mpr (resultant_cyclotomic_dvd_resultant_X_pow_sub_one m hn)
  rw [ha] at hd1
  rw [hb, resultant_comm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul] at hd2
  have hcop : Nat.Coprime (((cyclotomic (n / n.gcd m) ℤ).eval 1).natAbs ^ a)
      (((cyclotomic (m / m.gcd n) ℤ).eval 1).natAbs ^ b) := by
    refine Nat.Coprime.pow _ _ (Nat.Coprime.of_dvd (natAbs_eval_one_cyclotomic_dvd h1)
      (natAbs_eval_one_cyclotomic_dvd h2) ?_)
    rw [Nat.gcd_comm m n]
    exact Nat.coprime_div_gcd_div_gcd hg
  rw [Int.isUnit_iff_natAbs_eq]
  exact Nat.eq_one_of_dvd_coprimes hcop hd1 hd2

/-- If `c ≥ 1` is not a prime power, `Res(Φₙ, Φ_{nc}) = ±1`, since `Φ_c(1) = 1`. -/
theorem isUnit_resultant_cyclotomic_mul {n c : ℕ} (hn : 0 < n) (hc0 : 0 < c)
    (hc : ∀ p k : ℕ, p.Prime → c ≠ p ^ k) :
    IsUnit (resultant (cyclotomic n ℤ) (cyclotomic (n * c) ℤ)) := by
  have hc1 : 1 < c := by
    have := hc 2 0 Nat.prime_two
    lia
  have hm : 0 < n * c := Nat.mul_pos hn (by lia)
  have hgcd : (n * c).gcd n = n := Nat.gcd_eq_right (dvd_mul_right n c)
  have h1 : 1 < n * c / (n * c).gcd n := by rwa [hgcd, Nat.mul_div_cancel_left _ hn]
  obtain ⟨a, ha⟩ := natAbs_resultant_cyclotomic_X_pow_sub_one hm h1
  rw [hgcd, Nat.mul_div_cancel_left _ hn, eval_one_cyclotomic_not_prime_pow
    (fun hp k h ↦ hc _ k hp h.symm), Int.natAbs_one, one_pow] at ha
  have hd := Int.natAbs_dvd_natAbs.mpr (resultant_cyclotomic_dvd_resultant_X_pow_sub_one
    (n * c) hn)
  rw [ha, Nat.dvd_one] at hd
  exact isUnit_resultant_cyclotomic_comm.mpr (Int.isUnit_iff_natAbs_eq.mpr hd)

open ComplexConjugate in
/-- For `n ≥ 3` and `g` with integer coefficients, `Res(Φₙ, g) ≥ 0`: the primitive `n`-th roots
of unity come in pairs of complex conjugates, none of them real, so the product of the values of
`g` at them is a product of squared absolute values. -/
theorem resultant_cyclotomic_nonneg {n : ℕ} (hn : 2 < n) (g : ℤ[X]) :
    0 ≤ resultant (cyclotomic n ℤ) g := by
  have h := algebraMap_resultant_cyclotomic (E := ℂ) (n := n) (by lia) g
  set P := primitiveRoots n ℂ
  have hc : ∀ ζ : ℂ, aeval (conj ζ) g = conj (aeval ζ g) := fun ζ ↦ by
    rw [aeval_def, aeval_def, hom_eval₂,
      RingHom.ext_int ((starRingEnd ℂ).comp (algebraMap ℤ ℂ)) (algebraMap ℤ ℂ)]
  have hmem : ∀ ζ ∈ P, ζ.im ≠ 0 := fun ζ hζ him ↦ by
    rw [mem_primitiveRoots (by lia)] at hζ
    have h1 := hζ.norm'_eq_one (by lia)
    have h2 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : ζ.re ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
    have h3 : ζ ^ 2 = 1 := by rw [h2, ← Complex.ofReal_pow, h4, Complex.ofReal_one]
    have := Nat.le_of_dvd two_pos (hζ.dvd_of_pow_eq_one 2 h3)
    lia
  have hP : ∀ ζ ∈ P, conj ζ ∈ P := fun ζ hζ ↦ by
    rw [mem_primitiveRoots (by lia)] at hζ ⊢
    exact hζ.map_of_injective (starRingEnd ℂ).injective
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun ζ ↦ 0 < ζ.im)] at h
  have h2 : ∏ ζ ∈ P.filter (fun ζ ↦ ¬ 0 < ζ.im), aeval ζ g =
      ∏ ζ ∈ P.filter (fun ζ ↦ 0 < ζ.im), conj (aeval ζ g) := by
    refine Finset.prod_nbij' (fun ζ ↦ conj ζ) (fun ζ ↦ conj ζ) ?_ ?_ ?_ ?_ ?_
    · intro ζ hζ
      simp only [Finset.mem_filter] at hζ ⊢
      have := hmem ζ hζ.1
      refine ⟨hP ζ hζ.1, ?_⟩
      rw [Complex.conj_im]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hζ.2) this)
    · intro ζ hζ
      simp only [Finset.mem_filter] at hζ ⊢
      refine ⟨hP ζ hζ.1, ?_⟩
      rw [Complex.conj_im]
      linarith [hζ.2]
    · intro ζ _; simp
    · intro ζ _; simp
    · intro ζ _; rw [hc, Complex.conj_conj]
  rw [h2, ← Finset.prod_mul_distrib] at h
  simp only [Complex.mul_conj] at h
  have h3 : (((resultant (cyclotomic n ℤ) g : ℤ) : ℝ) : ℂ) =
      ((∏ ζ ∈ P.filter (fun ζ ↦ 0 < ζ.im), Complex.normSq (aeval ζ g) : ℝ) : ℂ) := by
    push_cast
    exact h
  have h4 := Complex.ofReal_injective h3
  have h5 : (0 : ℝ) ≤ (resultant (cyclotomic n ℤ) g : ℤ) :=
    h4 ▸ Finset.prod_nonneg fun ζ _ ↦ Complex.normSq_nonneg _
  exact_mod_cast h5

/-- For `1 ≤ n < m`, `Res(Φₙ, Φₘ) ≥ 0`. -/
theorem resultant_cyclotomic_cyclotomic_nonneg {n m : ℕ} (hn : 0 < n) (hnm : n < m) :
    0 ≤ resultant (cyclotomic n ℤ) (cyclotomic m ℤ) := by
  rcases (show n = 1 ∨ n = 2 ∨ 2 < n by lia) with rfl | rfl | h
  · rw [cyclotomic_one, show (X - 1 : ℤ[X]) = X - C 1 by simp,
      natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
    rcases (show m = 2 ∨ 2 < m by lia) with rfl | hm
    · simp [cyclotomic_two]
    · exact (cyclotomic_pos hm _).le
  · rw [cyclotomic_two, show (X + 1 : ℤ[X]) = X + C 1 by simp,
      natDegree_X_add_C, resultant_X_add_C_left _ _ _ le_rfl]
    exact (cyclotomic_pos (by lia) _).le
  · exact resultant_cyclotomic_nonneg h _

/-- `Res(Φₙ, S) = p^{φ(n)}` for `S = ∑_{j < p} x^{n p^k j} = (x^{n p^{k+1}} - 1)/(x^{n p^k} - 1)`,
since `S` takes the value `p` at every `n`-th root of unity. -/
theorem resultant_cyclotomic_geom_sum {n : ℕ} (hn : 0 < n) (p k : ℕ) :
    resultant (cyclotomic n ℤ) (∑ j ∈ Finset.range p, X ^ (n * p ^ k * j)) =
      (p : ℤ) ^ n.totient := by
  have h := algebraMap_resultant_cyclotomic (E := ℂ) hn
    (∑ j ∈ Finset.range p, X ^ (n * p ^ k * j))
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hval : ∀ ζ ∈ primitiveRoots n ℂ,
      aeval ζ (∑ j ∈ Finset.range p, (X : ℤ[X]) ^ (n * p ^ k * j)) = p := by
    intro ζ hζ'
    rw [mem_primitiveRoots hn] at hζ'
    simp [map_sum, pow_mul, hζ'.pow_eq_one]
  rw [Finset.prod_congr rfl hval, Finset.prod_const, hζ.card_primitiveRoots] at h
  exact_mod_cast h

/-- **Resultant of cyclotomic polynomials, prime-power quotient**: if `p` is prime, `k ≥ 1` and
`n ≥ 1`, then `Res(Φₙ, Φ_{n pᵏ}) = p ^ φ(n)`. See Prasolov, *Polynomials*, §3.3.6,
pp. 95–96. -/
theorem resultant_cyclotomic_mul_prime_pow {n p k : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hk : 0 < k) :
    resultant (cyclotomic n ℤ) (cyclotomic (n * p ^ k) ℤ) = (p : ℤ) ^ n.totient := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
  set m := n * p ^ (k + 1)
  set m' := n * p ^ k
  have hm'0 : 0 < m' := Nat.mul_pos hn (pow_pos hp.pos _)
  have hm0 : 0 < m := Nat.mul_pos hn (pow_pos hp.pos _)
  have hm'm : m' ∣ m := ⟨p, by simp only [m, m', pow_succ, mul_assoc]⟩
  have hlt : m' < m := by
    simp only [m, m', pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right hm'0 hp.one_lt
  set D := m.divisors \ m'.divisors
  have hsub : m'.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm0.ne' hm'm
  have hS : ∑ j ∈ Finset.range p, (X : ℤ[X]) ^ (m' * j) = ∏ d ∈ D, cyclotomic d ℤ := by
    have h1 := geom_sum_mul ((X : ℤ[X]) ^ m') p
    rw [← pow_mul, show m' * p = m by simp only [m, m', pow_succ, mul_assoc]] at h1
    rw [← prod_cyclotomic_eq_X_pow_sub_one hm0, ← prod_cyclotomic_eq_X_pow_sub_one hm'0,
      ← Finset.prod_sdiff hsub] at h1
    simp_rw [← pow_mul] at h1
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun d _ ↦ cyclotomic_ne_zero d ℤ) h1
  have hres := resultant_cyclotomic_geom_sum hn p k
  rw [hS, resultant_prod_right _ _ _ _ le_rfl (by simp [(cyclotomic.monic _ ℤ).leadingCoeff])]
    at hres
  have hmD : m ∈ D := Finset.mem_sdiff.mpr ⟨Nat.mem_divisors_self m hm0.ne',
    fun h ↦ absurd (Nat.le_of_dvd hm'0 (Nat.dvd_of_mem_divisors h)) (by lia)⟩
  rw [← Finset.mul_prod_erase D _ hmD] at hres
  have hu : IsUnit (∏ d ∈ D.erase m, resultant (cyclotomic n ℤ) (cyclotomic d ℤ)) := by
    refine IsUnit.prod_iff.mpr fun d hd ↦ ?_
    obtain ⟨hdm, hdD⟩ := Finset.mem_erase.mp hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.mp hdD
    have hdvd := Nat.dvd_of_mem_divisors hd1
    have hndvd : ¬ d ∣ m' := fun h ↦ hd2 (Nat.mem_divisors.mpr ⟨h, hm'0.ne'⟩)
    refine isUnit_resultant_cyclotomic_of_not_dvd hn (Nat.pos_of_dvd_of_pos hdvd hm0) ?_
      fun h ↦ hndvd (h.trans (dvd_mul_right n _))
    rintro ⟨c, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left hn hdvd)
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact hndvd (mul_dvd_mul_left n (pow_dvd_pow p (by lia)))
    · exact hdm (by rw [show j = k + 1 by lia])
  have hnm : n < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right n (pow_pos hp.pos _)) hlt
  have := resultant_cyclotomic_cyclotomic_nonneg hn hnm
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · rwa [h1, mul_one] at hres
  · rw [h1] at hres
    have : 0 < (p : ℤ) ^ n.totient := pow_pos (by exact_mod_cast hp.pos) _
    lia

/-- **Resultant of cyclotomic polynomials, other quotients**: if `1 ≤ n < m` and `m` is not of
the form `n pᵏ` with `p` prime, then `Res(Φₙ, Φₘ) = 1`. (This includes the case `n ∤ m`.)
See Prasolov, *Polynomials*, §3.3.6, pp. 95–96. -/
theorem resultant_cyclotomic_eq_one {n m : ℕ} (hn : 0 < n) (hnm : n < m)
    (h : ∀ p k : ℕ, p.Prime → m ≠ n * p ^ k) :
    resultant (cyclotomic n ℤ) (cyclotomic m ℤ) = 1 := by
  have hu : IsUnit (resultant (cyclotomic n ℤ) (cyclotomic m ℤ)) := by
    by_cases hd : n ∣ m
    · obtain ⟨c, rfl⟩ := hd
      have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; lia)
      exact isUnit_resultant_cyclotomic_mul hn hc fun p k hp hck ↦ h p k hp (by rw [hck])
    · exact isUnit_resultant_cyclotomic_of_not_dvd hn (by lia) hd
        fun hmn ↦ absurd (Nat.le_of_dvd hn hmn) (by lia)
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · exact h1
  · have := resultant_cyclotomic_cyclotomic_nonneg hn hnm
    lia

end Polynomial

end POLY
