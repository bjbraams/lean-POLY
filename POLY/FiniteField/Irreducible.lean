/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Irreducible polynomials over a finite field

Let `K` be a finite field with `q` elements. This file introduces the finite set of monic
irreducible polynomials of degree `d` over `K` and states the product formula for `x^{q^n} - x`,
the factorization of an irreducible polynomial over a finite extension (synopsis item 9.2), and
Gauss's formula for the number `N_q(n)` of monic irreducible polynomials of degree `n` with its
bounds (synopsis item 9.3).

The lower bound `N_q(n) ≥ 1` is TauCeti's `TauCeti.exists_monic_irreducible_natDegree_eq`.

## Main definitions

* `POLY.Polynomial.monicIrreducibleOfDegree K d`: the finite set of monic irreducible
  polynomials of degree `d` in `K[X]`.

## Main results

* `POLY.Polynomial.X_pow_card_pow_sub_X_eq_prod`: `x^{q^n} - x` is the product of the monic
  irreducible polynomials whose degree divides `n`.
* `POLY.Polynomial.card_normalizedFactors_map_of_irreducible`,
  `POLY.Polynomial.natDegree_of_mem_normalizedFactors_map`,
  `POLY.Polynomial.irreducible_map_iff_coprime`: over an extension of degree `k`, an
  irreducible `f` of degree `m` splits into `gcd(k, m)` irreducible factors of degree
  `m / gcd(k, m)`; it stays irreducible if and only if `gcd(k, m) = 1`.
* `POLY.Polynomial.sum_divisors_mul_card_monicIrreducibleOfDegree`:
  `∑_{d ∣ n} d N_q(d) = q^n`.
* `POLY.Polynomial.mul_card_monicIrreducibleOfDegree_eq_sum_moebius`:
  `n N_q(n) = ∑_{d ∣ n} μ(d) q^{n/d}`.
* `POLY.Polynomial.one_le_card_monicIrreducibleOfDegree`: `N_q(n) ≥ 1` for `n ≥ 1`.
* `POLY.Polynomial.mul_card_monicIrreducibleOfDegree_le` and
  `POLY.Polynomial.le_mul_card_monicIrreducibleOfDegree`:
  `q^n - 2 q^{n/2} ≤ n N_q(n) ≤ q^n`.
* `POLY.Polynomial.tendsto_mul_card_monicIrreducibleOfDegree_div`: `n N_q(n) / q^n → 1`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 3.20 and Corollary 3.21, p. 91,
  Theorem 3.25, p. 93, and Theorem 3.46, p. 106, with Corollary 3.47, p. 107.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Theorem 14.2, p. 380, and
  Lemma 14.38, p. 409.
-/

public section

open Polynomial Filter Topology

namespace POLY

namespace Polynomial

variable (K : Type*) [Field K] [Fintype K]

/-- The monic irreducible polynomials of degree `d` over a finite field form a finite set: they
lie in the finite space of polynomials of degree less than `d + 1`. -/
theorem finite_setOf_monic_irreducible_natDegree_eq (d : ℕ) :
    {g : K[X] | g.Monic ∧ Irreducible g ∧ g.natDegree = d}.Finite := by
  have : Finite (degreeLT K (d + 1)) :=
    Finite.of_equiv _ (degreeLTEquiv K (d + 1)).toEquiv.symm
  refine (Set.toFinite (degreeLT K (d + 1) : Set K[X])).subset ?_
  rintro g ⟨-, -, hg⟩
  rw [SetLike.mem_coe, mem_degreeLT]
  calc g.degree ≤ g.natDegree := degree_le_natDegree
    _ < ↑(d + 1) := by rw [hg]; exact_mod_cast Nat.lt_succ_self d

/-- The finite set of monic irreducible polynomials of degree `d` over the finite field `K`.
Its cardinality is the number `N_q(d)` of Gauss's formula. -/
noncomputable def monicIrreducibleOfDegree (d : ℕ) : Finset K[X] :=
  (finite_setOf_monic_irreducible_natDegree_eq K d).toFinset

variable {K}

/-- A polynomial lies in `monicIrreducibleOfDegree K d` if and only if it is monic,
irreducible and of degree `d`. -/
@[simp]
theorem mem_monicIrreducibleOfDegree {d : ℕ} {g : K[X]} :
    g ∈ monicIrreducibleOfDegree K d ↔ g.Monic ∧ Irreducible g ∧ g.natDegree = d := by
  simp [monicIrreducibleOfDegree]

/-- There are no monic irreducible polynomials of degree `0`. -/
@[simp]
theorem monicIrreducibleOfDegree_zero : monicIrreducibleOfDegree K 0 = ∅ := by
  ext g
  rw [mem_monicIrreducibleOfDegree]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hm hi hd
  exact hi.not_isUnit (hm.isUnit_iff.mpr ((Monic.natDegree_eq_zero hm).mp hd))

/-- **Product formula**: for `n ≥ 1`, `x^{q^n} - x` is the product of all monic irreducible
polynomials over `𝔽_q` whose degree divides `n`. See Lidl–Niederreiter, *Finite Fields*,
Theorem 3.20, p. 91, and von zur Gathen–Gerhard, *Modern Computer Algebra*, Theorem 14.2,
p. 380. -/
theorem X_pow_card_pow_sub_X_eq_prod {n : ℕ} (hn : 0 < n) :
    (X ^ Fintype.card K ^ n - X : K[X]) =
      ∏ d ∈ n.divisors, ∏ g ∈ monicIrreducibleOfDegree K d, g := by
  sorry

/-- **Factorization over an extension, number of factors**: let `L` be an extension of degree
`k` of the finite field `K` and `f` irreducible of degree `m` over `K`. Then `f` has exactly
`gcd(k, m)` monic irreducible factors over `L`. See Lidl–Niederreiter, *Finite Fields*,
Theorem 3.46, p. 106. -/
theorem card_normalizedFactors_map_of_irreducible (L : Type*) [Field L] [Fintype L]
    [DecidableEq L] [Algebra K L] {f : K[X]} (hf : Irreducible f) :
    (UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap K L))).card =
      Nat.gcd (Module.finrank K L) f.natDegree := by
  sorry

/-- **Factorization over an extension, degrees of the factors**: let `L` be an extension of
degree `k` of the finite field `K` and `f` irreducible of degree `m` over `K`. Then every
irreducible factor of `f` over `L` has degree `m / gcd(k, m)`. See Lidl–Niederreiter,
*Finite Fields*, Theorem 3.46, p. 106. -/
theorem natDegree_of_mem_normalizedFactors_map (L : Type*) [Field L] [Fintype L]
    [DecidableEq L] [Algebra K L] {f : K[X]} (hf : Irreducible f) {g : L[X]}
    (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap K L))) :
    g.natDegree = f.natDegree / Nat.gcd (Module.finrank K L) f.natDegree := by
  sorry

/-- An irreducible polynomial of degree `m` over the finite field `K` stays irreducible over an
extension of degree `k` if and only if `gcd(k, m) = 1`. See Lidl–Niederreiter, *Finite Fields*,
Corollary 3.47, p. 107. -/
theorem irreducible_map_iff_coprime (L : Type*) [Field L] [Fintype L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) :
    Irreducible (f.map (algebraMap K L)) ↔ Nat.Coprime (Module.finrank K L) f.natDegree := by
  sorry

variable (K)

/-- **Gauss's formula, additive form**: for `n ≥ 1`, `∑_{d ∣ n} d N_q(d) = q^n`, where `N_q(d)`
is the number of monic irreducible polynomials of degree `d` over `𝔽_q`. See Lidl–Niederreiter,
*Finite Fields*, Corollary 3.21, p. 91. -/
theorem sum_divisors_mul_card_monicIrreducibleOfDegree {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * (monicIrreducibleOfDegree K d).card = Fintype.card K ^ n := by
  sorry

/-- **Gauss's formula**: for `n ≥ 1`, `n N_q(n) = ∑_{d ∣ n} μ(d) q^{n/d}`. See Lidl–Niederreiter,
*Finite Fields*, Theorem 3.25, p. 93. -/
theorem mul_card_monicIrreducibleOfDegree_eq_sum_moebius {n : ℕ} (hn : 0 < n) :
    (n * (monicIrreducibleOfDegree K n).card : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (Fintype.card K : ℤ) ^ (n / d) := by
  sorry

/-- For every `n ≥ 1` there is a monic irreducible polynomial of degree `n` over `𝔽_q`, so
`N_q(n) ≥ 1`. See Lidl–Niederreiter, *Finite Fields*, the remark after Example 3.26, p. 93. -/
theorem one_le_card_monicIrreducibleOfDegree {n : ℕ} (hn : 0 < n) :
    1 ≤ (monicIrreducibleOfDegree K n).card := by
  obtain ⟨f, hf⟩ := TauCeti.exists_monic_irreducible_natDegree_eq K n hn
  exact Finset.card_pos.mpr ⟨f, mem_monicIrreducibleOfDegree.mpr hf⟩

/-- Upper bound: `n N_q(n) ≤ q^n`. See von zur Gathen–Gerhard, *Modern Computer Algebra*,
Lemma 14.38, p. 409. -/
theorem mul_card_monicIrreducibleOfDegree_le (n : ℕ) :
    n * (monicIrreducibleOfDegree K n).card ≤ Fintype.card K ^ n := by
  sorry

/-- Lower bound: `q^n - 2 q^{n/2} ≤ n N_q(n)`, with real exponent `n/2`. See von zur
Gathen–Gerhard, *Modern Computer Algebra*, Lemma 14.38, p. 409. -/
theorem le_mul_card_monicIrreducibleOfDegree (n : ℕ) :
    (Fintype.card K : ℝ) ^ n - 2 * (Fintype.card K : ℝ) ^ ((n : ℝ) / 2) ≤
      n * (monicIrreducibleOfDegree K n).card := by
  sorry

/-- Asymptotics: `N_q(n) ∼ q^n / n`, in the form `n N_q(n) / q^n → 1` as `n → ∞` for a fixed
finite field. (Uniformly in `q`, the two bounds give `|n N_q(n) / q^n - 1| ≤ 2 q^{-n/2}`.)
See von zur Gathen–Gerhard, *Modern Computer Algebra*, Lemma 14.38, p. 409. -/
theorem tendsto_mul_card_monicIrreducibleOfDegree_div :
    Tendsto (fun n : ℕ ↦ (n * (monicIrreducibleOfDegree K n).card : ℝ) /
      (Fintype.card K : ℝ) ^ n) atTop (𝓝 1) := by
  sorry

end Polynomial

end POLY
