/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Equal-degree splitting (Cantor–Zassenhaus)

Let `q` be odd and `f = f₁ ⋯ f_r ∈ 𝔽_q[x]` a product of `r ≥ 2` distinct monic irreducible
polynomials of the same degree `d`. For `a` coprime to `f` and `e = (q^d - 1)/2`, each
`εᵢ ≡ a^e (mod fᵢ)` is `±1`, and `gcd(a^e - 1, f)` is the product of the `fᵢ` with `εᵢ = 1`.
As `a` runs over the residue classes modulo `f` that are coprime to `f`, the sign vector
`(ε₁, …, ε_r)` is equidistributed over `{±1}^r`. This file states these facts (synopsis
item 10.4); gcds are the normalized (monic) gcds of `K[X]`.

Residue classes modulo `f` are represented by the polynomials of degree less than `n = deg f`,
the finite set `POLY.Polynomial.residues K n`. A sign vector is recorded by the set `S` of
irreducible factors with `εᵢ = 1`.

The expected running times of the source (`O~(n² log q)` operations, and `O~(n² + n log q)` with
the iterated Frobenius algorithm of von zur Gathen and Shoup) concern a probabilistic cost model
that is not formalized here.

## Main definitions

* `POLY.Polynomial.residues K n`: the finite set of polynomials of degree less than `n`.

## Main results

* `POLY.Polynomial.dvd_pow_sub_one_or_dvd_pow_add_one`: each `εᵢ` is `1` or `-1`.
* `POLY.Polynomial.gcd_pow_sub_one_eq_prod`: `gcd(a^e - 1, f) = ∏_{εᵢ = 1} fᵢ`.
* `POLY.Polynomial.card_residues_filter_signs_mul_two_pow`: each sign vector occurs for the
  same number of residue classes coprime to `f`.
* `POLY.Polynomial.card_residues_filter_proper_mul_two_pow`: the gcd is a proper factor of `f`
  for exactly a proportion `1 - 2^{1-r}` of these classes.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Lemma 14.7, p. 384, and the
  computation of the failure probability on p. 385.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable (K : Type*) [Field K] [Fintype K]

/-- Over a finite field there are finitely many polynomials of degree less than `n`. -/
theorem finite_degreeLT (n : ℕ) : (degreeLT K n : Set K[X]).Finite := by
  have : Finite (degreeLT K n) := Finite.of_equiv _ (degreeLTEquiv K n).toEquiv.symm
  exact Set.toFinite _

/-- The finite set of polynomials of degree less than `n` over the finite field `K`, a set of
representatives of the residue classes modulo any polynomial of degree `n`. -/
noncomputable def residues (n : ℕ) : Finset K[X] :=
  (finite_degreeLT K n).toFinset

variable {K}

/-- A polynomial lies in `residues K n` if and only if its degree is less than `n`. -/
theorem mem_residues {n : ℕ} {a : K[X]} : a ∈ residues K n ↔ a.degree < n := by
  rw [residues, Set.Finite.mem_toFinset, SetLike.mem_coe, mem_degreeLT]

variable [DecidableEq K]

/-- **The signs are `±1`**: let `q` be odd and `f` monic squarefree with all irreducible factors
of degree `d`. If `a` is coprime to `f`, every irreducible factor `g` of `f` divides
`a^{(q^d - 1)/2} - 1` or `a^{(q^d - 1)/2} + 1`. See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Lemma 14.7, p. 384. -/
theorem dvd_pow_sub_one_or_dvd_pow_add_one (hq : Odd (Fintype.card K)) {f a : K[X]} {d : ℕ}
    (hsq : Squarefree f) (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d)
    (ha : IsCoprime a f) {g : K[X]} (hg : g ∈ normalizedFactors f) :
    g ∣ a ^ ((Fintype.card K ^ d - 1) / 2) - 1 ∨ g ∣ a ^ ((Fintype.card K ^ d - 1) / 2) + 1 := by
  sorry

open scoped Classical in
/-- **The splitting gcd**: under the same hypotheses, `gcd(a^{(q^d-1)/2} - 1, f)` is the product
of the irreducible factors `g` of `f` with `a^{(q^d-1)/2} ≡ 1 (mod g)`. See von zur
Gathen–Gerhard, *Modern Computer Algebra*, Lemma 14.7, p. 384. -/
theorem gcd_pow_sub_one_eq_prod (hq : Odd (Fintype.card K)) {f a : K[X]} {d : ℕ}
    (hm : f.Monic) (hsq : Squarefree f) (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d)
    (ha : IsCoprime a f) :
    gcd (a ^ ((Fintype.card K ^ d - 1) / 2) - 1) f =
      ((normalizedFactors f).filter (· ∣ a ^ ((Fintype.card K ^ d - 1) / 2) - 1)).prod := by
  sorry

open scoped Classical in
/-- **Equidistribution of the signs**: let `q` be odd and `f` monic squarefree of degree `n`
with `r` irreducible factors, all of degree `d`. For every set `S` of irreducible factors of
`f`, the residues `a` modulo `f` coprime to `f` with `a^{(q^d-1)/2} ≡ 1` exactly modulo the
factors in `S` make up the fraction `2^{-r}` of all residues coprime to `f`. See von zur
Gathen–Gerhard, *Modern Computer Algebra*, Lemma 14.7, p. 384, and p. 385. -/
theorem card_residues_filter_signs_mul_two_pow (hq : Odd (Fintype.card K)) {f : K[X]} {d : ℕ}
    (hm : f.Monic) (hsq : Squarefree f) (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d)
    {S : Finset K[X]} (hS : S ⊆ (normalizedFactors f).toFinset) :
    {a ∈ residues K f.natDegree | IsCoprime a f ∧ ∀ g ∈ (normalizedFactors f).toFinset,
        (g ∈ S ↔ g ∣ a ^ ((Fintype.card K ^ d - 1) / 2) - 1)}.card *
        2 ^ (normalizedFactors f).card =
      {a ∈ residues K f.natDegree | IsCoprime a f}.card := by
  sorry

open scoped Classical in
/-- **Success probability**: let `q` be odd and `f` monic squarefree with `r ≥ 2` irreducible
factors, all of degree `d`. Among the residues `a` modulo `f` coprime to `f`, the gcd
`gcd(a^{(q^d-1)/2} - 1, f)` is a proper factor of `f` (neither `1` nor `f`) for exactly the
proportion `1 - 2^{1-r} ≥ 1/2`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, p. 385. -/
theorem card_residues_filter_proper_mul_two_pow (hq : Odd (Fintype.card K)) {f : K[X]} {d : ℕ}
    (hm : f.Monic) (hsq : Squarefree f) (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d)
    (hr : 2 ≤ (normalizedFactors f).card) :
    {a ∈ residues K f.natDegree | IsCoprime a f ∧
        gcd (a ^ ((Fintype.card K ^ d - 1) / 2) - 1) f ≠ 1 ∧
        gcd (a ^ ((Fintype.card K ^ d - 1) / 2) - 1) f ≠ f}.card *
        2 ^ ((normalizedFactors f).card - 1) =
      (2 ^ ((normalizedFactors f).card - 1) - 1) *
        {a ∈ residues K f.natDegree | IsCoprime a f}.card := by
  sorry

end Polynomial

end POLY
