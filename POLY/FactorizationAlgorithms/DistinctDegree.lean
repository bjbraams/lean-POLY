/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Distinct-degree factorization

Let `f ∈ 𝔽_q[x]` be monic and squarefree. Put `f₀ = f` and, for `i ≥ 1`,
`gᵢ = gcd(x^{qⁱ} - x, f_{i-1})` and `fᵢ = f_{i-1} / gᵢ`. This file defines the sequences
`(fᵢ)` and `(gᵢ)` and states that `gᵢ` is the product of the monic irreducible factors of `f` of
degree `i` (synopsis item 10.1). The gcd is the normalized (monic) gcd of `K[X]`.

The cost bounds of the source (`O(n³ log(nq))` operations, and `O~(n² log q)` with fast
arithmetic) concern a cost model that is not formalized here.

## Main definitions

* `POLY.Polynomial.distinctDegreeRemainder f i`: the polynomial `fᵢ`.
* `POLY.Polynomial.distinctDegreeFactor f i`: the polynomial `gᵢ`.

## Main results

* `POLY.Polynomial.distinctDegreeFactor_eq_prod`: for `i ≥ 1`, `gᵢ` is the product of the
  monic irreducible factors of `f` of degree `i`.
* `POLY.Polynomial.distinctDegreeRemainder_eq_one`: `fᵢ = 1` once `i` is at least the largest
  degree of an irreducible factor of `f`.
* `POLY.Polynomial.card_roots_toFinset_eq_natDegree_gcd`: the number of distinct roots of
  `f ≠ 0` in `𝔽_q` is `deg gcd(x^q - x, f)`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Theorem 14.2, p. 380, and
  Algorithm 14.3 and Theorem 14.4, p. 381.
* I. E. Shparlinski, *Finite Fields: Theory and Computation*, §1.1, p. 7.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace POLY

namespace Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The remainders `fᵢ` of distinct-degree factorization: `f₀ = f` and
`f_{i+1} = fᵢ / gcd(x^{q^{i+1}} - x, fᵢ)`, where `q = |K|`. See von zur Gathen–Gerhard,
*Modern Computer Algebra*, Algorithm 14.3, p. 381. -/
noncomputable def distinctDegreeRemainder (f : K[X]) : ℕ → K[X]
  | 0 => f
  | i + 1 => distinctDegreeRemainder f i /
      gcd (X ^ Fintype.card K ^ (i + 1) - X) (distinctDegreeRemainder f i)

/-- The factors `gᵢ = gcd(x^{qⁱ} - x, f_{i-1})` of distinct-degree factorization, for `i ≥ 1`.
(The value at `i = 0` is `gcd(0, f)`, the normalization of `f`, and plays no role.)
See von zur Gathen–Gerhard, *Modern Computer Algebra*, Algorithm 14.3, p. 381. -/
noncomputable def distinctDegreeFactor (f : K[X]) (i : ℕ) : K[X] :=
  gcd (X ^ Fintype.card K ^ i - X) (distinctDegreeRemainder f (i - 1))

/-- The remainder `f₀` is `f`. -/
@[simp]
theorem distinctDegreeRemainder_zero (f : K[X]) : distinctDegreeRemainder f 0 = f := by
  rw [distinctDegreeRemainder]

/-- The recursion `f_{i+1} = fᵢ / g_{i+1}`. -/
theorem distinctDegreeRemainder_succ (f : K[X]) (i : ℕ) :
    distinctDegreeRemainder f (i + 1) =
      distinctDegreeRemainder f i / distinctDegreeFactor f (i + 1) := by
  rw [distinctDegreeRemainder, distinctDegreeFactor, Nat.add_sub_cancel]

/-- Defining equation of `gᵢ`. -/
theorem distinctDegreeFactor_def (f : K[X]) (i : ℕ) :
    distinctDegreeFactor f i =
      gcd (X ^ Fintype.card K ^ i - X) (distinctDegreeRemainder f (i - 1)) := by
  rw [distinctDegreeFactor]

/-- **Distinct-degree factorization**: let `f ∈ 𝔽_q[x]` be monic and squarefree. For every
`i ≥ 1`, `gᵢ = gcd(x^{qⁱ} - x, f_{i-1})` is the product of all monic irreducible factors of `f`
of degree `i`. See von zur Gathen–Gerhard, *Modern Computer Algebra*, Theorem 14.4, p. 381. -/
theorem distinctDegreeFactor_eq_prod {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) {i : ℕ}
    (hi : 1 ≤ i) :
    distinctDegreeFactor f i = ((normalizedFactors f).filter (·.natDegree = i)).prod := by
  sorry

/-- **Termination of distinct-degree factorization**: let `f ∈ 𝔽_q[x]` be monic and squarefree.
If `i` is at least the degree of every irreducible factor of `f`, then `fᵢ = 1`.
See von zur Gathen–Gerhard, *Modern Computer Algebra*, Theorem 14.4, p. 381. -/
theorem distinctDegreeRemainder_eq_one {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) {i : ℕ}
    (hi : ∀ g ∈ normalizedFactors f, g.natDegree ≤ i) :
    distinctDegreeRemainder f i = 1 := by
  sorry

/-- **Counting roots**: for nonzero `f ∈ 𝔽_q[x]` the number of distinct roots of `f` in `𝔽_q`
is `deg gcd(x^q - x, f)`. The source states this for squarefree monic `f`; it holds for every
nonzero `f`, since `x^q - x = ∏_{c ∈ 𝔽_q} (x - c)` is squarefree. See Shparlinski,
*Finite Fields: Theory and Computation*, §1.1, p. 7. -/
theorem card_roots_toFinset_eq_natDegree_gcd {f : K[X]} (hf : f ≠ 0) :
    f.roots.toFinset.card = (gcd (X ^ Fintype.card K - X) f).natDegree := by
  sorry

end Polynomial

end POLY
