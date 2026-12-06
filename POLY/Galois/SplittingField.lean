/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# Splitting fields: extension of isomorphisms and the degree bound

Mathlib constructs a splitting field of every polynomial over a field, embeds a splitting field
into every extension over which the polynomial splits (`Polynomial.IsSplittingField.lift`), and
identifies any two splitting fields over the base field (`Polynomial.IsSplittingField.algEquiv`).
This file states the two remaining claims of the classical theorem on splitting fields:

* an isomorphism `σ : K ≃ K'` of fields extends to an isomorphism `L ≃ L'` between a splitting
  field `L` of `f` over `K` and a splitting field `L'` of `σ(f)` over `K'`;
* the degree `[L : K]` of a splitting field of `f` divides `(deg f)!`, without any separability
  hypothesis.

For separable `f` the degree bound follows from TauCeti's
`Polynomial.natCard_gal_dvd_factorial_natDegree`; in general it is proved by induction on the
degree, adjoining one root at a time.

## Main results

* `POLY.Polynomial.IsSplittingField.exists_ringEquiv_extend`: extension of `σ`.
* `POLY.Polynomial.IsSplittingField.finrank_dvd_factorial_natDegree`: `[L : K] ∣ (deg f)!`.

## References

* S. Lang, *Algebra*, revised 3rd ed., Springer GTM 211 (2002), Chapter V, Theorem 3.1, p. 236,
  and Exercise V.8, p. 253.
* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), Lemma 9.5 and Theorem 9.6,
  pp. 130–131, Definition 17.6 and Theorem 17.8, p. 196.
* S. Roman, *Field Theory*, 2nd ed., Springer GTM 158 (2006), Theorem 2.9.1, p. 63.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

namespace IsSplittingField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Extension of isomorphisms to splitting fields.** Let `σ : K ≃ K'` be an isomorphism of
fields, `L` a splitting field of `f` over `K` and `L'` a splitting field of `σ(f)` over `K'`.
Then `σ` extends to an isomorphism `τ : L ≃ L'`, that is, `τ` agrees with `σ` on `K`
(Lang, Chapter V, Theorem 3.1, p. 236; Stewart, Theorem 9.6, p. 131, and p. 196). -/
theorem exists_ringEquiv_extend {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
    (σ : K ≃+* K') (f : K[X]) [IsSplittingField K L f]
    [IsSplittingField K' L' (f.map (σ : K →+* K'))] :
    ∃ τ : L ≃+* L', ∀ x : K, τ (algebraMap K L x) = algebraMap K' L' (σ x) := by
  sorry

/-- **The degree of a splitting field divides `n!`.** If `L` is a splitting field of a
polynomial `f` of degree `n` over `K`, then `[L : K]` divides `n!`; no separability is assumed
(Lang, Exercise V.8, p. 253). For constant `f` the splitting field is `K` and both sides are
`1`. -/
theorem finrank_dvd_factorial_natDegree (f : K[X]) [IsSplittingField K L f] :
    Module.finrank K L ∣ f.natDegree.factorial := by
  sorry

end IsSplittingField

end Polynomial

end POLY
