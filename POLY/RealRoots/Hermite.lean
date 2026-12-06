/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs

/-!
# Hermite's quadratic form

For a polynomial `f` of degree `n` and a polynomial `g` over a field `K`, the Hermite matrix
`Her(f, g)` is the symmetric `n × n` matrix whose `(j, k)` entry is the trace of multiplication
by `g xʲ⁺ᵏ` on `K[x]/(f)`; equivalently it is `∑_α μ(α) g(α) αʲ⁺ᵏ`, the sum over the distinct
roots `α` of `f` in an algebraic closure, with multiplicities `μ(α)`. Hermite's theorem
(synopsis item 7.7) states that over a field of characteristic zero its rank is the number of
distinct roots `α` with `g(α) ≠ 0`, and that over a real closed field its signature is the
Tarski query `TaQ(g, f)` of TauCeti (`Polynomial.tarskiQuery f g`, the sum of the signs of `g`
at the distinct real roots of `f`). For `g = 1` (the Sylvester–Hermite theorem) the matrix is
the Hankel matrix of the Newton sums of the roots of `f`.

The signature of a symmetric matrix `M` is `sigPos - sigNeg` of the quadratic form
`M.toQuadraticForm' : v ↦ vᵀ M v`, with Mathlib's `sigPos` and `sigNeg`.

## Main definitions

* `POLY.Polynomial.hermiteMatrix f g`: the Hermite matrix `Her(f, g)`.

## Main results

* `POLY.Polynomial.algebraMap_hermiteMatrix_apply`: the entries as sums over the roots.
* `POLY.Polynomial.rank_hermiteMatrix`: the rank of `Her(f, g)` (characteristic zero).
* `POLY.Polynomial.sigPos_sub_sigNeg_hermiteMatrix`: the signature of `Her(f, g)` is the Tarski
  query `TaQ(g, f)` (real closed field).
* `POLY.Polynomial.rank_hermiteMatrix_one`, `POLY.Polynomial.sigPos_sub_sigNeg_hermiteMatrix_one`:
  the Sylvester–Hermite theorem.
* `POLY.Polynomial.nonneg_hermiteMatrix_one_iff`, `POLY.Polynomial.posDef_hermiteMatrix_one_iff`:
  all roots of `f` are real iff `Her(f, 1)` is positive semidefinite, and `f` has `n` distinct
  real roots iff `Her(f, 1)` is positive definite.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, §4.3.2,
  pp. 127–130: Proposition 4.53, p. 128, Remark 4.56 and Theorems 4.57 and 4.58, p. 130.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Proposition 6.2.6,
  Corollary 6.2.7, p. 109, and Remark 6.2.9, p. 110.
-/

public section

open Polynomial

namespace POLY

namespace Polynomial

section Field

variable {K : Type*} [Field K]

/-- The *Hermite matrix* `Her(f, g)` of polynomials `f, g ∈ K[x]`: the `n × n` matrix,
`n = natDegree f`, whose `(j, k)` entry is the trace over `K` of multiplication by `g xʲ⁺ᵏ` on
`K[x]/(f)`. For `f ≠ 0` this is `∑_α μ(α) g(α) αʲ⁺ᵏ`, the sum over the distinct roots of `f` in
an algebraic closure with their multiplicities (`algebraMap_hermiteMatrix_apply`). -/
noncomputable def hermiteMatrix (f g : K[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  Matrix.of fun j k => Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ (j + k : ℕ)))

theorem hermiteMatrix_apply (f g : K[X]) (j k : Fin f.natDegree) :
    hermiteMatrix f g j k =
      Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ (j + k : ℕ))) :=
  (rfl)

/-- The Hermite matrix is symmetric. -/
theorem hermiteMatrix_isSymm (f g : K[X]) : (hermiteMatrix f g).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, hermiteMatrix_apply, add_comm]

/-- **Entries of the Hermite matrix as sums over the roots.** If `f ≠ 0` and `L` is an
algebraically closed extension of `K`, the image in `L` of the `(j, k)` entry of `Her(f, g)` is
`∑ g(α) αʲ⁺ᵏ`, the sum over the roots `α` of `f` in `L` counted with multiplicity
(Basu–Pollack–Roy, Proposition 4.53, p. 128). -/
theorem algebraMap_hermiteMatrix_apply {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    {f : K[X]} (hf : f ≠ 0) (g : K[X]) (j k : Fin f.natDegree) :
    algebraMap K L (hermiteMatrix f g j k) =
      ((f.map (algebraMap K L)).roots.map fun α => aeval α g * α ^ (j + k : ℕ)).sum := by
  sorry

/-- **Hermite's theorem: the rank.** Over a field `K` of characteristic zero, with `L` an
algebraically closed extension of `K`, the rank of the Hermite matrix `Her(f, g)` of a nonzero
`f` is the number of distinct roots `α` of `f` in `L` with `g(α) ≠ 0` (Basu–Pollack–Roy,
Theorem 4.57, p. 130). -/
theorem rank_hermiteMatrix [CharZero K] {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    [DecidableEq L] {f : K[X]} (hf : f ≠ 0) (g : K[X]) :
    (hermiteMatrix f g).rank =
      ((f.map (algebraMap K L)).roots.toFinset.filter fun α => aeval α g ≠ 0).card := by
  sorry

/-- **Sylvester–Hermite theorem: the rank.** Over a field of characteristic zero, the rank of
the Hankel matrix `Her(f, 1) = (N_{j+k})` of the Newton sums of a nonzero `f` is the number of
distinct roots of `f` in an algebraically closed extension `L` (Bochnak–Coste–Roy,
Proposition 6.2.6, p. 109). -/
theorem rank_hermiteMatrix_one [CharZero K] {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L]
    [DecidableEq L] {f : K[X]} (hf : f ≠ 0) :
    (hermiteMatrix f 1).rank = (f.map (algebraMap K L)).roots.toFinset.card := by
  rw [rank_hermiteMatrix (L := L) hf]
  simp

end Field

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Hermite's theorem: the signature.** Over a real closed field, the signature of the
Hermite quadratic form `v ↦ vᵀ Her(f, g) v` of a nonzero `f` is the Tarski query
`TaQ(g, f) = ∑ sign g(x)`, the sum over the distinct roots `x` of `f` in `R`
(Basu–Pollack–Roy, Theorem 4.58, p. 130). -/
theorem sigPos_sub_sigNeg_hermiteMatrix {f : R[X]} (hf : f ≠ 0) (g : R[X]) :
    (sigPos (hermiteMatrix f g).toQuadraticForm' : ℤ) -
        sigNeg (hermiteMatrix f g).toQuadraticForm' =
      tarskiQuery f g := by
  sorry

/-- **Sylvester–Hermite theorem: the signature.** Over a real closed field, the signature of
the Hankel form of the Newton sums of a nonzero `f` is the number of distinct roots of `f` in
`R` (Bochnak–Coste–Roy, Proposition 6.2.6, p. 109). -/
theorem sigPos_sub_sigNeg_hermiteMatrix_one {f : R[X]} (hf : f ≠ 0) :
    (sigPos (hermiteMatrix f 1).toQuadraticForm' : ℤ) -
        sigNeg (hermiteMatrix f 1).toQuadraticForm' =
      f.roots.toFinset.card := by
  rw [sigPos_sub_sigNeg_hermiteMatrix hf, tarskiQuery_one_right]

/-- **All roots are real iff the Hankel form is positive semidefinite.** Over a real closed
field, a nonzero `f` has all its roots in `R` (that is, `natDegree f` roots counted with
multiplicity) if and only if `vᵀ Her(f, 1) v ≥ 0` for every vector `v` (Bochnak–Coste–Roy,
Corollary 6.2.7, p. 109). -/
theorem nonneg_hermiteMatrix_one_iff {f : R[X]} (hf : f ≠ 0) :
    (∀ v, 0 ≤ (hermiteMatrix f 1).toQuadraticForm' v) ↔
      Multiset.card f.roots = f.natDegree := by
  sorry

/-- **Distinct real roots iff the Hankel form is positive definite.** Over a real closed field,
a nonzero `f` of degree `n` has `n` distinct roots in `R` if and only if the quadratic form
`v ↦ vᵀ Her(f, 1) v` is positive definite (Bochnak–Coste–Roy, Remark 6.2.9, p. 110). -/
theorem posDef_hermiteMatrix_one_iff {f : R[X]} (hf : f ≠ 0) :
    (hermiteMatrix f 1).toQuadraticForm'.PosDef ↔ f.roots.toFinset.card = f.natDegree := by
  sorry

end RealClosed

end Polynomial

end POLY
