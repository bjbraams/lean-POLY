/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Invariants.BinaryFormsQuartic
public import POLY.Invariants.FormInvariantsFG
public import Mathlib.RingTheory.Adjoin.FG

/-!
# Invariants of forms and of binary forms

Let `SL_n(K)` act on the forms of degree `d` in `n` variables by linear substitution, and hence
on polynomials in their coefficients. Over a field of characteristic `0` (synopsis item 14.8):

* (Gordan, Hilbert) the algebra of invariants is finitely generated;
* (Cayley–Sylvester) for binary forms (`n = 2`) the invariants of degree `k` form a space of
  dimension `p(k, d; dk/2) - p(k, d; dk/2 - 1)`, where `p(k, d; N)` is the number of partitions
  of `N` into at most `k` parts each at most `d`, and `0` when `dk` is odd;
* (Hermite reciprocity) this number is symmetric in `d` and `k`;
* the invariants of the binary quadratic and of the binary cubic are the polynomials in the
  discriminant, of degree `2` and `4`, and those of the binary quartic are the polynomials in
  two algebraically independent invariants `i` and `j` of degrees `2` and `3`.

A form of degree `d` in `n` variables is recorded by its coefficients, indexed by the exponents
of degree `d` (`POLY.FormIndex n d`), and an invariant is a polynomial `P` in these coefficients
with `P(coefficients of φ(g x)) = P(coefficients of φ)` for every form `φ` of degree `d` and
every `g ∈ SL_n(K)`. The sources work over `ℂ`; the statements here are over any field of
characteristic `0`. The binary form of degree `d` is `∑ᵢ aᵢ x^(d - i) yⁱ`, with `aᵢ` the
coefficient variable `POLY.binaryCoeff K d i`.

Finite generation is proved in `POLY.Invariants.FormInvariantsFG` from TauCeti's theorem of
Hilbert and Nagata for comodule algebras over linearly reductive Hopf algebras
(`TauCeti.ComoduleAlgebra.finiteType_coinvariants`) and the linear reductivity of `SL_n` in
characteristic `0`.

The invariants (`POLY.formInvariants`), the partition counts (`POLY.boxPartitionCount`) and the
classical invariants are defined in `POLY.Invariants.FormInvariants`.
The Cayley–Sylvester formula is proved in `POLY.Invariants.BinaryFormsCayleySylvester` through
the `sl₂` triple of raising, lowering and weight derivations
(`POLY.Invariants.BinaryFormsDerivation`), using TauCeti's exponentials of locally nilpotent
derivations (`TauCeti.RingTheory.Derivation.Flow`) and its `sl₂` dimension count
(`IsSl2Triple.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two`). Hermite
reciprocity follows by conjugation of partitions. The quadratic, cubic and quartic cases follow
from dimension bounds for the invariants of each degree, obtained by comparing the monomials of
weights `0` and `2` (`POLY.Invariants.BinaryFormsQuadratic`, `POLY.Invariants.BinaryFormsCubic`,
`POLY.Invariants.BinaryFormsQuartic`); the last file also proves the algebraic independence of
`i` and `j` (`POLY.algebraicIndependent_binaryQuartic`).

## Main results

* `POLY.fg_formInvariants`: finite generation.
* `POLY.finrank_formInvariants_binary`: the Cayley–Sylvester formula.
* `POLY.finrank_formInvariants_binary_comm`: Hermite reciprocity.
* `POLY.formInvariants_binary_two`, `POLY.formInvariants_binary_three`,
  `POLY.formInvariants_binary_four`: the invariant algebras of the binary quadratic, cubic and
  quartic.

## References

* B. Sturmfels, *Algorithms in Invariant Theory*, Theorem 4.3.1, p. 155, Corollary 4.4.1, p. 162,
  and Corollaries 4.2.8 and 4.2.9, p. 153.
* P. J. Olver, *Classical Invariant Theory*, Definition 2.41, p. 39, and Theorem 2.42, p. 40.
-/

public section

open MvPolynomial

namespace POLY

variable (K : Type*) [Field K] (n d : ℕ)

/-- **Finite generation (Gordan, Hilbert).** Over a field of characteristic `0`, the invariants
of forms of degree `d` in `n` variables form a finitely generated algebra. Sturmfels,
Theorem 4.3.1, p. 155, and Corollary 4.4.1, p. 162; Olver, Theorem 2.42, p. 40. -/
theorem fg_formInvariants [CharZero K] : (formInvariants K n d).FG :=
  fg_formInvariants_of_charZero K n d

/-- **The Cayley–Sylvester formula.** Over a field of characteristic `0`, the invariants of
degree `k` of binary forms of degree `d` form a space of dimension
`p(k, d; dk/2) - p(k, d; dk/2 - 1)` when `dk` is even, and `0` when `dk` is odd. Sturmfels,
Corollary 4.2.8, p. 153. -/
theorem finrank_formInvariants_binary [CharZero K] (k : ℕ) :
    (Module.finrank K (binaryInvariantsOfDegree K d k) : ℤ) =
      if Even (d * k) then
        (boxPartitionCount k d (d * k / 2 : ℕ) : ℤ) - boxPartitionCount k d ((d * k / 2 : ℕ) - 1)
      else 0 :=
  finrank_binaryInvariantsOfDegree K d k

/-- **Hermite reciprocity.** Over a field of characteristic `0`, binary forms of degree `d` have
as many linearly independent invariants of degree `k` as binary forms of degree `k` have of
degree `d`. Sturmfels, Corollary 4.2.9, p. 153. -/
theorem finrank_formInvariants_binary_comm [CharZero K] (k : ℕ) :
    Module.finrank K (binaryInvariantsOfDegree K d k) =
      Module.finrank K (binaryInvariantsOfDegree K k d) := by
  have h1 := finrank_formInvariants_binary K d k
  have h2 := finrank_formInvariants_binary K k d
  rw [mul_comm k d, boxPartitionCount_comm d k, boxPartitionCount_comm d k] at h2
  exact_mod_cast h1.trans h2.symm

/-- **Invariants of the binary quadratic.** Over a field of characteristic `0`, they are the
polynomials in the discriminant. Olver, Definition 2.41, p. 39. -/
theorem formInvariants_binary_two [CharZero K] :
    formInvariants K 2 2 = Algebra.adjoin K {binaryDiscriminantQuadratic K} :=
  formInvariants_two_two_eq K

/-- **Invariants of the binary cubic.** Over a field of characteristic `0`, they are the
polynomials in the discriminant, which has degree `4`. Olver, Definition 2.41, p. 39. -/
theorem formInvariants_binary_three [CharZero K] :
    formInvariants K 2 3 = Algebra.adjoin K {binaryDiscriminantCubic K} :=
  formInvariants_two_three_eq K

/-- **Invariants of the binary quartic.** Over a field of characteristic `0`, they are the
polynomials in `i` and `j`, of degrees `2` and `3`. Olver, Definition 2.41, p. 39. -/
theorem formInvariants_binary_four [CharZero K] :
    formInvariants K 2 4 = Algebra.adjoin K {binaryQuarticI K, binaryQuarticJ K} :=
  formInvariants_two_four_eq K

end POLY
