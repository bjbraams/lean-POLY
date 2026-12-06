/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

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

TauCeti proves Hilbert's finiteness theorem for comodule algebras over linearly reductive Hopf
algebras (`TauCeti.ComoduleAlgebra.fg_coinvariants_symmetricAlgebra`) and the linear reductivity
of `SL_n` in characteristic `0`.

## Main definitions

* `POLY.formInvariants K n d`: the invariants of forms of degree `d` in `n` variables.
* `POLY.boxPartitionCount k d N`: the number of partitions of `N` into at most `k` parts each at
  most `d` (`0` for negative `N`).
* `POLY.binaryDiscriminantQuadratic`, `POLY.binaryDiscriminantCubic`, `POLY.binaryQuarticI`,
  `POLY.binaryQuarticJ`: the classical invariants.

## Main results

* `POLY.fg_formInvariants`: finite generation.
* `POLY.finrank_formInvariants_binary`: the Cayley–Sylvester formula.
* `POLY.finrank_formInvariants_binary_comm`: Hermite reciprocity.
* `POLY.formInvariants_binary_two`, `POLY.formInvariants_binary_three`,
  `POLY.formInvariants_binary_four`, `POLY.algebraicIndependent_binaryQuartic`: the invariant
  algebras of the binary quadratic, cubic and quartic.

## References

* B. Sturmfels, *Algorithms in Invariant Theory*, Theorem 4.3.1, p. 155, Corollary 4.4.1, p. 162,
  and Corollaries 4.2.8 and 4.2.9, p. 153.
* P. J. Olver, *Classical Invariant Theory*, Definition 2.41, p. 39, and Theorem 2.42, p. 40.
-/

public section

open MvPolynomial

namespace POLY

/-- The exponents of the monomials of degree `d` in `n` variables, which index the coefficients
of a form of degree `d`. -/
abbrev FormIndex (n d : ℕ) : Type := {e : Fin n →₀ ℕ // e.degree = d}

variable (K : Type*) [Field K] (n d : ℕ)

/-- The linear substitution `x ↦ g x` in `K[x₁, …, xₙ]`, for an `n × n` matrix `g`. -/
noncomputable def linearSubst (g : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i ↦ ∑ j, C (g i j) * X j

/-- The substitution `x ↦ g x` sends `xᵢ` to `∑ⱼ gᵢⱼ xⱼ`. -/
theorem linearSubst_X (g : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    linearSubst K n g (X i) = ∑ j, C (g i j) * X j := by
  rw [linearSubst, aeval_X]

/-- The coefficient vector of a polynomial at the monomials of degree `d`. -/
def formCoeffs (φ : MvPolynomial (Fin n) K) : FormIndex n d → K :=
  fun e ↦ φ.coeff e.1

/-- The algebra of invariants of forms of degree `d` in `n` variables: the polynomials `P` in the
coefficients with `P(coefficients of φ(g x)) = P(coefficients of φ)` for every form `φ` of
degree `d` and every `g ∈ SL_n(K)`. Sturmfels, Theorem 4.3.1, p. 155. -/
noncomputable def formInvariants : Subalgebra K (MvPolynomial (FormIndex n d) K) where
  carrier := {P | ∀ φ ∈ homogeneousSubmodule (Fin n) K d, ∀ g : Matrix.SpecialLinearGroup (Fin n) K,
    eval (formCoeffs K n d (linearSubst K n g φ)) P = eval (formCoeffs K n d φ) P}
  mul_mem' hP hQ φ hφ g := by simp only [eval_mul, hP φ hφ g, hQ φ hφ g]
  add_mem' hP hQ φ hφ g := by simp only [eval_add, hP φ hφ g, hQ φ hφ g]
  algebraMap_mem' r φ _ g := by simp only [algebraMap_eq, eval_C]

variable {K n d} in
/-- Membership in the algebra of invariants of forms. -/
theorem mem_formInvariants {P : MvPolynomial (FormIndex n d) K} :
    P ∈ formInvariants K n d ↔ ∀ φ ∈ homogeneousSubmodule (Fin n) K d,
      ∀ g : Matrix.SpecialLinearGroup (Fin n) K,
        eval (formCoeffs K n d (linearSubst K n g φ)) P = eval (formCoeffs K n d φ) P := by
  rw [formInvariants, ← Subalgebra.mem_carrier]
  rfl

/-- **Finite generation (Gordan, Hilbert).** Over a field of characteristic `0`, the invariants
of forms of degree `d` in `n` variables form a finitely generated algebra. Sturmfels,
Theorem 4.3.1, p. 155, and Corollary 4.4.1, p. 162; Olver, Theorem 2.42, p. 40. -/
theorem fg_formInvariants [CharZero K] : (formInvariants K n d).FG := by
  sorry

/-- The number of partitions of `N` into at most `k` parts, each at most `d`; it is `0` for
negative `N`. -/
def boxPartitionCount (k d : ℕ) (N : ℤ) : ℕ :=
  if N < 0 then 0 else
    (Finset.univ.filter fun μ : Nat.Partition N.toNat ↦
      μ.parts.card ≤ k ∧ ∀ i ∈ μ.parts, i ≤ d).card

/-- There are no partitions of a negative number. -/
theorem boxPartitionCount_of_neg {k d : ℕ} {N : ℤ} (hN : N < 0) :
    boxPartitionCount k d N = 0 := by
  simp [boxPartitionCount, hN]

/-- The coefficient index of `x ^ (d - i) * y ^ i` among the binary forms of degree `d`. -/
noncomputable def binaryIndex (i : Fin (d + 1)) : FormIndex 2 d :=
  ⟨Finsupp.single (0 : Fin 2) (d - i) + Finsupp.single (1 : Fin 2) (i : ℕ), by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega⟩

/-- The coefficient `aᵢ` of `x ^ (d - i) * y ^ i` in the generic binary form of degree `d`, as a
variable of the coefficient ring. -/
noncomputable def binaryCoeff (i : Fin (d + 1)) : MvPolynomial (FormIndex 2 d) K :=
  X (binaryIndex d i)

/-- The space of invariants of degree `k` of binary forms of degree `d`. -/
noncomputable abbrev binaryInvariantsOfDegree (k : ℕ) :
    Submodule K (MvPolynomial (FormIndex 2 d) K) :=
  Subalgebra.toSubmodule (formInvariants K 2 d) ⊓ homogeneousSubmodule (FormIndex 2 d) K k

/-- **The Cayley–Sylvester formula.** Over a field of characteristic `0`, the invariants of
degree `k` of binary forms of degree `d` form a space of dimension
`p(k, d; dk/2) - p(k, d; dk/2 - 1)` when `dk` is even, and `0` when `dk` is odd. Sturmfels,
Corollary 4.2.8, p. 153. -/
theorem finrank_formInvariants_binary [CharZero K] (k : ℕ) :
    (Module.finrank K (binaryInvariantsOfDegree K d k) : ℤ) =
      if Even (d * k) then
        (boxPartitionCount k d (d * k / 2 : ℕ) : ℤ) - boxPartitionCount k d ((d * k / 2 : ℕ) - 1)
      else 0 := by
  sorry

/-- **Hermite reciprocity.** Over a field of characteristic `0`, binary forms of degree `d` have
as many linearly independent invariants of degree `k` as binary forms of degree `k` have of
degree `d`. Sturmfels, Corollary 4.2.9, p. 153. -/
theorem finrank_formInvariants_binary_comm [CharZero K] (k : ℕ) :
    Module.finrank K (binaryInvariantsOfDegree K d k) =
      Module.finrank K (binaryInvariantsOfDegree K k d) := by
  sorry

/-- The discriminant `b² - 4ac` of the binary quadratic `a x² + b x y + c y²`. -/
noncomputable def binaryDiscriminantQuadratic : MvPolynomial (FormIndex 2 2) K :=
  binaryCoeff K 2 1 ^ 2 - 4 * binaryCoeff K 2 0 * binaryCoeff K 2 2

/-- The discriminant `b²c² - 4ac³ - 4b³d - 27a²d² + 18abcd` of the binary cubic
`a x³ + b x² y + c x y² + d y³`. -/
noncomputable def binaryDiscriminantCubic : MvPolynomial (FormIndex 2 3) K :=
  let a := binaryCoeff K 3 0
  let b := binaryCoeff K 3 1
  let c := binaryCoeff K 3 2
  let d := binaryCoeff K 3 3
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- The invariant `i = 12ae - 3bd + c²` of degree `2` of the binary quartic
`a x⁴ + b x³ y + c x² y² + d x y³ + e y⁴`. -/
noncomputable def binaryQuarticI : MvPolynomial (FormIndex 2 4) K :=
  12 * binaryCoeff K 4 0 * binaryCoeff K 4 4 - 3 * binaryCoeff K 4 1 * binaryCoeff K 4 3 +
    binaryCoeff K 4 2 ^ 2

/-- The invariant `j = 72ace + 9bcd - 27ad² - 27eb² - 2c³` of degree `3` of the binary quartic
`a x⁴ + b x³ y + c x² y² + d x y³ + e y⁴`. -/
noncomputable def binaryQuarticJ : MvPolynomial (FormIndex 2 4) K :=
  let a := binaryCoeff K 4 0
  let b := binaryCoeff K 4 1
  let c := binaryCoeff K 4 2
  let d := binaryCoeff K 4 3
  let e := binaryCoeff K 4 4
  72 * a * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * e * b ^ 2 - 2 * c ^ 3

/-- **Invariants of the binary quadratic.** Over a field of characteristic `0`, they are the
polynomials in the discriminant. Olver, Definition 2.41, p. 39. -/
theorem formInvariants_binary_two [CharZero K] :
    formInvariants K 2 2 = Algebra.adjoin K {binaryDiscriminantQuadratic K} := by
  sorry

/-- **Invariants of the binary cubic.** Over a field of characteristic `0`, they are the
polynomials in the discriminant, which has degree `4`. Olver, Definition 2.41, p. 39. -/
theorem formInvariants_binary_three [CharZero K] :
    formInvariants K 2 3 = Algebra.adjoin K {binaryDiscriminantCubic K} := by
  sorry

/-- **Invariants of the binary quartic.** Over a field of characteristic `0`, they are the
polynomials in `i` and `j`, of degrees `2` and `3`. Olver, Definition 2.41, p. 39. -/
theorem formInvariants_binary_four [CharZero K] :
    formInvariants K 2 4 = Algebra.adjoin K {binaryQuarticI K, binaryQuarticJ K} := by
  sorry

/-- The invariants `i` and `j` of the binary quartic are algebraically independent, so that the
invariants of the binary quartic form a polynomial algebra in two variables. Olver,
Definition 2.41, p. 39. -/
theorem algebraicIndependent_binaryQuartic [CharZero K] :
    AlgebraicIndependent K ![binaryQuarticI K, binaryQuarticJ K] := by
  sorry

end POLY
