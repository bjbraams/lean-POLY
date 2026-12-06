/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Symmetric polynomials as polynomials in the complete homogeneous ones

Let `R` be a commutative ring and `σ` a finite set of `N` variables. The complete homogeneous
symmetric polynomials `h₁, …, h_N` generate the `R`-algebra of symmetric polynomials and are
algebraically independent over `R` (synopsis item 6.2(c)):
`R[x₁, …, x_N]^{S_N} = R[h₁, …, h_N]`.

As in Mathlib's `MvPolynomial.esymmAlgHom`, the statement is organized around the `R`-algebra
homomorphism `POLY.MvPolynomial.hsymmAlgHom σ R n` from `R[y₁, …, yₙ]` to the symmetric
subalgebra sending `y_{i+1}` to `h_{i+1}`: it is injective for `n ≤ N` and surjective for
`N ≤ n`. The proof derives both from the fundamental theorem for the `eₖ` through the relations
`∑_{r=0}^k (-1)^r e_r h_{k-r} = 0`, which express each of `e₁, …, e_k` and `h₁, …, h_k` as
integer polynomials in the other family.

Surjectivity fails over commutative semirings: over `ℕ` in two variables, `e₂ = h₁² - h₂` is not
an `ℕ`-linear combination of `h₁²` and `h₂`.

## Main definitions

* `POLY.MvPolynomial.hsymmAlgHom σ R n`: the homomorphism `R[y₁, …, yₙ] → R[x]^{S_N}`,
  `y_{i+1} ↦ h_{i+1}`.
* `POLY.MvPolynomial.hsymmAlgEquiv σ R hn`: the isomorphism for `N = n`.

## Main results

* `POLY.MvPolynomial.hsymmAlgHom_injective`: `h₁, …, hₙ` are algebraically independent for
  `n ≤ N`.
* `POLY.MvPolynomial.hsymmAlgHom_surjective`: `h₁, …, hₙ` generate the symmetric polynomials
  for `N ≤ n`.
* `POLY.MvPolynomial.algebraicIndependent_hsymm`: algebraic independence in the language of
  `AlgebraicIndependent` (proved from injectivity).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  (2.8), p. 22, with the Remark there for finitely many variables.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable (σ R : Type*) [Fintype σ] [DecidableEq σ]

section CommSemiring

variable [CommSemiring R] (n : ℕ)

/-- The `R`-algebra homomorphism from `R[y₁, …, yₙ]` (variables indexed by `Fin n`) to the
symmetric polynomials in the variables `σ`, sending the variable `i` to the complete homogeneous
symmetric polynomial `h_{i+1}`. -/
noncomputable def hsymmAlgHom : MvPolynomial (Fin n) R →ₐ[R] symmetricSubalgebra σ R :=
  aeval fun i ↦ ⟨hsymm σ R (i + 1), hsymm_isSymmetric σ R _⟩

variable {σ R n}

/-- The underlying polynomial of `hsymmAlgHom σ R n p` is `p(h₁, …, hₙ)`. -/
theorem hsymmAlgHom_apply (p : MvPolynomial (Fin n) R) :
    (hsymmAlgHom σ R n p : MvPolynomial σ R) = aeval (fun i : Fin n ↦ hsymm σ R (i + 1)) p :=
  (Subalgebra.mvPolynomial_aeval_coe _ _ _).symm

/-- `hsymmAlgHom σ R n` sends the variable `i` to `h_{i+1}`. -/
@[simp]
theorem hsymmAlgHom_X (i : Fin n) :
    (hsymmAlgHom σ R n (X i) : MvPolynomial σ R) = hsymm σ R (i + 1) := by
  simp [hsymmAlgHom_apply]

end CommSemiring

variable {σ R} [CommRing R]

/-- **Algebraic independence of `h₁, …, hₙ`**: over a commutative ring `R`, if `n` is at most the
number of variables, the homomorphism `y_{i+1} ↦ h_{i+1}` from `R[y₁, …, yₙ]` to the symmetric
polynomials is injective. Macdonald, I, (2.8), p. 22. -/
theorem hsymmAlgHom_injective {n : ℕ} (hn : n ≤ Fintype.card σ) :
    Function.Injective (hsymmAlgHom σ R n) := by
  sorry

/-- **The `hₖ` generate the symmetric polynomials**: over a commutative ring `R`, if the number
of variables is at most `n`, every symmetric polynomial is a polynomial in `h₁, …, hₙ`.
Macdonald, I, (2.8), p. 22. -/
theorem hsymmAlgHom_surjective {n : ℕ} (hn : Fintype.card σ ≤ n) :
    Function.Surjective (hsymmAlgHom σ R n) := by
  sorry

variable (σ R) in
/-- **The fundamental theorem for the complete homogeneous symmetric polynomials**: over a
commutative ring `R`, the symmetric polynomials in `n` variables form the polynomial algebra
`R[h₁, …, hₙ]`. -/
noncomputable def hsymmAlgEquiv {n : ℕ} (hn : Fintype.card σ = n) :
    MvPolynomial (Fin n) R ≃ₐ[R] symmetricSubalgebra σ R :=
  AlgEquiv.ofBijective (hsymmAlgHom σ R n)
    ⟨hsymmAlgHom_injective hn.ge, hsymmAlgHom_surjective hn.le⟩

/-- The isomorphism `hsymmAlgEquiv` is `hsymmAlgHom`. -/
@[simp]
theorem hsymmAlgEquiv_apply {n : ℕ} (hn : Fintype.card σ = n) (p : MvPolynomial (Fin n) R) :
    hsymmAlgEquiv σ R hn p = hsymmAlgHom σ R n p :=
  (rfl)

/-- **Algebraic independence of the complete homogeneous symmetric polynomials**: over a
commutative ring, `h₁, …, hₙ` are algebraically independent whenever `n` is at most the number
of variables. -/
theorem algebraicIndependent_hsymm {n : ℕ} (hn : n ≤ Fintype.card σ) :
    AlgebraicIndependent R fun i : Fin n ↦ hsymm σ R (i + 1) := by
  intro p q hpq
  apply hsymmAlgHom_injective hn
  apply Subtype.ext
  simpa [hsymmAlgHom_apply] using hpq

end MvPolynomial

end POLY
