/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import POLY.Symmetric.VarSeq

import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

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
integer polynomials in the other family; these relations are TauCeti's
`TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm`.

Surjectivity fails over commutative semirings: over `ℕ` in two variables, `e₂ = h₁² - h₂` is not
an `ℕ`-linear combination of `h₁²` and `h₂`.

## Main definitions

* `POLY.MvPolynomial.hsymmAlgHom σ R n`: the homomorphism `R[y₁, …, yₙ] → R[x]^{S_N}`,
  `y_{i+1} ↦ h_{i+1}`.
* `POLY.MvPolynomial.hsymmAlgEquiv σ R hn`: the isomorphism for `N = n`.
* `POLY.MvPolynomial.esymmOfHsymm n R k`: `e_k` written as a polynomial in `y₁, …, yₙ` with
  `yᵣ` standing for `hᵣ`, by the relations above.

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

section Recursion

variable {n : ℕ}

/-- The elementary symmetric polynomials written through the complete homogeneous ones, as
elements of `R[y₁, …, yₙ]` with `yᵣ` standing for `hᵣ`: `E₀ = 1` and
`E_{k+1} = -(-1)^{k+1} ∑_{r=0}^{k} y_{r+1} (-1)^{k-r} E_{k-r}`, the recursion
`∑_{r=0}^{m} hᵣ (-1)^{m-r} e_{m-r} = 0` (`m ≥ 1`) solved for `eₘ`, with `yᵣ = 0` for `r > n`. -/
noncomputable def esymmOfHsymm (n : ℕ) (R : Type*) [CommRing R] : ℕ → MvPolynomial (Fin n) R
  | 0 => 1
  | k + 1 => -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r))
decreasing_by omega

/-- `E₀ = 1`. -/
@[simp]
theorem esymmOfHsymm_zero : esymmOfHsymm n R 0 = 1 := by
  rw [esymmOfHsymm]

/-- The recursion defining `POLY.MvPolynomial.esymmOfHsymm`. -/
theorem esymmOfHsymm_succ (k : ℕ) :
    esymmOfHsymm n R (k + 1) = -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r)) := by
  rw [esymmOfHsymm]

/-- Two sequences with the same initial term that satisfy the recursion
`x_{k+1} = -(-1)^{k+1} ∑_{r=0}^{k} u_{r+1} (-1)^{k-r} x_{k-r}` for `k < N` agree up to `N`. -/
theorem eq_of_hsymm_recursion {A : Type*} [CommRing A] {N : ℕ} {u x x' : ℕ → A}
    (h0 : x 0 = x' 0)
    (hx : ∀ k < N, x (k + 1) =
      -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1), u (r + 1) * ((-1) ^ (k - r) * x (k - r)))
    (hx' : ∀ k < N, x' (k + 1) =
      -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1), u (r + 1) * ((-1) ^ (k - r) * x' (k - r)))
    {k : ℕ} (hk : k ≤ N) : x k = x' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · exact h0
  rw [hx k hk, hx' k hk]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [ih (k - r) (by omega) (by omega)]

/-- The recursion `eₘ = -(-1)^m ∑_{r=0}^{m-1} h_{r+1} (-1)^{m-1-r} e_{m-1-r}` for `m ≥ 1`,
from `∑_{r=0}^{m} hᵣ (-1)^{m-r} e_{m-r} = 0`. -/
theorem esymm_succ_eq_sum_hsymm (k : ℕ) :
    esymm σ R (k + 1) = -(-1) ^ (k + 1) * ∑ r ∈ Finset.range (k + 1),
      hsymm σ R (r + 1) * ((-1) ^ (k - r) * esymm σ R (k - r)) := by
  have h := TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R (k + 1)
  rw [Finset.sum_range_succ', ite_eq_right k.succ_ne_zero] at h
  simp only [Nat.add_sub_add_right, hsymm_zero, one_mul, Nat.sub_zero] at h
  have hs : ((-1 : MvPolynomial σ R) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-1 : MvPolynomial σ R) ^ (k + 1) * h - esymm σ R (k + 1) * hs

/-- The image of `Eₖ` under `y_{r} ↦ h_{r}` is `eₖ`, for `k ≤ n`. -/
theorem hsymmAlgHom_esymmOfHsymm {k : ℕ} (hk : k ≤ n) :
    (hsymmAlgHom σ R n (esymmOfHsymm n R k) : MvPolynomial σ R) = esymm σ R k := by
  set F := (symmetricSubalgebra σ R).val.comp (hsymmAlgHom σ R n)
  have hF (r : ℕ) (hr : r < n) : F (varSeq n R (r + 1)) = hsymm σ R (r + 1) := by
    rw [varSeq_succ_of_lt hr]
    exact hsymmAlgHom_X (σ := σ) ⟨r, hr⟩
  refine eq_of_hsymm_recursion (u := fun r ↦ F (varSeq n R r)) (x := fun k ↦ F (esymmOfHsymm n R k))
    (by simp [F]) (fun k _ ↦ ?_) (fun k hk ↦ ?_) hk
  · rw [esymmOfHsymm_succ]
    simp [map_sum]
  · rw [esymm_succ_eq_sum_hsymm]
    refine congrArg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
    rw [hF r (by simp at hr; omega)]

/-- Following the substitution `yᵣ ↦ Eᵣ` of `R[y₁, …, yₙ]` by `yᵣ ↦ hᵣ` gives `yᵣ ↦ eᵣ`. -/
theorem hsymmAlgHom_comp_aeval_esymmOfHsymm :
    (hsymmAlgHom σ R n).comp (aeval (R := R) fun i : Fin n ↦ esymmOfHsymm n R (i + 1)) =
      esymmAlgHom σ R n := by
  refine MvPolynomial.algHom_ext fun i ↦ Subtype.ext ?_
  rw [AlgHom.comp_apply, aeval_X, hsymmAlgHom_esymmOfHsymm (by omega), esymmAlgHom_apply,
    aeval_X]

/-- The substitution `yᵣ ↦ Eᵣ` of `R[y₁, …, yₙ]` is surjective: each `y_{k+1}` is recovered
from `E_{k+1}` and the lower terms. -/
theorem aeval_esymmOfHsymm_surjective :
    Function.Surjective (aeval (R := R) fun i : Fin n ↦ esymmOfHsymm n R (i + 1)) := by
  set φ := aeval (R := R) fun i : Fin n ↦ esymmOfHsymm n R (i + 1)
  have hE (j : ℕ) (hj : j ≤ n) : esymmOfHsymm n R j ∈ φ.range := by
    rcases j with _ | j
    · simp
    · exact ⟨X ⟨j, hj⟩, by simp [φ]⟩
  have hY (k : ℕ) (hk : k ≤ n) : varSeq n R k ∈ φ.range := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | k
    · simp
    have h := esymmOfHsymm_succ (n := n) (R := R) k
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, esymmOfHsymm_zero, one_mul, mul_one] at h
    have hs : ((-1 : MvPolynomial (Fin n) R) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hk' : varSeq n R (k + 1) = -((-1) ^ (k + 1) * esymmOfHsymm n R (k + 1)) -
        ∑ r ∈ Finset.range k, varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r)) := by
      linear_combination (-1 : MvPolynomial (Fin n) R) ^ (k + 1) * h -
        (∑ r ∈ Finset.range k, varSeq n R (r + 1) * ((-1) ^ (k - r) * esymmOfHsymm n R (k - r)) +
          varSeq n R (k + 1)) * hs
    have hm1 : (-1 : MvPolynomial (Fin n) R) ∈ φ.range := neg_mem φ.range.one_mem
    rw [hk']
    refine sub_mem (neg_mem (mul_mem (pow_mem hm1 _) (hE _ hk))) (sum_mem fun r hr ↦ ?_)
    rw [Finset.mem_range] at hr
    exact mul_mem (ih _ (by omega) (by omega)) (mul_mem (pow_mem hm1 _) (hE _ (by omega)))
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  simpa [varSeq_val_add_one] using hY (i + 1) i.2

end Recursion

/-- **Algebraic independence of `h₁, …, hₙ`**: over a commutative ring `R`, if `n` is at most the
number of variables, the homomorphism `y_{i+1} ↦ h_{i+1}` from `R[y₁, …, yₙ]` to the symmetric
polynomials is injective. Macdonald, I, (2.8), p. 22. -/
theorem hsymmAlgHom_injective {n : ℕ} (hn : n ≤ Fintype.card σ) :
    Function.Injective (hsymmAlgHom σ R n) := by
  refine Function.Injective.of_comp_right ?_ aeval_esymmOfHsymm_surjective
  rw [← AlgHom.coe_comp, hsymmAlgHom_comp_aeval_esymmOfHsymm]
  exact esymmAlgHom_injective R hn

/-- **The `hₖ` generate the symmetric polynomials**: over a commutative ring `R`, if the number
of variables is at most `n`, every symmetric polynomial is a polynomial in `h₁, …, hₙ`.
Macdonald, I, (2.8), p. 22. -/
theorem hsymmAlgHom_surjective {n : ℕ} (hn : Fintype.card σ ≤ n) :
    Function.Surjective (hsymmAlgHom σ R n) := by
  refine Function.Surjective.of_comp
    (g := aeval (R := R) fun i : Fin n ↦ esymmOfHsymm n R (i + 1)) ?_
  rw [← AlgHom.coe_comp, hsymmAlgHom_comp_aeval_esymmOfHsymm]
  exact esymmAlgHom_surjective R hn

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
