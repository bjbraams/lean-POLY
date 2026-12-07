/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The sequence of variables `1, y₁, …, yₙ, 0, 0, …`

Generating sets of the symmetric polynomials such as `h₁, …, hₙ` or `p₁, …, pₙ` are compared
with `e₁, …, eₙ` through recursions in which the variable `yᵣ` of `R[y₁, …, yₙ]` stands for the
`r`-th generator. This file provides the sequence `r ↦ yᵣ`, extended by `y₀ = 1` and `yᵣ = 0`
for `r > n`, with the variable `i : Fin n` playing the role of `y_{i+1}`.

## Main definitions

* `POLY.MvPolynomial.varSeq n R`: the sequence `1, y₁, …, yₙ, 0, 0, …` in `R[y₁, …, yₙ]`.
-/

public section

namespace POLY

namespace MvPolynomial

open _root_.MvPolynomial

variable (n : ℕ) (R : Type*) [CommSemiring R]

/-- The sequence `1, y₁, …, yₙ, 0, 0, …` in `R[y₁, …, yₙ]`, where the variable `i : Fin n` is
`y_{i+1}`: its term of index `0` is `1`, its term of index `r + 1` is the variable `r` for
`r < n`, and `0` otherwise. -/
noncomputable def varSeq : ℕ → MvPolynomial (Fin n) R
  | 0 => 1
  | r + 1 => if h : r < n then X ⟨r, h⟩ else 0

variable {n R}

/-- The term of index `0` of `varSeq` is `1`. -/
@[simp]
theorem varSeq_zero : varSeq n R 0 = 1 :=
  (rfl)

/-- For `r < n` the term of index `r + 1` of `varSeq` is the variable `r`. -/
theorem varSeq_succ_of_lt {r : ℕ} (h : r < n) : varSeq n R (r + 1) = X ⟨r, h⟩ :=
  dite_eq_left h

/-- For `n ≤ r` the term of index `r + 1` of `varSeq` is `0`. -/
theorem varSeq_succ_of_le {r : ℕ} (h : n ≤ r) : varSeq n R (r + 1) = 0 :=
  dite_eq_right (Nat.not_lt.mpr h)

/-- The variable `i` is the term of index `i + 1` of `varSeq`. -/
theorem varSeq_val_add_one (i : Fin n) : varSeq n R (i + 1) = X i :=
  varSeq_succ_of_lt i.2

/-- Every term of `varSeq` lies in every subalgebra containing all variables. -/
theorem varSeq_mem {S : Subalgebra R (MvPolynomial (Fin n) R)} (hS : ∀ i, X i ∈ S) (r : ℕ) :
    varSeq n R r ∈ S := by
  rcases r with _ | r
  · exact S.one_mem
  · by_cases h : r < n
    · rw [varSeq_succ_of_lt h]
      exact hS _
    · rw [varSeq_succ_of_le (Nat.not_lt.mp h)]
      exact S.zero_mem

end MvPolynomial

end POLY
