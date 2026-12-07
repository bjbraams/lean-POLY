/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Regular sequences descend to direct summands

Let `S` be an `R`-algebra with an `R`-linear retraction `π : S → R` of the structure map, as the
Reynolds operator is for the invariant subring `R = S^G` of a finite group whose order is
invertible. Then every ideal `J` of `R` satisfies `J S ∩ R = J`, and a sequence of elements of `R`
which is weakly regular on `S` is weakly regular on `R`. This is the key step of the
Hochster–Eagon theorem (Benson, *Polynomial Invariants of Finite Groups*, proof of
Theorem 4.3.6, p. 51).

## Main results

* `POLY.mem_of_algebraMap_mem_map_of_retraction`: `J S ∩ R = J`.
* `POLY.isWeaklyRegular_of_retraction`: weak regularity descends from `S` to `R`.
-/

public section

open RingTheory.Sequence

namespace POLY

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (π : S →ₗ[R] R)

/-- If the structure map `R → S` has an `R`-linear retraction, then `J S ∩ R = J` for every ideal
`J` of `R`. -/
theorem mem_of_algebraMap_mem_map_of_retraction (hπ : ∀ r, π (algebraMap R S r) = r)
    {J : Ideal R} {x : R} (hx : algebraMap R S x ∈ J.map (algebraMap R S)) : x ∈ J := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hx
  rw [← hπ x, ← hfg, map_sum]
  refine J.sum_mem fun k _ ↦ ?_
  obtain ⟨j, hj, hjg⟩ := (g k).2
  rw [smul_eq_mul, ← hjg, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact J.mul_mem_right _ hj

/-- **Regular sequences descend to direct summands.** If the structure map `R → S` has an
`R`-linear retraction, then a sequence of elements of `R` whose image is weakly regular on `S` is
weakly regular on `R`. -/
theorem isWeaklyRegular_of_retraction (hπ : ∀ r, π (algebraMap R S r) = r) {rs : List R}
    (hS : IsWeaklyRegular S (rs.map (algebraMap R S))) : IsWeaklyRegular R rs := by
  refine (isWeaklyRegular_iff _ _).2 fun i hi ↦ ?_
  have h := hS.regular_mod_prev i (by simpa using hi)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at h ⊢
  simp only [smul_eq_mul, Ideal.mul_top] at h ⊢
  rw [← List.map_take, ← Ideal.map_ofList, List.getElem_map] at h
  intro x hx
  exact mem_of_algebraMap_mem_map_of_retraction π hπ
    (h _ (by rw [← map_mul]; exact Ideal.mem_map_of_mem _ hx))

end POLY
