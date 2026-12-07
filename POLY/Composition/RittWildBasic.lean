/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Composition.CriticalValues
public import POLY.Composition.FibreProduct

/-!
# Ritt's second theorem in arbitrary characteristic: basic facts

Let `G ∘ A = H ∘ B` with `deg A = deg H = n` and `deg B = deg G = m` coprime. This file collects
facts that hold in every characteristic, used in the proof of Ritt's second theorem when the
ramification may be wild (Schinzel, §1.4, after Zannier).

* If `H' ≠ 0`, then `A' ≠ 0`: otherwise `B' = 0` as well, and `m`, `n` both vanish in the field.
* A ramification inequality: for `P' ≠ 0` and distinct values `c ∈ S`,
  `#S · deg P ≤ ∑_{c ∈ S} #P⁻¹(c) + deg P'`. In characteristic `0` it is the Riemann–Hurwitz
  formula with `≤`; in characteristic `p` it remains valid because a root of `P - c` of
  multiplicity `e` is a root of `P'` of multiplicity at least `e - 1`.
* A consequence in the spirit of the Mason–Stothers theorem: if `A' ≠ 0`, then `A - y` can have
  all root multiplicities divisible by some `k ≥ 2` for at most one value `y`.

## Main results

* `POLY.Polynomial.derivative_ne_zero_of_comp_eq`
* `POLY.Polynomial.card_mul_natDegree_le`
* `POLY.Polynomial.eq_of_dvd_rootMultiplicity`

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), §1.4, pp. 27–49.
-/

public section

open Polynomial

namespace POLY

/-- If `n ∣ r a` with `n > 0`, then `n / gcd(n, r)` divides `a`. -/
theorem div_gcd_dvd_of_dvd_mul {n r a : ℕ} (hn : 0 < n) (h : n ∣ r * a) :
    n / Nat.gcd n r ∣ a := by
  have hg : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_left r hn
  have h1 : n / Nat.gcd n r ∣ r / Nat.gcd n r * a := by
    refine Nat.dvd_of_mul_dvd_mul_right hg ?_
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n r), mul_right_comm,
      Nat.div_mul_cancel (Nat.gcd_dvd_right n r)]
    exact h
  exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left h1

namespace Polynomial

variable {L : Type*} [Field L]

/-- If `P' = 0`, then `deg P = 0` in the field. -/
theorem natCast_natDegree_eq_zero_of_derivative_eq_zero {P : L[X]} (hP : derivative P = 0) :
    (P.natDegree : L) = 0 := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · rw [h0, Nat.cast_zero]
  have h := congrArg (fun q : L[X] ↦ q.coeff (P.natDegree - 1)) hP
  simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel hpos] at h
  rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel] at h
  exact (mul_eq_zero.1 h).resolve_left (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hpos))

/-- **Separability of the right factors.** If `G ∘ A = H ∘ B` with `deg A`, `deg B` coprime,
`B` nonconstant and `H' ≠ 0`, then `A' ≠ 0`. Otherwise `(H ∘ B)' = H'(B) B' = 0` forces
`B' = 0`, so both `deg A` and `deg B` vanish in the field, which contradicts coprimality. -/
theorem derivative_ne_zero_of_comp_eq {G A H B : L[X]} (hB : 0 < B.natDegree)
    (hcop : Nat.Coprime A.natDegree B.natDegree) (hH' : derivative H ≠ 0)
    (hcomp : G.comp A = H.comp B) : derivative A ≠ 0 := by
  intro hA'
  have h1 : derivative B * (derivative H).comp B = 0 := by
    rw [← derivative_comp, ← hcomp, derivative_comp, hA', zero_mul]
  have hHB : (derivative H).comp B ≠ 0 := by
    rw [Ne, comp_eq_zero_iff, not_or, not_and_or]
    exact ⟨hH', Or.inr fun h ↦ by rw [h, natDegree_C] at hB; exact lt_irrefl 0 hB⟩
  have hB' : derivative B = 0 := (mul_eq_zero.1 h1).resolve_right hHB
  have hn := natCast_natDegree_eq_zero_of_derivative_eq_zero hA'
  have hm := natCast_natDegree_eq_zero_of_derivative_eq_zero hB'
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have := congrArg (Int.cast : ℤ → L) hab
  push_cast at this
  rw [hn, hm, mul_zero, mul_zero, add_zero] at this
  exact zero_ne_one this

/-- The multiplicities of the roots of `P ≠ 0` at the points of any finite set add up to at most
the degree of `P`. -/
theorem sum_rootMultiplicity_le_natDegree [DecidableEq L] {P : L[X]} (T : Finset L) :
    ∑ t ∈ T, P.rootMultiplicity t ≤ P.natDegree := by
  simp only [← count_roots]
  calc ∑ t ∈ T, P.roots.count t ≤ ∑ t ∈ T ∪ P.roots.toFinset, P.roots.count t :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ t ∈ P.roots.toFinset, P.roots.count t := by
        refine (Finset.sum_subset Finset.subset_union_right fun t _ ht ↦ ?_).symm
        rw [Multiset.count_eq_zero]
        exact fun h ↦ ht (Multiset.mem_toFinset.2 h)
    _ = Multiset.card P.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ P.natDegree := card_roots' P

/-- **The ramification inequality.** Over an algebraically closed field, if `P' ≠ 0` and `S` is
a finite set of values, then `#S · deg P ≤ ∑_{c ∈ S} #P⁻¹(c) + deg P'`: each root of `P - c` of
multiplicity `e` is a root of `P'` of multiplicity at least `e - 1`, in every characteristic. -/
theorem card_mul_natDegree_le [IsAlgClosed L] [DecidableEq L] {P : L[X]}
    (hP' : derivative P ≠ 0) (S : Finset L) :
    S.card * P.natDegree ≤
      ∑ c ∈ S, (P - C c).roots.toFinset.card + (derivative P).natDegree := by
  have hP : 0 < P.natDegree := Nat.pos_of_ne_zero fun h ↦
    hP' (by rw [eq_C_of_natDegree_eq_zero h, derivative_C])
  have hdisj : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' →
      Disjoint (P - C c).roots.toFinset (P - C c').roots.toFinset :=
    fun c _ c' _ hcc' ↦ Finset.disjoint_left.2 fun t h h' ↦ hcc' (by
      rw [Multiset.mem_toFinset, mem_roots (sub_C_ne_zero_of_natDegree_pos hP c), IsRoot,
        eval_sub, eval_C, sub_eq_zero] at h
      rw [Multiset.mem_toFinset, mem_roots (sub_C_ne_zero_of_natDegree_pos hP c'), IsRoot,
        eval_sub, eval_C, sub_eq_zero] at h'
      rw [← h, h'])
  have hterm : ∀ c, P.natDegree ≤ (P - C c).roots.toFinset.card +
      ∑ t ∈ (P - C c).roots.toFinset, (derivative P).rootMultiplicity t := fun c ↦ by
    have hd : derivative (P - C c) = derivative P := by
      rw [derivative_sub, derivative_C, sub_zero]
    calc P.natDegree = ∑ t ∈ (P - C c).roots.toFinset, (P - C c).rootMultiplicity t := by
          rw [sum_rootMultiplicity_eq_natDegree, natDegree_sub_C]
      _ ≤ ∑ t ∈ (P - C c).roots.toFinset, (1 + (derivative P).rootMultiplicity t) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (P - C c) t
            (by rwa [hd])
          rw [hd] at this
          omega
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  calc S.card * P.natDegree = ∑ c ∈ S, P.natDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ S, ((P - C c).roots.toFinset.card +
          ∑ t ∈ (P - C c).roots.toFinset, (derivative P).rootMultiplicity t) :=
        Finset.sum_le_sum fun c _ ↦ hterm c
    _ = ∑ c ∈ S, (P - C c).roots.toFinset.card +
          ∑ t ∈ S.biUnion fun c ↦ (P - C c).roots.toFinset,
            (derivative P).rootMultiplicity t := by
        rw [Finset.sum_add_distrib, Finset.sum_biUnion hdisj]
    _ ≤ _ := Nat.add_le_add_left (sum_rootMultiplicity_le_natDegree _) _

/-- If all roots of `F` have multiplicity divisible by `k`, then `k · #roots ≤ deg F`. -/
theorem mul_card_roots_le_of_dvd [IsAlgClosed L] [DecidableEq L] {F : L[X]}
    {k : ℕ} (h : ∀ t ∈ F.roots.toFinset, k ∣ F.rootMultiplicity t) :
    k * F.roots.toFinset.card ≤ F.natDegree := by
  rw [← sum_rootMultiplicity_eq_natDegree, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun t ht ↦ Nat.le_of_dvd ?_ (h t ht)
  rw [← count_roots]
  exact Multiset.count_pos.2 (Multiset.mem_toFinset.1 ht)

/-- **At most one fibre of `A` is a proper power.** If `A' ≠ 0`, and for `y₁`, `y₂` all roots
of `A - y₁` have multiplicity divisible by `k₁ ≥ 2` and all roots of `A - y₂` have multiplicity
divisible by `k₂ ≥ 2`, then `y₁ = y₂`. Otherwise both fibres have at most `deg A / 2` points,
and the ramification inequality `2 deg A ≤ #A⁻¹(y₁) + #A⁻¹(y₂) + deg A'` fails. -/
theorem eq_of_dvd_rootMultiplicity [IsAlgClosed L] [DecidableEq L] {A : L[X]}
    (hA' : derivative A ≠ 0) {y₁ y₂ : L} {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (h₁ : ∀ t ∈ (A - C y₁).roots.toFinset, k₁ ∣ (A - C y₁).rootMultiplicity t)
    (h₂ : ∀ t ∈ (A - C y₂).roots.toFinset, k₂ ∣ (A - C y₂).rootMultiplicity t) : y₁ = y₂ := by
  by_contra hne
  have hA : 0 < A.natDegree := Nat.pos_of_ne_zero fun h ↦
    hA' (by rw [eq_C_of_natDegree_eq_zero h, derivative_C])
  have e₁ := mul_card_roots_le_of_dvd h₁
  have e₂ := mul_card_roots_le_of_dvd h₂
  rw [natDegree_sub_C] at e₁ e₂
  have e := card_mul_natDegree_le hA' {y₁, y₂}
  rw [Finset.card_pair hne, Finset.sum_pair hne] at e
  have hd := natDegree_derivative_lt (p := A) hA.ne'
  have f₁ : 2 * (A - C y₁).roots.toFinset.card ≤ k₁ * (A - C y₁).roots.toFinset.card :=
    Nat.mul_le_mul_right _ hk₁
  have f₂ : 2 * (A - C y₂).roots.toFinset.card ≤ k₂ * (A - C y₂).roots.toFinset.card :=
    Nat.mul_le_mul_right _ hk₂
  omega

end Polynomial

end POLY
