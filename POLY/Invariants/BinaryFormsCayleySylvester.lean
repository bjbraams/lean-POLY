/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import POLY.Invariants.BinaryFormsDerivation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.Sl2.Centralizer

/-!
# The dimension of the invariants of binary forms

On the space `V_k` of polynomials of degree `k` in the coefficients of the binary form of degree
`d`, the raising, lowering and weight derivations `Ω`, `Δ`, `H` form an `sl₂` triple. The
invariants of degree `k` are the vectors of weight `0` killed by `Ω` (a vector killed by `H` and
`Ω` is killed by `Δ`), and since `Ω` maps the weight-`0` space onto the weight-`2` space, their
number is `dim V_k(0) - dim V_k(2)` (Sturmfels, *Algorithms in Invariant Theory*, §4.2). The
weight spaces are spanned by monomials, and the monomial `∏ₑ aₑ^{sₑ}` of degree `k` has weight
`d k - 2 N(s)` with `N(s) = ∑ₑ sₑ i(e)`, `i(e)` the exponent of `y` in `xᵉ`.

The `sl₂` theory is TauCeti's: `IsSl2Triple.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f` and
`IsSl2Triple.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two`
(`TauCeti.Algebra.Lie.Sl2.Centralizer`).

## Main results

* `POLY.finrank_binaryInvariantsOfDegree_add`: `dim (invariants of degree k) + dim V_k(2) =
  dim V_k(0)`.
* `POLY.finrank_eigenspace_binaryWeightOfDegree`: the weight spaces are counted by monomials.
-/

public section

open MvPolynomial Module

namespace POLY

/-! ### `sl₂` triples of endomorphisms -/

section Sl2

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  {h e f : Module.End K M}

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

omit [CharZero K] in
private theorem toEnd_endomorphism (x : Module.End K M) :
    LieModule.toEnd K (Module.End K M) M x = x := by
  ext
  simp

omit [CharZero K] in
private theorem isSl2Triple_of (h0 : h ≠ 0) (hef : e * f - f * e = h)
    (hhe : h * e - e * h = 2 • e) (hhf : h * f - f * h = -(2 • f)) : IsSl2Triple h e f :=
  ⟨h0, by rw [Ring.lie_def, hef], by rw [Ring.lie_def, hhe], by rw [Ring.lie_def, hhf]⟩

private theorem eq_zero_of_two_nsmul_eq_zero {x : Module.End K M} (hx : 2 • x = 0) : x = 0 :=
  (smul_eq_zero.1 ((Nat.cast_smul_eq_nsmul K 2 x).trans hx)).resolve_left (by norm_num)

/-- In characteristic zero, for endomorphisms `h`, `e`, `f` of a finite-dimensional space with the
`sl₂` commutation relations, a vector killed by `h` and `e` is killed by `f`. -/
theorem ker_inf_ker_le_ker_of_sl2 [FiniteDimensional K M] (hef : e * f - f * e = h)
    (hhe : h * e - e * h = 2 • e) (hhf : h * f - f * h = -(2 • f)) :
    LinearMap.ker h ⊓ LinearMap.ker e ≤ LinearMap.ker f := by
  by_cases h0 : h = 0
  · subst h0
    have : f = 0 := eq_zero_of_two_nsmul_eq_zero (neg_eq_zero.1 (by rw [← hhf]; simp))
    simp [this]
  · have := (isSl2Triple_of h0 hef hhe hhf).ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f
      (K := K) (M := M)
    convert this using 3 <;> rfl

/-- In characteristic zero, for endomorphisms `h`, `e`, `f` of a finite-dimensional space with the
`sl₂` commutation relations, the vectors of weight `0` killed by `e` form a space of dimension
`dim M(0) - dim M(2)`. -/
theorem finrank_ker_inf_eigenspace_zero_add_of_sl2 [FiniteDimensional K M]
    (hef : e * f - f * e = h) (hhe : h * e - e * h = 2 • e) (hhf : h * f - f * h = -(2 • f)) :
    finrank K (LinearMap.ker e ⊓ h.eigenspace 0 : Submodule K M) + finrank K (h.eigenspace 2) =
      finrank K (h.eigenspace 0) := by
  by_cases h0 : h = 0
  · subst h0
    have he : e = 0 := eq_zero_of_two_nsmul_eq_zero (by rw [← hhe]; simp)
    have h2 : (0 : Module.End K M).eigenspace 2 = ⊥ := by
      ext x
      simp [eq_comm (a := (0 : M))]
    rw [he, h2, LinearMap.ker_zero, top_inf_eq, finrank_bot, add_zero]
  · have hμ (n : ℕ) : (0 : K) + 2 ≠ -n := by
      intro hn
      have : ((n + 2 : ℕ) : K) = 0 := by
        push_cast
        linear_combination hn
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
    have t := isSl2Triple_of h0 hef hhe hhf
    have := t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two (M := M) hμ
    rw [zero_add] at this
    convert this using 5 <;> rfl

end Sl2

/-! ### The triple on the polynomials of degree `k` -/

variable (K : Type*) [Field K] (d k : ℕ)

/-- The polynomials of degree `k` in the coefficients form a finite-dimensional space. -/
instance : Module.Finite K (homogeneousSubmodule (FormIndex 2 d) K k) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (FormIndex 2 d) K k)

/-- The invariants of degree `k` form a finite-dimensional space. -/
instance : Module.Finite K (binaryInvariantsOfDegree K d k) :=
  Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective _)

/-- The weight derivation preserves degrees. -/
theorem binaryWeight_mem_homogeneousSubmodule {φ : MvPolynomial (FormIndex 2 d) K}
    (hφ : φ ∈ homogeneousSubmodule (FormIndex 2 d) K k) :
    binaryWeight K d φ ∈ homogeneousSubmodule (FormIndex 2 d) K k := by
  rw [← lie_binaryRaise_binaryLower, Derivation.commutator_apply]
  exact sub_mem
    (binaryRaise_mem_homogeneousSubmodule K d (binaryLower_mem_homogeneousSubmodule K d hφ))
    (binaryLower_mem_homogeneousSubmodule K d (binaryRaise_mem_homogeneousSubmodule K d hφ))

/-- The raising derivation on the polynomials of degree `k`. -/
noncomputable def binaryRaiseOfDegree : Module.End K (homogeneousSubmodule (FormIndex 2 d) K k) :=
  (binaryRaise K d).toLinearMap.restrict fun _ hφ ↦ binaryRaise_mem_homogeneousSubmodule K d hφ

/-- The lowering derivation on the polynomials of degree `k`. -/
noncomputable def binaryLowerOfDegree : Module.End K (homogeneousSubmodule (FormIndex 2 d) K k) :=
  (binaryLower K d).toLinearMap.restrict fun _ hφ ↦ binaryLower_mem_homogeneousSubmodule K d hφ

/-- The weight derivation on the polynomials of degree `k`. -/
noncomputable def binaryWeightOfDegree : Module.End K (homogeneousSubmodule (FormIndex 2 d) K k) :=
  (binaryWeight K d).toLinearMap.restrict fun _ hφ ↦ binaryWeight_mem_homogeneousSubmodule K d k hφ

variable {K d k} in
/-- The raising derivation on the polynomials of degree `k`, applied. -/
@[simp]
theorem coe_binaryRaiseOfDegree_apply (v : homogeneousSubmodule (FormIndex 2 d) K k) :
    (binaryRaiseOfDegree K d k v : MvPolynomial (FormIndex 2 d) K) = binaryRaise K d v :=
  (rfl)

variable {K d k} in
/-- The lowering derivation on the polynomials of degree `k`, applied. -/
@[simp]
theorem coe_binaryLowerOfDegree_apply (v : homogeneousSubmodule (FormIndex 2 d) K k) :
    (binaryLowerOfDegree K d k v : MvPolynomial (FormIndex 2 d) K) = binaryLower K d v :=
  (rfl)

variable {K d k} in
/-- The weight derivation on the polynomials of degree `k`, applied. -/
@[simp]
theorem coe_binaryWeightOfDegree_apply (v : homogeneousSubmodule (FormIndex 2 d) K k) :
    (binaryWeightOfDegree K d k v : MvPolynomial (FormIndex 2 d) K) = binaryWeight K d v :=
  (rfl)

/-- The relation `Ω Δ - Δ Ω = H` on the polynomials of degree `k`. -/
theorem binaryRaiseOfDegree_mul_sub :
    binaryRaiseOfDegree K d k * binaryLowerOfDegree K d k -
      binaryLowerOfDegree K d k * binaryRaiseOfDegree K d k = binaryWeightOfDegree K d k := by
  ext v : 2
  simp [← lie_binaryRaise_binaryLower, Derivation.commutator_apply]

/-- The relation `H Ω - Ω H = 2 Ω` on the polynomials of degree `k`. -/
theorem binaryWeightOfDegree_mul_sub_raise :
    binaryWeightOfDegree K d k * binaryRaiseOfDegree K d k -
      binaryRaiseOfDegree K d k * binaryWeightOfDegree K d k = 2 • binaryRaiseOfDegree K d k := by
  ext v : 2
  have := congrArg (fun D ↦ D (v : MvPolynomial (FormIndex 2 d) K))
    (lie_binaryWeight_binaryRaise K d)
  simpa [Derivation.commutator_apply] using this

/-- The relation `H Δ - Δ H = -2 Δ` on the polynomials of degree `k`. -/
theorem binaryWeightOfDegree_mul_sub_lower :
    binaryWeightOfDegree K d k * binaryLowerOfDegree K d k -
      binaryLowerOfDegree K d k * binaryWeightOfDegree K d k =
        -(2 • binaryLowerOfDegree K d k) := by
  ext v : 2
  have := congrArg (fun D ↦ D (v : MvPolynomial (FormIndex 2 d) K))
    (lie_binaryWeight_binaryLower K d)
  simpa [Derivation.commutator_apply] using this

/-- The invariants of degree `k` are the polynomials of degree `k` and weight `0` killed by the
raising derivation. -/
theorem binaryInvariantsOfDegree_eq_map [CharZero K] :
    binaryInvariantsOfDegree K d k =
      (LinearMap.ker (binaryRaiseOfDegree K d k) ⊓
        Module.End.eigenspace (binaryWeightOfDegree K d k) 0).map
          (homogeneousSubmodule (FormIndex 2 d) K k).subtype := by
  ext P
  simp only [Submodule.mem_inf, Subalgebra.mem_toSubmodule, mem_formInvariants_two_iff,
    Submodule.mem_map, Submodule.subtype_apply, Module.End.eigenspace_zero, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hR, hL⟩, hP⟩
    refine ⟨⟨P, hP⟩, ⟨Subtype.ext hR, Subtype.ext ?_⟩, rfl⟩
    simp [← lie_binaryRaise_binaryLower, Derivation.commutator_apply, hR, hL]
  · rintro ⟨v, ⟨hR, hW⟩, rfl⟩
    have hL := ker_inf_ker_le_ker_of_sl2 (binaryRaiseOfDegree_mul_sub K d k)
      (binaryWeightOfDegree_mul_sub_raise K d k) (binaryWeightOfDegree_mul_sub_lower K d k)
      (Submodule.mem_inf.2 ⟨hW, hR⟩)
    rw [LinearMap.mem_ker] at hL
    exact ⟨⟨congrArg Subtype.val hR, congrArg Subtype.val hL⟩, v.2⟩

/-- **The dimension of the invariants of degree `k`**:
`dim (invariants of degree k) + dim V_k(2) = dim V_k(0)`. -/
theorem finrank_binaryInvariantsOfDegree_add [CharZero K] :
    finrank K (binaryInvariantsOfDegree K d k) +
        finrank K (Module.End.eigenspace (binaryWeightOfDegree K d k) 2) =
      finrank K (Module.End.eigenspace (binaryWeightOfDegree K d k) 0) := by
  rw [binaryInvariantsOfDegree_eq_map, Submodule.finrank_map_subtype_eq]
  exact finrank_ker_inf_eigenspace_zero_add_of_sl2 (binaryRaiseOfDegree_mul_sub K d k)
    (binaryWeightOfDegree_mul_sub_raise K d k) (binaryWeightOfDegree_mul_sub_lower K d k)

/-! ### The weight spaces -/

/-- The sum `N(s) = ∑ₑ sₑ i(e)` of the exponents of `y` over a monomial in the coefficients. -/
def binaryIndexSum (s : FormIndex 2 d →₀ ℕ) : ℕ :=
  s.sum fun e n ↦ n * e.1 1

/-- The defining formula of `POLY.binaryIndexSum`. -/
theorem binaryIndexSum_def (s : FormIndex 2 d →₀ ℕ) :
    binaryIndexSum d s = s.sum fun e n ↦ n * e.1 1 :=
  (rfl)

/-- The weight of a monomial `s` in the coefficients is `d deg s - 2 N(s)`. -/
theorem binaryWeightOf_eq (s : FormIndex 2 d →₀ ℕ) :
    binaryWeightOf d s = d * s.degree - 2 * binaryIndexSum d s := by
  rw [binaryWeightOf_def, binaryIndexSum, Finsupp.degree_apply, Finsupp.sum, Finsupp.sum]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- A polynomial lies in the `μ`-eigenspace of the weight derivation on the polynomials of degree
`k` exactly when it is supported on the monomials of degree `k` and weight `μ`. -/
theorem map_eigenspace_binaryWeightOfDegree [CharZero K] (μ : ℤ) :
    (Module.End.eigenspace (binaryWeightOfDegree K d k) (μ : K)).map
        (homogeneousSubmodule (FormIndex 2 d) K k).subtype =
      restrictSupport K {s | s.degree = k ∧ binaryWeightOf d s = μ} := by
  have key (p : MvPolynomial (FormIndex 2 d) K) : p ∈ homogeneousSubmodule (FormIndex 2 d) K k ↔
      ↑p.support ⊆ {s : FormIndex 2 d →₀ ℕ | s.degree = k} := by
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.mem_supported]
    rfl
  ext P
  simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff, Submodule.subtype_apply,
    mem_restrictSupport_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩ s hs
    refine ⟨(key _).1 v.2 hs, ?_⟩
    have := congrArg (fun p ↦ p.coeff s) (congrArg Subtype.val hv)
    simp only [coe_binaryWeightOfDegree_apply, coeff_binaryWeight, Submodule.coe_smul,
      coeff_smul, smul_eq_mul] at this
    exact_mod_cast mul_right_cancel₀ (mem_support_iff.1 hs) this
  · intro hP
    have hdeg : P ∈ homogeneousSubmodule (FormIndex 2 d) K k :=
      (key P).2 fun s hs ↦ (hP hs).1
    refine ⟨⟨P, hdeg⟩, Subtype.ext ?_, rfl⟩
    ext s
    simp only [coe_binaryWeightOfDegree_apply, coeff_binaryWeight, Submodule.coe_smul,
      coeff_smul, smul_eq_mul]
    by_cases hs : s ∈ P.support
    · rw [(hP hs).2]
    · rw [notMem_support_iff.1 hs, mul_zero, mul_zero]

/-- **The weight spaces.** The `μ`-eigenspace of the weight derivation on the polynomials of degree
`k` has a basis of the monomials of degree `k` and weight `μ`. -/
theorem finrank_eigenspace_binaryWeightOfDegree [CharZero K] (μ : ℤ) :
    finrank K (Module.End.eigenspace (binaryWeightOfDegree K d k) (μ : K)) =
      ((Finset.univ.finsuppAntidiag k).filter fun s ↦ binaryWeightOf d s = μ).card := by
  rw [← Submodule.finrank_map_subtype_eq, map_eigenspace_binaryWeightOfDegree]
  have hS : {s : FormIndex 2 d →₀ ℕ | s.degree = k ∧ binaryWeightOf d s = μ} =
      ↑((Finset.univ.finsuppAntidiag k).filter fun s ↦ binaryWeightOf d s = μ) := by
    ext s
    simp [Finsupp.degree_eq_sum]
  rw [hS, finrank_eq_card_basis (basisRestrictSupport K _)]
  simp

/-! ### Counting monomials by partitions -/

variable {K} in
/-- The index of `x ^ (d - i) * y ^ i` for `i ≤ d`, and of `y ^ d` for `i > d`. -/
noncomputable def binaryIndexOfNat (i : ℕ) : FormIndex 2 d :=
  binaryIndex d ⟨min i d, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Every monomial is the monomial of its exponent of `y`. -/
theorem binaryIndexOfNat_apply_one (e : FormIndex 2 d) : binaryIndexOfNat d (e.1 1) = e := by
  rw [binaryIndexOfNat]
  convert binaryIndex_apply_one_eq e using 3
  exact min_eq_left e.apply_one_le

/-- The exponent of `y` of the monomial of index `i ≤ d` is `i`. -/
theorem apply_one_binaryIndexOfNat {i : ℕ} (hi : i ≤ d) : (binaryIndexOfNat d i).1 1 = i := by
  rw [binaryIndexOfNat, binaryIndex_apply_one]
  exact min_eq_left hi

/-- The degree of a monomial in the coefficients is the size of its multiset of factors. -/
theorem card_toMultiset_eq_sum (s : FormIndex 2 d →₀ ℕ) :
    Multiset.card (Finsupp.toMultiset s) = ∑ e, s e := by
  rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rfl

/-- The sum `N(s)` read off the multiset of factors of the monomial `s`. -/
theorem sum_map_toMultiset (s : FormIndex 2 d →₀ ℕ) :
    ((Finsupp.toMultiset s).map fun e ↦ e.1 1).sum = binaryIndexSum d s := by
  rw [Finsupp.toMultiset_map, Finsupp.sum_toMultiset, binaryIndexSum,
    Finsupp.sum_mapDomain_index (h := fun (a n : ℕ) ↦ n • a) (fun _ ↦ zero_smul _ _)
      (fun _ _ _ ↦ add_smul _ _ _)]
  simp [smul_eq_mul]

open Finset in
/-- **Counting monomials.** The monomials of degree `k` in the coefficients of the binary form
of degree `d` with `N(s) = n` correspond to the partitions of `n` into at most `k` parts each at
most `d`: the parts are the nonzero exponents `i(e)`, repeated `sₑ` times. -/
theorem card_filter_binaryIndexSum (n : ℕ) :
    ((univ.finsuppAntidiag k).filter fun s ↦ binaryIndexSum d s = n).card =
      boxPartitionCount k d n := by
  classical
  rw [boxPartitionCount_natCast]
  let π : FormIndex 2 d → ℕ := fun e ↦ e.1 1
  have hπ (e : FormIndex 2 d) : π e ≤ d := e.apply_one_le
  let fwd (s : FormIndex 2 d →₀ ℕ) : Multiset ℕ := ((Finsupp.toMultiset s).map π).filter (0 < ·)
  let bwd (μ : Multiset ℕ) : FormIndex 2 d →₀ ℕ := Multiset.toFinsupp
    (μ.map (binaryIndexOfNat d) + Multiset.replicate (k - Multiset.card μ) (binaryIndexOfNat d 0))
  have hsum_filter (M : Multiset ℕ) : (M.filter (0 < ·)).sum = M.sum := by
    conv_rhs => rw [← Multiset.filter_add_not (0 < ·) M]
    rw [Multiset.sum_add, Multiset.sum_eq_zero (s := M.filter fun a ↦ ¬ 0 < a) fun x hx ↦ by
      have := (Multiset.mem_filter.1 hx).2
      omega, add_zero]
  have hcard (s : FormIndex 2 d →₀ ℕ) (hs : s ∈ (univ.finsuppAntidiag k).filter
      fun s ↦ binaryIndexSum d s = n) : Multiset.card (Finsupp.toMultiset s) = k := by
    rw [card_toMultiset_eq_sum]
    exact (mem_finsuppAntidiag.1 (mem_filter.1 hs).1).1
  have hidx (μ : Multiset ℕ) (hμ : ∀ i ∈ μ, i ≤ d) : (μ.map (binaryIndexOfNat d)).map π = μ := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id μ]
    exact Multiset.map_congr rfl fun i hi ↦ apply_one_binaryIndexOfNat d (hμ i hi)
  refine card_bij' (fun s hs ↦ ⟨fwd s, fun hi ↦ (Multiset.mem_filter.1 hi).2, ?_⟩)
    (fun μ _ ↦ bwd μ.parts) ?_ ?_ ?_ ?_
  · rw [hsum_filter, sum_map_toMultiset]
    exact (mem_filter.1 hs).2
  · intro s hs
    refine mem_filter.2 ⟨mem_univ _, ?_, fun i hi ↦ ?_⟩
    · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
        ((Multiset.card_map _ _).trans (hcard s hs)).le
    · obtain ⟨e, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_filter hi)
      exact hπ e
  · intro μ hμ
    obtain ⟨hk, hd⟩ := (mem_filter.1 hμ).2
    have hM : Finsupp.toMultiset (bwd μ.parts) = μ.parts.map (binaryIndexOfNat d) +
        Multiset.replicate (k - Multiset.card μ.parts) (binaryIndexOfNat d 0) :=
      Multiset.toFinsupp_toMultiset _
    refine mem_filter.2 ⟨mem_finsuppAntidiag.2 ⟨?_, subset_univ _⟩, ?_⟩
    · rw [← card_toMultiset_eq_sum, hM]
      simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
      omega
    · rw [← sum_map_toMultiset, hM, Multiset.map_add, hidx _ hd, Multiset.map_replicate,
        apply_one_binaryIndexOfNat d (Nat.zero_le d), Multiset.sum_add, μ.parts_sum,
        Multiset.sum_replicate, smul_zero, add_zero]
  · intro s hs
    simp only [bwd, fwd]
    rw [Multiset.toFinsupp_eq_iff]
    have hM : Finsupp.toMultiset s = ((Finsupp.toMultiset s).map π).map (binaryIndexOfNat d) := by
      rw [Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id (Finsupp.toMultiset s)]
      exact Multiset.map_congr rfl fun e _ ↦ (binaryIndexOfNat_apply_one d e).symm
    have hZ : ((Finsupp.toMultiset s).map π).filter (fun i ↦ ¬ 0 < i) = Multiset.replicate
        (k - Multiset.card (((Finsupp.toMultiset s).map π).filter (0 < ·))) 0 := by
      rw [Multiset.eq_replicate]
      refine ⟨?_, fun i hi ↦ by have := (Multiset.mem_filter.1 hi).2; omega⟩
      have := congrArg Multiset.card
        (Multiset.filter_add_not (0 < ·) ((Finsupp.toMultiset s).map π))
      rw [Multiset.card_add, Multiset.card_map, hcard s hs] at this
      omega
    conv_rhs => rw [hM, ← Multiset.filter_add_not (0 < ·) ((Finsupp.toMultiset s).map π), hZ,
      Multiset.map_add, Multiset.map_replicate]
  · intro μ hμ
    obtain ⟨-, hd⟩ := (mem_filter.1 hμ).2
    ext1
    have hM : Finsupp.toMultiset (bwd μ.parts) = μ.parts.map (binaryIndexOfNat d) +
        Multiset.replicate (k - Multiset.card μ.parts) (binaryIndexOfNat d 0) :=
      Multiset.toFinsupp_toMultiset _
    have h0 : π (binaryIndexOfNat d 0) = 0 := apply_one_binaryIndexOfNat d (Nat.zero_le d)
    simp only [fwd]
    rw [hM, Multiset.map_add, hidx _ hd, Multiset.map_replicate, h0, Multiset.filter_add,
      Multiset.filter_eq_self.2 fun i hi ↦ μ.parts_pos hi,
      Multiset.filter_eq_nil.2 fun i hi ↦ by rw [Multiset.eq_of_mem_replicate hi]; omega,
      add_zero]

/-- On monomials of degree `k`, the weight is `d k - 2 N(s)`. -/
theorem card_filter_binaryWeightOf (μ : ℤ) :
    ((Finset.univ.finsuppAntidiag k).filter fun s ↦ binaryWeightOf d s = μ).card =
      ((Finset.univ.finsuppAntidiag k).filter fun s ↦
        ((d * k : ℕ) : ℤ) - 2 * binaryIndexSum d s = μ).card := by
  congr 1
  refine Finset.filter_congr fun s hs ↦ ?_
  have hk : s.degree = k := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.1 hs).1
  rw [binaryWeightOf_eq, hk]
  push_cast
  rfl

/-- **The Cayley–Sylvester formula**, in the form proved here: over a field of characteristic
`0`, the invariants of degree `k` of binary forms of degree `d` form a space of dimension
`p(k, d; dk/2) - p(k, d; dk/2 - 1)` when `dk` is even, and `0` when `dk` is odd. -/
theorem finrank_binaryInvariantsOfDegree [CharZero K] :
    (finrank K (binaryInvariantsOfDegree K d k) : ℤ) =
      if Even (d * k) then
        (boxPartitionCount k d (d * k / 2 : ℕ) : ℤ) - boxPartitionCount k d ((d * k / 2 : ℕ) - 1)
      else 0 := by
  have h := finrank_binaryInvariantsOfDegree_add K d k
  have h0 := finrank_eigenspace_binaryWeightOfDegree K d k 0
  have h2 := finrank_eigenspace_binaryWeightOfDegree K d k 2
  rw [Int.cast_zero] at h0
  rw [Int.cast_ofNat] at h2
  rw [h0, h2, card_filter_binaryWeightOf, card_filter_binaryWeightOf] at h
  obtain ⟨P, hP⟩ : ∃ P, d * k = P := ⟨_, rfl⟩
  rw [hP] at h ⊢
  split_ifs with he
  · obtain ⟨m, rfl⟩ := he
    have hm : (m + m) / 2 = m := by omega
    rw [hm]
    have c0 : ((Finset.univ.finsuppAntidiag k).filter fun s ↦
        (((m + m : ℕ) : ℤ) - 2 * binaryIndexSum d s = 0)) =
        (Finset.univ.finsuppAntidiag k).filter fun s ↦ binaryIndexSum d s = m :=
      Finset.filter_congr fun s _ ↦ by omega
    rw [c0, card_filter_binaryIndexSum] at h
    rcases m with _ | m
    · have c2 : ((Finset.univ.finsuppAntidiag k).filter fun s ↦
          (((0 + 0 : ℕ) : ℤ) - 2 * binaryIndexSum d s = 2)) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun s _ ↦ by omega
      rw [c2, Finset.card_empty, add_zero] at h
      simp [h, boxPartitionCount_of_neg (by norm_num : (-1 : ℤ) < 0)]
    · have c2 : ((Finset.univ.finsuppAntidiag k).filter fun s ↦
          (((m + 1 + (m + 1) : ℕ) : ℤ) - 2 * binaryIndexSum d s = 2)) =
          (Finset.univ.finsuppAntidiag k).filter fun s ↦ binaryIndexSum d s = m :=
        Finset.filter_congr fun s _ ↦ by omega
      rw [c2, card_filter_binaryIndexSum] at h
      have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by push_cast; ring
      rw [this]
      omega
  · have c0 : ((Finset.univ.finsuppAntidiag k).filter fun s ↦
        ((P : ℤ) - 2 * binaryIndexSum d s = 0)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun s _ hs ↦ he ⟨binaryIndexSum d s, by omega⟩
    rw [c0, Finset.card_empty] at h
    omega

end POLY
