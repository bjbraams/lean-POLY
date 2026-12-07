/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.Finsupp.MonomialOrder.Weight

/-!
# Small weight vectors for finitely many monomial comparisons

Finitely many strict comparisons `a j ≺[m] b j` of a monomial order are realized by a weight
vector with positive integral entries (`MonomialOrder.exists_pos_weight_lt` in TauCeti). Here the
weight is moreover bounded: if the exponents have entries at most `K` and there are `n` variables,
the entries of the weight can be taken at most `n! (K + 1) ^ n`, independently of the number of
comparisons and of the order.

The proof is the vertex argument of linear programming. Write the comparisons, together with
positivity of the coordinates, as a system of linear inequalities `⟪aᵣ, w⟫ ≥ 1` with integer rows.
Starting from any rational solution, move along a direction orthogonal to the rows that are
tight; this keeps the solution feasible and makes a new, linearly independent row tight. When
the tight rows span, `n` linearly independent tight rows determine the solution, and Cramer's rule
expresses `|det| • w` as an integer vector of minors, which the Hadamard-type bound
`Matrix.det_le` controls.

## Main results

* `POLY.Rat.exists_dotProduct_eq_one_span_eq_top`: a feasible system of inequalities whose rows
  span has a feasible solution whose tight rows span.
* `POLY.Int.exists_dotProduct_pos_abs_le`: a small integral solution of such a system.
* `POLY.MonomialOrder.exists_small_pos_weight_lt`: finitely many comparisons of a monomial order
  are realized by a positive weight with entries at most `n! (K + 1) ^ n`.

This file uses `MonomialOrder.exists_pos_weight_lt` from TauCeti.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §3.2 and Corollary 3.2b
  (vertices of polyhedra and the size of their coordinates).
-/

public section

namespace POLY

open Matrix Module Submodule

namespace Rat

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- One step of the vertex argument: if the tight rows of a feasible solution do not span, there
is another feasible solution whose tight rows span a strictly larger subspace. -/
theorem exists_span_tight_lt (a : ι → Fin n → ℚ) (ha : span ℚ (Set.range a) = ⊤)
    {w : Fin n → ℚ} (hw : ∀ r, 1 ≤ a r ⬝ᵥ w)
    (hT : span ℚ (a '' {r | a r ⬝ᵥ w = 1}) ≠ ⊤) :
    ∃ w' : Fin n → ℚ, (∀ r, 1 ≤ a r ⬝ᵥ w') ∧
      span ℚ (a '' {r | a r ⬝ᵥ w = 1}) < span ℚ (a '' {r | a r ⬝ᵥ w' = 1}) := by
  classical
  set S := span ℚ (a '' {r | a r ⬝ᵥ w = 1})
  obtain ⟨f, hf0, hfS⟩ := exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hT)
    (Module.Projective.of_free)
  have hfS' : ∀ x ∈ S, f x = 0 := fun x hx ↦ by
    have : f x ∈ S.map f := mem_map_of_mem hx
    rwa [hfS, mem_bot] at this
  -- Some row is not annihilated by `f`.
  obtain ⟨r₀, hr₀⟩ : ∃ r, f (a r) ≠ 0 := by
    by_contra! h
    refine hf0 (LinearMap.ext fun x ↦ ?_)
    have hx : x ∈ span ℚ (Set.range a) := ha ▸ mem_top
    induction hx using span_induction with
    | mem y hy => obtain ⟨r, rfl⟩ := hy; simpa using h r
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul c y _ hy => simp [hy]
  -- Normalize the sign so that `g (a r₀) < 0`.
  obtain ⟨g, hg0, hgS⟩ : ∃ g : Dual ℚ (Fin n → ℚ), g (a r₀) < 0 ∧ ∀ x ∈ S, g x = 0 := by
    rcases lt_or_gt_of_ne hr₀ with h | h
    · exact ⟨f, h, hfS'⟩
    · exact ⟨-f, by simpa using h, fun x hx ↦ by simp [hfS' x hx]⟩
  set u : Fin n → ℚ := fun i ↦ g (Pi.single i 1)
  have hgu (x : Fin n → ℚ) : x ⬝ᵥ u = g x := by
    rw [LinearMap.pi_apply_eq_sum_univ g x, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, smul_eq_mul]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  -- The step length: the first row that becomes tight.
  set N := Finset.univ.filter fun r ↦ g (a r) < 0
  have hN : N.Nonempty := ⟨r₀, by simp [N, hg0]⟩
  set τ : ι → ℚ := fun r ↦ (a r ⬝ᵥ w - 1) / -g (a r)
  obtain ⟨r₁, hr₁N, hr₁⟩ := N.exists_min_image τ hN
  have hg₁ : g (a r₁) < 0 := (Finset.mem_filter.1 hr₁N).2
  have hτ₁ : 0 ≤ τ r₁ := div_nonneg (by linarith [hw r₁]) (by linarith)
  have hdot (r : ι) : a r ⬝ᵥ (w + τ r₁ • u) = a r ⬝ᵥ w + τ r₁ * g (a r) := by
    rw [dotProduct_add, dotProduct_smul, hgu, smul_eq_mul]
  refine ⟨w + τ r₁ • u, fun r ↦ ?_, lt_of_le_of_ne ?_ fun h ↦ ?_⟩
  · rw [hdot]
    by_cases hr : g (a r) < 0
    · have h : τ r₁ ≤ (a r ⬝ᵥ w - 1) / -g (a r) := hr₁ r (by simp [N, hr])
      rw [le_div_iff₀ (by linarith)] at h
      linarith
    · nlinarith [hw r]
  · refine span_mono (Set.image_mono fun r (hr : a r ⬝ᵥ w = 1) ↦ ?_)
    simp only [Set.mem_ofPred_eq, hdot, hr]
    rw [hgS _ (subset_span ⟨r, hr, rfl⟩), mul_zero, add_zero]
  · have hmem : a r₁ ∈ S := by
      rw [h]
      refine subset_span ⟨r₁, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, hdot, τ]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hg₁.ne]
      ring
    exact hg₁.ne (hgS _ hmem)

/-- **Vertex argument.** A feasible system `⟪a r, w⟫ ≥ 1` whose rows span `ℚⁿ` has a feasible
solution whose tight rows span `ℚⁿ`. -/
theorem exists_dotProduct_eq_one_span_eq_top (a : ι → Fin n → ℚ)
    (ha : span ℚ (Set.range a) = ⊤) {w : Fin n → ℚ} (hw : ∀ r, 1 ≤ a r ⬝ᵥ w) :
    ∃ w' : Fin n → ℚ, (∀ r, 1 ≤ a r ⬝ᵥ w') ∧ span ℚ (a '' {r | a r ⬝ᵥ w' = 1}) = ⊤ := by
  suffices h : ∀ k : ℕ, ∀ w : Fin n → ℚ, (∀ r, 1 ≤ a r ⬝ᵥ w) →
      n - finrank ℚ (span ℚ (a '' {r | a r ⬝ᵥ w = 1})) ≤ k →
      ∃ w' : Fin n → ℚ, (∀ r, 1 ≤ a r ⬝ᵥ w') ∧ span ℚ (a '' {r | a r ⬝ᵥ w' = 1}) = ⊤ from
    h n w hw (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro w hw hk
    refine ⟨w, hw, eq_top_of_finrank_eq ?_⟩
    have := finrank_le (span ℚ (a '' {r | a r ⬝ᵥ w = 1}))
    simp only [finrank_fin_fun] at this ⊢
    omega
  | succ k ih =>
    intro w hw hk
    by_cases hT : span ℚ (a '' {r | a r ⬝ᵥ w = 1}) = ⊤
    · exact ⟨w, hw, hT⟩
    obtain ⟨w', hw', hlt⟩ := exists_span_tight_lt a ha hw hT
    refine ih w' hw' ?_
    have h₁ := finrank_lt_finrank_of_lt hlt
    have h₂ := finrank_le (span ℚ (a '' {r | a r ⬝ᵥ w' = 1}))
    simp only [finrank_fin_fun] at h₂
    omega

end Rat

namespace Int

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- **Small integral solutions.** If the system `⟪a r, w⟫ > 0`, with integer rows of entries at
most `K` in absolute value which span `ℚⁿ`, has a rational solution, then it has an integral
solution with entries at most `n! (max K 1) ^ n` in absolute value. -/
theorem exists_dotProduct_pos_abs_le (a : ι → Fin n → ℤ) {K : ℕ}
    (hK : ∀ r i, |a r i| ≤ K) (ha : span ℚ (Set.range fun r i ↦ (a r i : ℚ)) = ⊤)
    {w : Fin n → ℚ} (hw : ∀ r, 1 ≤ (fun i ↦ (a r i : ℚ)) ⬝ᵥ w) :
    ∃ z : Fin n → ℤ, (∀ r, 0 < a r ⬝ᵥ z) ∧ ∀ i, |z i| ≤ n.factorial * max K 1 ^ n := by
  classical
  set aq : ι → Fin n → ℚ := fun r i ↦ (a r i : ℚ)
  obtain ⟨w', hw', hT⟩ := Rat.exists_dotProduct_eq_one_span_eq_top aq ha hw
  set T := {r | aq r ⬝ᵥ w' = 1}
  obtain ⟨b, hbT, hbspan, hli⟩ := exists_linearIndependent ℚ (aq '' T)
  let v : Basis b ℚ (Fin n → ℚ) := Basis.mk hli (by rw [Subtype.range_coe, hbspan, hT])
  let e : Fin n ≃ b := (v.indexEquiv (Pi.basisFun ℚ (Fin n))).symm
  have hex (k : Fin n) : ∃ r ∈ T, aq r = (e k : Fin n → ℚ) := hbT (e k).2
  choose ρ hρT hρ using hex
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun k ↦ a (ρ k)
  let f := Int.castRingHom ℚ
  have hAq : A.map f = Matrix.of fun k ↦ (e k : Fin n → ℚ) := by
    ext k i
    simp only [Matrix.map_apply, of_apply, A, ← hρ k, aq, f, eq_intCast]
  have hdetq : (A.map f).det = (A.det : ℚ) := (f.map_det A).symm
  have hunit : IsUnit (A.map f) := by
    rw [← linearIndependent_row_iff_isUnit, hAq]
    exact hli.comp e e.injective
  have hdet : A.det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 hunit
    rw [hdetq] at h
    intro h0
    simp [h0] at h
  have hw'A (k : Fin n) : (A.map f *ᵥ w') k = 1 := by
    simp only [hAq, mulVec, of_apply]
    rw [← hρ k]
    exact hρT k
  -- Cramer's rule gives an integral multiple of `w'`.
  have hz₀ : (fun i ↦ (cramer A 1 i : ℚ)) = (A.det : ℚ) • w' := by
    apply mulVec_injective_iff_isUnit.2 hunit
    funext k
    have h1 := f.map_mulVec A (cramer A 1) k
    rw [mulVec_cramer] at h1
    rw [mulVec_smul, Pi.smul_apply, hw'A, smul_eq_mul, mul_one]
    simpa [f, Function.comp_def] using h1.symm
  set s := A.det.sign
  have hs : s * A.det = |A.det| := Int.sign_mul_self_eq_abs _
  refine ⟨fun i ↦ s * cramer A 1 i, fun r ↦ ?_, fun i ↦ ?_⟩
  · have hz : (fun i ↦ ((s * cramer A 1 i : ℤ) : ℚ)) = ((s * A.det : ℤ) : ℚ) • w' := by
      funext i
      have := congrFun hz₀ i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [Int.cast_mul, Int.cast_mul, this, mul_assoc]
    have hcast : ((a r ⬝ᵥ fun i ↦ s * cramer A 1 i : ℤ) : ℚ) =
        ((s * A.det : ℤ) : ℚ) * (aq r ⬝ᵥ w') := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← hz]
      simp [aq, dotProduct]
    have hpos : 0 < s * A.det := hs ▸ abs_pos.2 hdet
    have : (0 : ℚ) < ((a r ⬝ᵥ fun i ↦ s * cramer A 1 i : ℤ) : ℚ) := by
      rw [hcast]
      have := hw' r
      have : (0 : ℚ) < ((s * A.det : ℤ) : ℚ) := by exact_mod_cast hpos
      positivity
    exact_mod_cast this
  · have h := Matrix.det_le (A := A.updateCol i 1) (abv := AbsoluteValue.abs)
      (x := ((max K 1 : ℕ) : ℤ)) fun k j ↦ ?_
    · simp only [abs_mul, s, Int.abs_sign_of_ne_zero hdet, one_mul, cramer_apply]
      simpa using h
    · rcases eq_or_ne j i with rfl | hji
      · simp
      · simp only [updateCol_ne hji, A, of_apply, AbsoluteValue.abs_apply]
        exact (hK _ _).trans (by exact_mod_cast le_max_left _ _)

end Int

namespace MonomialOrder

open Finsupp
open scoped _root_.MonomialOrder

/-- The weight of an exponent in finitely many variables, as an integral sum over coordinates. -/
theorem natCast_weight_eq_sum {n : ℕ} (w : Fin n → ℕ) (x : Fin n →₀ ℕ) :
    ((weight w x : ℕ) : ℤ) = ∑ i, (x i : ℤ) * w i := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  push_cast
  simp [smul_eq_mul]

/-- **Small weights for finitely many comparisons.** Finitely many strict comparisons
`a j ≺[m] b j` between exponents with entries at most `K`, for a monomial order on `n`
variables, are realized by a weight vector with entries in `[1, n! (K + 1) ^ n]`. -/
theorem exists_small_pos_weight_lt {n : ℕ} (m : _root_.MonomialOrder (Fin n)) {ι : Type*}
    [Finite ι] {a b : ι → Fin n →₀ ℕ} (h : ∀ j, a j ≺[m] b j) {K : ℕ}
    (ha : ∀ j i, a j i ≤ K) (hb : ∀ j i, b j i ≤ K) :
    ∃ w : Fin n → ℕ, (∀ i, 0 < w i) ∧ (∀ i, w i ≤ n.factorial * (K + 1) ^ n) ∧
      ∀ j, weight w (a j) < weight w (b j) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨w₀, hw₀, hlt₀⟩ := m.exists_pos_weight_lt h
  let rows : ι ⊕ Fin n → Fin n → ℤ :=
    Sum.elim (fun j i ↦ (b j i : ℤ) - a j i) fun i ↦ Pi.single i 1
  have hK : ∀ r i, |rows r i| ≤ ((K + 1 : ℕ) : ℤ) := by
    rintro (j | k) i
    · simp only [rows, Sum.elim_inl]
      have := ha j i
      have := hb j i
      rw [abs_le]
      constructor <;> push_cast <;> omega
    · simp only [rows, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp [add_nonneg]
  have hspan : span ℚ (Set.range fun r i ↦ (rows r i : ℚ)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin n)).span_eq]
    refine span_mono ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨.inr i, funext fun k ↦ ?_⟩
    simp only [rows, Sum.elim_inr, Pi.basisFun_apply, Pi.single_apply]
    split_ifs <;> simp
  have hdot (r : ι ⊕ Fin n) (z : Fin n → ℕ) : ((fun i ↦ (rows r i : ℚ)) ⬝ᵥ fun i ↦ (z i : ℚ)) =
      ((rows r ⬝ᵥ fun i ↦ (z i : ℤ) : ℤ) : ℚ) := by
    simp [dotProduct]
  have hrow (j : ι) (z : Fin n → ℕ) : (rows (.inl j) ⬝ᵥ fun i ↦ (z i : ℤ)) =
      (weight z (b j) : ℤ) - weight z (a j) := by
    simp only [rows, Sum.elim_inl, natCast_weight_eq_sum, dotProduct, ← Finset.sum_sub_distrib,
      sub_mul]
  have hfeas (r : ι ⊕ Fin n) : 1 ≤ (fun i ↦ (rows r i : ℚ)) ⬝ᵥ fun i ↦ (w₀ i : ℚ) := by
    rw [hdot]
    rcases r with j | k
    · rw [hrow]
      have := hlt₀ j
      exact_mod_cast (by omega : (1 : ℤ) ≤ (weight w₀ (b j) : ℤ) - weight w₀ (a j))
    · simp only [rows, Sum.elim_inr, single_dotProduct, one_mul]
      exact_mod_cast hw₀ k
  obtain ⟨z, hz, hzle⟩ := Int.exists_dotProduct_pos_abs_le rows hK hspan hfeas
  have hzpos (i : Fin n) : 0 < z i := by
    simpa [rows, single_dotProduct] using hz (.inr i)
  refine ⟨fun i ↦ (z i).toNat, fun i ↦ by simpa using hzpos i, fun i ↦ ?_, fun j ↦ ?_⟩
  · have := hzle i
    rw [abs_of_pos (hzpos i)] at this
    simp only [max_eq_left (by omega : 1 ≤ K + 1)] at this
    have h' : ((z i).toNat : ℤ) ≤ ((n.factorial * (K + 1) ^ n : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg (hzpos i).le]
      exact this
    exact_mod_cast h'
  · have := hz (.inl j)
    have hz' : (fun i ↦ (((z i).toNat : ℕ) : ℤ)) = z := funext fun i ↦ by
      simpa using (hzpos i).le
    rw [← hz', hrow] at this
    omega

end MonomialOrder

end POLY
