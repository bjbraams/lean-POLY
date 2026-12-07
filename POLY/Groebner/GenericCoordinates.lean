/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.FieldSimp

/-!
# Linear changes of coordinates making a polynomial monic in `x₀`

For `b ∈ Kⁿ⁺¹` let `shear b` be the substitution `xᵢ ↦ xᵢ + bᵢ x₀` of `K[x₀, …, xₙ]`. It does not
raise total degree, and for `1 + b₀ ≠ 0` it is inverted by another substitution of the same
shape. The coefficient of `x₀ ^ e` in `shear b Δ`, with `e = deg Δ`, is the value of the leading
form of `Δ` at `b + (1, 0, …, 0)`. Over an infinite field this value can be made nonzero, which
makes `Δ` monic in `x₀` with respect to total degree. This is the change of coordinates in
Hermann's method for linear systems over polynomial rings.

## Main results

* `POLY.MvPolynomial.totalDegree_shear_le`, `POLY.MvPolynomial.shear_shear_inv`.
* `POLY.MvPolynomial.exists_coeff_single_shear_ne_zero`: the coordinate change.
-/

public section

namespace POLY

open _root_.MvPolynomial Finsupp

namespace MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- A substitution whose images of the variables are homogeneous of degree one does not raise
total degree. -/
theorem totalDegree_aeval_le_of_isHomogeneous {σ τ : Type*} (g : σ → MvPolynomial τ K)
    (hg : ∀ i, (g i).IsHomogeneous 1) (p : MvPolynomial σ K) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun i hi ↦ ?_
  have := ((homogeneousComponent_isHomogeneous i p).aeval g hg).totalDegree_le
  rw [one_mul] at this
  exact this.trans (by rw [Finset.mem_range] at hi; omega)

/-- The coefficient of `x₀ ^ e` in a form of degree `e` is its value at `(1, 0, …, 0)`. -/
theorem IsHomogeneous.coeff_single_zero_eq_eval {F : MvPolynomial (Fin (n + 1)) K} {e : ℕ}
    (hF : F.IsHomogeneous e) : F.coeff (single 0 e) = eval (Pi.single 0 1) F := by
  rw [eval_eq']
  symm
  rw [Finset.sum_eq_single (single 0 e)]
  · rw [Finset.prod_eq_one fun i _ ↦ ?_, mul_one]
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  · intro d hd hne
    have hdeg : d.degree = e := by
      by_contra h
      exact (MvPolynomial.mem_support_iff.mp hd) (hF.coeff_eq_zero h)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, d i.succ ≠ 0 := by
      by_contra! h
      refine hne (ext fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j)
      · rw [← hdeg, degree_eq_sum, Fin.sum_univ_succ]; simp [h]
      · simp [h]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i.succ) ?_)
    simp [hi]
  · intro h
    rw [MvPolynomial.notMem_support_iff.mp h, zero_mul]

/-- The substitution `xᵢ ↦ xᵢ + bᵢ x₀`. -/
noncomputable def shear (b : Fin (n + 1) → K) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  aeval fun i ↦ X i + C (b i) * X 0

/-- The value of `shear b` on a variable. -/
theorem shear_X (b : Fin (n + 1) → K) (i : Fin (n + 1)) :
    shear b (X i) = X i + C (b i) * X 0 :=
  aeval_X _ _

/-- The substitution `xᵢ ↦ xᵢ + bᵢ x₀` does not raise total degree. -/
theorem totalDegree_shear_le (b : Fin (n + 1) → K) (p : MvPolynomial (Fin (n + 1)) K) :
    (shear b p).totalDegree ≤ p.totalDegree :=
  totalDegree_aeval_le_of_isHomogeneous _
    (fun i ↦ (isHomogeneous_X K i).add ((isHomogeneous_X K 0).C_mul (b i))) p

/-- The inverse of `shear b` for `1 + b₀ ≠ 0`. -/
theorem shear_shear_inv {b : Fin (n + 1) → K} (hb : 1 + b 0 ≠ 0)
    (p : MvPolynomial (Fin (n + 1)) K) : shear (-(1 + b 0)⁻¹ • b) (shear b p) = p := by
  set b' := -(1 + b 0)⁻¹ • b
  have key : ∀ i, b' i + b i * (1 + b' 0) = 0 := fun i ↦ by
    simp only [b', Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  suffices h : (shear b').comp (shear b) = AlgHom.id K _ by
    exact congrArg (fun φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] _ ↦ φ p) h
  refine algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, shear_X, map_add, map_mul, shear_X, shear_X, algHom_C,
    AlgHom.id_apply]
  calc X i + C (b' i) * X 0 + (algebraMap K _ (b i)) * (X 0 + C (b' 0) * X 0)
      = X i + C (b' i + b i * (1 + b' 0)) * X 0 := by
        simp only [map_add, map_mul, map_one, algebraMap_eq]; ring
    _ = X i := by rw [key, C_0, zero_mul, add_zero]

private theorem eval_aeval {σ τ : Type*} (x : τ → K) (g : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) : eval x (aeval g p) = eval (fun i ↦ eval x (g i)) p := by
  simpa [aeval_eq_bind₁] using aeval_bind₁ x g p

/-- The coefficient of `x₀ ^ e` in `shear b Δ`, with `e = deg Δ`, is the value of the leading form
of `Δ` at `b + (1, 0, …, 0)`. -/
theorem coeff_single_shear (b : Fin (n + 1) → K) (Δ : MvPolynomial (Fin (n + 1)) K) :
    (shear b Δ).coeff (single 0 Δ.totalDegree) =
      eval (b + Pi.single 0 1) (homogeneousComponent Δ.totalDegree Δ) := by
  set e := Δ.totalDegree
  have hhom : ∀ j, (shear b (homogeneousComponent j Δ)).IsHomogeneous j := fun j ↦ by
    unfold shear
    simpa using (homogeneousComponent_isHomogeneous j Δ).aeval _
      (fun i ↦ (isHomogeneous_X K i).add ((isHomogeneous_X K 0).C_mul (b i)))
  conv_lhs => rw [← sum_homogeneousComponent Δ]
  rw [map_sum, coeff_sum, Finset.sum_eq_single e]
  · rw [IsHomogeneous.coeff_single_zero_eq_eval (hhom e), shear, eval_aeval]
    congr 2
    funext i
    simp [add_comm]
  · intro j _ hj
    exact (hhom j).coeff_eq_zero (by simpa using Ne.symm hj)
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- The leading form of a nonzero polynomial is nonzero. -/
theorem homogeneousComponent_totalDegree_ne_zero {σ : Type*} {p : MvPolynomial σ K}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup p.support
    (Finset.nonempty_iff_ne_empty.mpr (by simpa using hp)) fun s ↦ s.sum fun _ e ↦ e
  intro h
  have := congrArg (fun q : MvPolynomial σ K ↦ q.coeff d) h
  rw [coeff_homogeneousComponent, ite_eq_left (by rw [totalDegree, hdeg]; rfl),
    AddMonoidAlgebra.coeff_zero] at this
  exact (MvPolynomial.mem_support_iff.mp hd) this

/-- **Generic coordinates.** Over an infinite field, every nonzero `Δ` becomes monic in `x₀` with
respect to total degree after an invertible substitution `xᵢ ↦ xᵢ + bᵢ x₀`. -/
theorem exists_coeff_single_shear_ne_zero [Infinite K] {Δ : MvPolynomial (Fin (n + 1)) K}
    (hΔ : Δ ≠ 0) :
    ∃ b : Fin (n + 1) → K, 1 + b 0 ≠ 0 ∧
      (shear b Δ).coeff (single 0 (shear b Δ).totalDegree) ≠ 0 := by
  set Q := homogeneousComponent Δ.totalDegree Δ
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * Q) ≠ 0 := by
    by_contra! h
    have : X 0 * Q = 0 := MvPolynomial.funext fun x ↦ by rw [h x, map_zero]
    exact mul_ne_zero (X_ne_zero 0) (homogeneousComponent_totalDegree_ne_zero hΔ) this
  rw [map_mul, eval_X] at hx
  refine ⟨x - Pi.single 0 1, by simpa using left_ne_zero_of_mul hx, ?_⟩
  have hc := coeff_single_shear (x - Pi.single 0 1) Δ
  rw [sub_add_cancel] at hc
  have hne : (shear (x - Pi.single 0 1) Δ).coeff (single 0 Δ.totalDegree) ≠ 0 :=
    hc ▸ right_ne_zero_of_mul hx
  have hdeg : (shear (x - Pi.single 0 1) Δ).totalDegree = Δ.totalDegree := by
    refine le_antisymm (totalDegree_shear_le _ _) ?_
    have := le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    simpa using this
  rwa [hdeg]

end MvPolynomial

end POLY
